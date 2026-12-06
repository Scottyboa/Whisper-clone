import { clock } from './audio.mjs?v=20261203-native-rate';
import { validHumFrequency } from './hum-filter.mjs?v=20261206-secondary-hum';

function readCropTime(value) {
  const match = /^(?:(?:(\d+):)?([0-5]?\d):)?(\d+(?:\.\d{1,3})?)$/.exec(value.trim());
  if (!match || (match[2] !== undefined && Number(match[3]) >= 60)) return NaN;
  const [, hours, minutes, seconds] = match;
  return Math.round(((Number(hours || 0) * 60 + Number(minutes || 0)) * 60 + Number(seconds)) * 1000);
}

export function createSecondaryPrompt({dialog, summary, transcribe, download, downloadOnly, autoExport, exportOptions, exportError,
  cropOptions, cropStart, cropEnd, cropError, detector, sensitivity, sensitivityLabel, removeHum, humLabel, folders, apply, cancel, close}) {
  let resolve = null, wav = null, savedHum;
  const modes = [transcribe, download, downloadOnly];
  const chosen = () => folders.filter(folder => folder.input.checked).map(folder => folder.name);
  const crop = () => {
    if (!wav) return undefined;
    const start = readCropTime(cropStart.value), end = readCropTime(cropEnd.value);
    if (!Number.isFinite(start) || !Number.isFinite(end) || end > wav.durationMs) return null;
    const startFrame = Math.round(start * wav.sampleRate / 1000);
    const endFrame = Math.min(wav.frames, Math.round(end * wav.sampleRate / 1000));
    if (startFrame >= endFrame) return null;
    if (startFrame === 0 && endFrame === wav.frames) return undefined;
    return { startFrame, endFrame, sampleRate:wav.sampleRate };
  };
  const update = () => {
    sensitivity.disabled = sensitivityLabel.hidden = detector.value === 'none';
    const transcribing = transcribe.checked || download.checked;
    const selected = transcribing || downloadOnly.checked;
    if (downloadOnly.checked) autoExport.checked = false;
    const exporting = transcribing && autoExport.checked;
    autoExport.disabled = !transcribing;
    exportOptions.hidden = !exporting;
    folders.forEach(folder => { folder.input.disabled = !exporting; });
    const missingFolder = exporting && !chosen().length;
    const invalidCrop = selected && crop() === null;
    apply.disabled = missingFolder || invalidCrop;
    exportError.textContent = missingFolder ? 'Choose at least one OneDrive destination, or turn off automatic export.' : '';
    cropError.textContent = invalidCrop ? 'Enter a Start before End, within the WAV duration.' : '';
    apply.textContent = downloadOnly.checked ? 'Merge and download' : transcribing ? 'Merge and transcribe' : 'Exit';
    apply.classList.toggle('primary', selected);
  };
  const finish = value => {
    const done = resolve; resolve = null;
    dialog.close(); done?.(value);
  };
  for (const input of modes) {
    input.addEventListener('change', () => {
      if (input.checked) modes.filter(other => other !== input).forEach(other => { other.checked = false; });
      update();
    });
  }
  autoExport.addEventListener('change', update);
  detector.addEventListener('change', update);
  cropStart.addEventListener('input', update);
  cropEnd.addEventListener('input', update);
  folders.forEach(folder => folder.input.addEventListener('change', update));
  apply.addEventListener('click', () => {
    update();
    if (apply.disabled) return;
    if (!modes.some(input => input.checked)) { finish(null); return; }
    const wavCrop = crop();
    const humFrequency = !removeHum.disabled && removeHum.checked ? savedHum : undefined;
    const vadSensitivity = detector.value === 'none' ? 0 : Number(sensitivity.value);
    finish({
      download: downloadOnly.checked || download.checked,
      ...(downloadOnly.checked ? {transcribe:false} : {}),
      ...(autoExport.checked ? {exportFolders:chosen()} : {}),
      ...(wavCrop ? {wavCrop} : {}),
      ...(detector.value !== 'silero' || vadSensitivity || humFrequency !== undefined
        ? {processing:{detector:detector.value, sensitivity:vadSensitivity,
          ...(humFrequency === undefined ? {} : {humFrequency})}} : {}),
    });
  });
  cancel.addEventListener('click', () => finish(null));
  close.addEventListener('click', () => finish(null));
  dialog.addEventListener('cancel', event => { event.preventDefault(); finish(null); });
  dialog.addEventListener('close', () => {
    // A queued close event from the previous prompt must not cancel a newly
    // opened prompt if it was reopened before that event was dispatched.
    if (dialog.open) return;
    const done = resolve; resolve = null; done?.(null);
  });
  const show = (text, wavFormat, humFrequency) => {
    if (resolve) return Promise.resolve(null);
    summary.textContent = text;
    wav = wavFormat?.size ? { frames:wavFormat.size / wavFormat.align, sampleRate:wavFormat.sampleRate,
      durationMs:Math.ceil(wavFormat.size / wavFormat.align / wavFormat.sampleRate * 1000) } : null;
    cropOptions.hidden = !wav;
    cropStart.value = '00:00';
    cropEnd.value = wav ? clock(wav.durationMs).replace(/^00:/, '') +
      (wav.durationMs % 1000 ? `.${String(wav.durationMs % 1000).padStart(3, '0')}` : '') : '';
    savedHum = humFrequency;
    detector.value = 'silero'; sensitivity.value = '0';
    removeHum.checked = false; removeHum.disabled = !validHumFrequency(savedHum);
    humLabel.textContent = removeHum.disabled ? 'Remove saved hum (capture hum first)' : `Remove saved hum (${savedHum} Hz)`;
    transcribe.checked = false; download.checked = true; downloadOnly.checked = false; autoExport.checked = false;
    folders.forEach(folder => { folder.input.checked = !!folder.defaultChecked; });
    update();
    return new Promise(done => { resolve = done; dialog.showModal(); apply.focus(); });
  };
  show.cancel = () => finish(null);
  return show;
}

