import { clock, VAD_RULES, validSileroThreshold } from './audio.mjs?v=20261207-silero-duration';
import { validHumFrequency } from './hum-filter.mjs?v=20261214-timeline';
import { readCropTime } from './secondary-crop.mjs?v=20261214-timeline';

export function createSecondaryPrompt({dialog, summary, title, processingOptions, localOutputs, help,
  transcribe, download, downloadOnly, durationOnly, autoExport, exportOptions, exportError,
  cropOptions, cropStart, cropEnd, cropError, cropRanges, detector, sensitivity, sensitivityLabel, sileroControls, sileroThreshold, thresholdError,
  removeHum, humLabel, folders, apply, cancel, close}) {
  let resolve = null, wav = null, savedHum, prepared = false;
  const modes = [transcribe, download, downloadOnly, durationOnly];
  const chosen = () => folders.filter(folder => folder.input.checked).map(folder => folder.name);
  const threshold = () => {
    const value = sileroThreshold.value.trim();
    return /^(?:\d+(?:[.,]\d*)?|[.,]\d+)$/.test(value) ? Number(value.replace(',', '.')) : NaN;
  };
  const crop = () => {
    if (!wav || cropRanges?.active) return undefined;
    const start = readCropTime(cropStart.value), end = readCropTime(cropEnd.value);
    if (!Number.isFinite(start) || !Number.isFinite(end) || end > wav.durationMs) return null;
    const startFrame = Math.round(start * wav.sampleRate / 1000);
    const endFrame = Math.min(wav.frames, Math.round(end * wav.sampleRate / 1000));
    if (startFrame >= endFrame) return null;
    if (startFrame === 0 && endFrame === wav.frames) return undefined;
    return { startFrame, endFrame, sampleRate:wav.sampleRate };
  };
  const update = () => {
    cropOptions.hidden = !wav || !!cropRanges?.active;
    detector.disabled = durationOnly.checked;
    if (durationOnly.checked) detector.value = 'silero';
    sensitivity.disabled = sensitivityLabel.hidden = detector.value !== 'firered';
    sileroThreshold.disabled = sileroControls.hidden = detector.value !== 'silero';
    const transcribing = transcribe.checked || download.checked;
    const selected = transcribing || downloadOnly.checked || durationOnly.checked;
    if (downloadOnly.checked || durationOnly.checked) autoExport.checked = false;
    const exporting = transcribing && autoExport.checked;
    autoExport.disabled = !transcribing;
    exportOptions.hidden = !exporting;
    folders.forEach(folder => { folder.input.disabled = !exporting; });
    const missingFolder = exporting && !chosen().length;
    const invalidCrop = selected && crop() === null;
    const invalidThreshold = selected && !prepared && !sileroThreshold.disabled && !validSileroThreshold(threshold());
    apply.disabled = missingFolder || invalidCrop || invalidThreshold || (selected && cropRanges?.plan === null);
    exportError.textContent = missingFolder ? 'Choose at least one OneDrive destination, or turn off automatic export.' : '';
    cropError.textContent = invalidCrop ? 'Enter a Start before End, within the WAV duration.' : '';
    thresholdError.textContent = invalidThreshold ? 'Enter a Silero threshold greater than 0 and at most 1.' : '';
    sileroThreshold.setAttribute('aria-invalid', String(invalidThreshold));
    apply.textContent = durationOnly.checked ? 'Measure duration' :
      downloadOnly.checked ? 'Merge and download' : transcribing ? (prepared ? 'Transcribe' : 'Merge and transcribe') : 'Exit';
    apply.classList.toggle('primary', selected);
  };
  const finish = value => {
    const done = resolve; resolve = null;
    cropRanges?.close();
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
  sileroThreshold.addEventListener('input', update);
  cropStart.addEventListener('input', update);
  cropEnd.addEventListener('input', update);
  folders.forEach(folder => folder.input.addEventListener('change', update));
  apply.addEventListener('click', () => {
    update();
    if (apply.disabled) return;
    if (!modes.some(input => input.checked)) { finish(null); return; }
    const output = {download:downloadOnly.checked || download.checked, ...(autoExport.checked ? {exportFolders:chosen()} : {})};
    if (prepared) { finish(output); return; }
    const wavCrop = crop();
    const humFrequency = !removeHum.disabled && removeHum.checked ? savedHum : undefined;
    const processing = {detector:detector.value};
    if (detector.value === 'firered') processing.sensitivity = Number(sensitivity.value);
    if (detector.value === 'silero' && threshold() !== VAD_RULES.positiveSpeechThreshold)
      processing.sileroThreshold = threshold();
    if (humFrequency !== undefined) processing.humFrequency = humFrequency;
    finish({
      ...output,
      ...(downloadOnly.checked || durationOnly.checked ? {transcribe:false} : {}),
      ...(durationOnly.checked ? {durationOnly:true} : {}),
      ...(wavCrop ? {wavCrop} : {}),
      ...(cropRanges?.plan ? {cropPlan:cropRanges.plan} : {}),
      ...(detector.value !== 'silero' || processing.sileroThreshold !== undefined || humFrequency !== undefined
        ? {processing} : {}),
    });
  });
  cancel.addEventListener('click', () => finish(null));
  close.addEventListener('click', () => finish(null));
  dialog.addEventListener('cancel', event => { event.preventDefault(); finish(null); });
  dialog.addEventListener('close', () => {
    // A queued close event from the previous prompt must not cancel a newly
    // opened prompt if it was reopened before that event was dispatched.
    if (dialog.open) return;
    cropRanges?.close();
    const done = resolve; resolve = null; done?.(null);
  });
  const show = (text, wavFormat, humFrequency, options = {}) => {
    if (resolve) return Promise.resolve(null);
    prepared = !!options.prepared;
    title.textContent = prepared ? 'Transcribe retained audio' : 'Secondary rec options';
    processingOptions.hidden = localOutputs.hidden = help.hidden = prepared;
    summary.textContent = text;
    wav = !prepared && wavFormat?.size ? { frames:wavFormat.size / wavFormat.align, sampleRate:wavFormat.sampleRate,
      durationMs:Math.ceil(wavFormat.size / wavFormat.align / wavFormat.sampleRate * 1000) } : null;
    cropRanges?.open(prepared ? undefined : options.inspectTimeline, update);
    cropStart.value = '00:00';
    cropEnd.value = wav ? clock(wav.durationMs).replace(/^00:/, '') +
      (wav.durationMs % 1000 ? `.${String(wav.durationMs % 1000).padStart(3, '0')}` : '') : '';
    savedHum = humFrequency;
    detector.value = 'silero'; sensitivity.value = '0';
    sileroThreshold.value = sileroThreshold.defaultValue;
    removeHum.checked = false; removeHum.disabled = !validHumFrequency(savedHum);
    humLabel.textContent = removeHum.disabled ? 'Remove saved hum (capture hum first)' : `Remove saved hum (${savedHum} Hz)`;
    transcribe.checked = prepared; download.checked = !prepared; downloadOnly.checked = false; durationOnly.checked = false; autoExport.checked = false;
    folders.forEach(folder => { folder.input.checked = !!folder.defaultChecked; });
    update();
    return new Promise(done => { resolve = done; dialog.showModal(); apply.focus(); });
  };
  show.cancel = () => finish(null);
  return show;
}

