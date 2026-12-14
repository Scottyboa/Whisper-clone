import { clock, dateStamp } from './audio.mjs?v=20261203-native-rate';
import { planSecondaryCrop, readCropClock, readCropTime } from './secondary-crop.mjs?v=20261214-timeline';

export function readMediaDuration(file, signal) {
  return new Promise((resolve, reject) => {
    const media = document.createElement('audio'), url = URL.createObjectURL(file);
    const finish = (duration, error) => {
      clearTimeout(timeout);
      signal?.removeEventListener('abort', abort);
      media.onloadedmetadata = media.onerror = null;
      media.removeAttribute('src'); media.load(); URL.revokeObjectURL(url);
      if (error) reject(error); else resolve(duration);
    };
    const unavailable = () => finish(null, new Error(`Could not read the audio duration of ${file.name}.`));
    const abort = () => finish(null, signal.reason);
    const timeout = setTimeout(unavailable, 15000);
    if (signal?.aborted) { abort(); return; }
    signal?.addEventListener('abort', abort, {once:true});
    media.onloadedmetadata = () => Number.isFinite(media.duration) ? finish(media.duration * 1000) : unavailable();
    media.onerror = unavailable;
    media.preload = 'metadata'; media.src = url;
  });
}

export function createSecondaryCropControls({container, mode, rows, template, add, preview, summary, error}) {
  let inspect, onChange, controller, timeline, loading = false, failure = '', plan;
  const entries = [];

  function refresh() {
    const elapsed = mode.value === 'elapsed';
    for (const row of entries) {
      row.querySelector('[data-clock-fields]').hidden = elapsed;
      row.querySelector('[data-elapsed-fields]').hidden = !elapsed;
    }
    preview.replaceChildren();
    summary.textContent = ''; error.textContent = '';
    plan = entries.length ? null : undefined;
    if (entries.length) {
      const ranges = entries.map(row => {
        const value = key => row.querySelector(`[data-crop="${key}"]`).value;
        return elapsed ? [readCropTime(value('fromElapsed')), readCropTime(value('toElapsed'))] :
          [readCropClock(value('fromDate'), value('fromTime')), readCropClock(value('toDate'), value('toTime'))];
      });
      if (loading) summary.textContent = 'Reading recording durations…';
      else if (failure) error.textContent = failure;
      else if (ranges.some(([from, to]) => !Number.isFinite(from) || !Number.isFinite(to) || from >= to)) {
        error.textContent = 'Enter a From and To for each range. To must be later than From.';
      } else {
        try {
          plan = planSecondaryCrop(timeline, mode.value, ranges);
          let total = 0;
          for (const [name, cuts] of plan) {
            const durationMs = cuts.reduce((sum,[from,to]) => sum + to - from, 0);
            total += durationMs;
            const item = preview.ownerDocument.createElement('li');
            item.textContent = `${name} · ${clock(Math.round(durationMs / 1000) * 1000)}`;
            preview.append(item);
          }
          summary.textContent = `${plan.size} of ${timeline.length} files · ${clock(Math.round(total / 1000) * 1000)} selected before VAD`;
        } catch (err) { error.textContent = err.message; }
      }
    }
    onChange?.();
  }

  async function load() {
    const operation = new AbortController();
    controller = operation;
    loading = true; failure = ''; refresh();
    try {
      const result = await inspect(operation.signal);
      if (!operation.signal.aborted) timeline = result;
    } catch (err) {
      if (!operation.signal.aborted) failure = err.message || 'Could not read the selected audio files.';
    } finally {
      if (!operation.signal.aborted) { loading = false; refresh(); }
    }
  }

  add.addEventListener('click', () => {
    if (!inspect) return;
    const row = template.content.firstElementChild.cloneNode(true), today = dateStamp(new Date());
    for (const field of row.querySelectorAll('input[type="date"]')) field.value = today;
    row.addEventListener('input', refresh);
    row.querySelector('[data-remove-range]').addEventListener('click', () => {
      entries.splice(entries.indexOf(row), 1); row.remove(); refresh(); add.focus();
    });
    entries.push(row); rows.append(row);
    if (!timeline && !loading) void load(); else refresh();
    row.querySelector(mode.value === 'elapsed' ? '[data-crop="fromElapsed"]' : '[data-crop="fromTime"]').focus();
  });
  mode.addEventListener('change', refresh);
  return {
    open(readTimeline, update) {
      controller?.abort(); inspect = readTimeline; onChange = update; timeline = undefined; loading = false; failure = '';
      entries.length = 0; rows.replaceChildren(); mode.value = 'clock'; container.hidden = !inspect;
      // The prompt calls its update after setting the rest of its options.
      plan = undefined; preview.replaceChildren(); summary.textContent = ''; error.textContent = '';
    },
    close() { controller?.abort(); },
    get active() { return entries.length > 0; },
    get plan() { return plan; },
  };
}
