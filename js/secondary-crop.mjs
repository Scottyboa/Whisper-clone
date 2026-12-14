import { prepareAudio } from './audio-import.mjs?v=20261214-timeline';
import { wavFormat } from './file-audio.mjs?v=20261214-timeline';
import { secondarySourceClock } from './secondary-sections.mjs?v=20261214-timeline';

export function readCropTime(value) {
  const match = /^(?:(?:(\d+):)?([0-5]?\d):)?(\d+(?:\.\d{1,3})?)$/.exec(value.trim());
  if (!match || (match[2] !== undefined && Number(match[3]) >= 60)) return NaN;
  const [, hours, minutes, seconds] = match;
  return Math.round(((Number(hours || 0) * 60 + Number(minutes || 0)) * 60 + Number(seconds)) * 1000);
}

export function readCropClock(date, time) {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(date) || !/^(?:[01]\d|2[0-3]):[0-5]\d(?::[0-5]\d(?:\.\d{1,3})?)?$/.test(time)) return NaN;
  const value = Date.parse(`${date}T${time}Z`);
  return Number.isFinite(value) && new Date(value).toISOString().slice(0, 10) === date ? value : NaN;
}

const clockFormats = new Map();
function clockOffset(epoch, timeZone) {
  if (timeZone === 'UTC') return 0;
  if (!clockFormats.has(timeZone)) clockFormats.set(timeZone, new Intl.DateTimeFormat('en-GB', {timeZone,
    year:'numeric', month:'2-digit', day:'2-digit', hour:'2-digit', minute:'2-digit', second:'2-digit', hourCycle:'h23'}));
  const parts = Object.fromEntries(clockFormats.get(timeZone).formatToParts(epoch).map(({type, value}) => [type, value]));
  const shown = Date.parse(`${parts.year}-${parts.month}-${parts.day}T${parts.hour}:${parts.minute}:${parts.second}Z`);
  return shown - Math.floor(epoch / 1000) * 1000;
}

// Use the recorder's displayed clock. Split at a daylight-saving transition
// so a repeated local hour selects the matching audio on both sides of it.
function clockSpans(fileOffset, durationMs, {epoch, timeZone}) {
  const spans = [];
  const end = epoch + durationMs;
  let start = epoch, offset = clockOffset(start, timeZone);
  while (start < end) {
    let next = Math.min(end, start + 12 * 60 * 60 * 1000);
    if (clockOffset(next, timeZone) !== offset) {
      let low = Math.floor(start), high = Math.ceil(next);
      while (high - low > 1) {
        const mid = Math.floor((low + high) / 2);
        if (clockOffset(mid, timeZone) === offset) low = mid;
        else high = mid;
      }
      next = Math.min(end, high);
    }
    spans.push([start + offset, next + offset, fileOffset + start - epoch]);
    start = next;
    if (start < end) offset = clockOffset(start, timeZone);
  }
  return spans;
}

export async function inspectCropTimeline(items, readMediaDuration, signal) {
  const timeline = [];
  for (const {file, source} of items) {
    signal?.throwIfAborted();
    const format = await wavFormat(file);
    const durationMs = format ? format.size / format.align * 1000 / format.sampleRate : await readMediaDuration(file, signal);
    if (!Number.isFinite(durationMs) || durationMs <= 0) throw new Error(`Could not determine the audio duration for ${file.name}.`);
    const {secondary, timing} = format ? await prepareAudio(file) : {};
    let clocks = null;
    const ms = frames => frames * 1000 / format.sampleRate;
    if (secondary?.ranges.every(range => range.length === 4)) {
      const origins = secondary.sources.map(secondarySourceClock);
      clocks = secondary.ranges.flatMap(([offset, length, index, start]) => {
        const {epoch, timeZone} = origins[index];
        return clockSpans(ms(offset), ms(length), {epoch:epoch + ms(start), timeZone});
      });
    } else if (timing) {
      clocks = timing.segments.flatMap(([offset, length, epoch]) => clockSpans(ms(offset), ms(length), {epoch,timeZone:timing.timeZone}));
    } else if (!secondary && !/_to_/i.test(file.name)) {
      clocks = clockSpans(0, durationMs, secondarySourceClock(source));
    }
    timeline.push({name:file.name, durationMs, clocks});
  }
  return timeline;
}

function unionRanges(ranges) {
  const combined = [];
  for (const [start, end] of ranges.sort((a,b) => a[0] - b[0])) {
    const last = combined.at(-1);
    if (last && start <= last[1]) last[1] = Math.max(last[1], end);
    else combined.push([start, end]);
  }
  return combined;
}

export function planSecondaryCrop(timeline, mode, ranges) {
  if (mode === 'clock' && timeline.some(file => !file.clocks)) {
    throw new Error('A selected file has no usable recording clock. Use Time within selection for this batch.');
  }
  const kept = unionRanges(ranges.slice());
  const plan = new Map();
  let elapsed = 0;
  for (const {name, durationMs, clocks} of timeline) {
    const spans = mode === 'clock' ? clocks : [[elapsed, elapsed + durationMs, 0]];
    elapsed += durationMs;
    const matches = [];
    for (const [from, to, offset] of spans) {
      for (const [start, end] of kept) {
        if (start >= to) break;
        const first = Math.max(from, start), last = Math.min(to, end);
        if (first < last) matches.push([Math.max(0, offset + (first - from)), Math.min(durationMs, offset + (last - from))]);
      }
    }
    const cuts = unionRanges(matches.filter(([from, to]) => to > from));
    if (cuts.length) plan.set(name, cuts);
  }
  if (!plan.size) throw new Error('The selected ranges contain no audio.');
  return plan;
}
