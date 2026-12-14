import { duration, wavBlob } from './audio.mjs?v=20261203-native-rate';

import { validSampleRate } from './wav-timing.mjs?v=20261203-native-rate';
import { wavFormat } from './file-audio.mjs?v=20261214-timeline';

const CHUNK = 'wcsr', MAX_BYTES = 2 * 1024 * 1024;
export const MAX_SECONDARY_FILES = 1000;
const RECORDER_TIME_ZONE = 'Europe/Oslo';
const unixClock = new Intl.DateTimeFormat('en-GB', {timeZone:RECORDER_TIME_ZONE,
  year:'numeric', month:'2-digit', day:'2-digit', hour:'2-digit', minute:'2-digit', second:'2-digit', hourCycle:'h23'});
let legacyClock;
function unixStart(name) {
  const match = /^([1-9]\d{9})\.wav$/i.exec(name || '');
  return match ? Number(match[1]) * 1000 : null;
}
function recorderSource(name) {
  const epoch = unixStart(name);
  if (Number.isFinite(epoch)) {
    const parts = Object.fromEntries(unixClock.formatToParts(epoch).map(part => [part.type, part.value]));
    const date = `${parts.year}-${parts.month}-${parts.day}`, time = `${parts.hour}:${parts.minute}:${parts.second}`;
    return {name, date, time, sequence:0, at:Date.parse(`${date}T${time}Z`)};
  }
  // Interpret explicit date-and-time labels as written, using UTC for arithmetic.
  const legacy = /^R-(\d{1,12})_(\d{2})(\d{2})(\d{2})(\d{2})(\d{2})_(?:SVOS|REC)\.wav$/i.exec(name || '');
  const stamped = /^(20\d{2})-(\d{2})-(\d{2})[ T_-](\d{6}|\d{2}[:/._-]\d{2}[:/._-]\d{2})\.(?:wav|mp3|flac|m4a|aac|ogg|opus|webm|mp4)$/i.exec(name || '') ||
    /^(?:secondary rec - )?(20\d{2})-(\d{2})-(\d{2})_(\d{2}-\d{2}-\d{2})_to_(?:20\d{2}-\d{2}-\d{2}_)?(?:[01]\d|2[0-3])-[0-5]\d-[0-5]\d_\((?:\d+h)?\d+m\d+s\)\.wav$/i.exec(name || '');
  if (!legacy && !stamped) throw new Error(`Unsupported secondary filename: ${name}. Expected a name like 1796280496.WAV, R-00001_2612022309_REC.WAV, 2026-12-02 23-09-48.mp3, 2026-12-08 002200.mp3, or 2026-12-10_09-48-20_to_14-09-12_(24m42s).wav.`);
  const [yyyy, mm, dd, hh, min, sec] = stamped
    ? [...stamped.slice(1, 4), ...stamped[4].match(/\d{2}/g)]
    : [`20${legacy[2]}`, ...legacy.slice(3), '00'];
  const year = Number(yyyy), month = Number(mm), day = Number(dd);
  const at = Date.UTC(year, month - 1, day, Number(hh), Number(min), Number(sec));
  const date = new Date(at);
  if (date.getUTCFullYear() !== year || date.getUTCMonth() !== month - 1 || date.getUTCDate() !== day ||
      Number(hh) > 23 || Number(min) > 59 || Number(sec) > 59)
    throw new Error(`Invalid date or time in secondary filename: ${name}.`);
  return { name, date: `${yyyy}-${mm}-${dd}`, time: stamped ? `${hh}:${min}:${sec}` : `${hh}:${min}`,
    sequence: legacy ? Number(legacy[1]) : 0, at };
}
// Used solely to validate metadata written by the superseded clock patch.
function legacyNorwaySource(raw) {
  legacyClock ||= new Intl.DateTimeFormat('en-GB', {timeZone:RECORDER_TIME_ZONE,
    year:'numeric', month:'2-digit', day:'2-digit', hour:'2-digit', minute:'2-digit', hourCycle:'h23'});
  const parts = Object.fromEntries(legacyClock.formatToParts(raw.at - 120 * 60000).map(part => [part.type, part.value]));
  return {name:raw.name, date:`${parts.year}-${parts.month}-${parts.day}`, time:`${parts.hour}:${parts.minute}`, sequence:raw.sequence};
}
export function secondarySource(name) {
  const {at, ...source} = recorderSource(name);
  return source;
}
export function secondarySourceClock(source) {
  if (source.clock) return source.clock;
  const epoch = unixStart(source.name);
  if (Number.isFinite(epoch)) return {epoch, timeZone:RECORDER_TIME_ZONE};
  const time = source.time.length === 5 ? `${source.time}:00` : source.time;
  return {epoch:Date.parse(`${source.date}T${time}Z`), timeZone:'UTC'};
}
export function sortSecondaryFiles(files) {
  if (!files?.length || files.length > MAX_SECONDARY_FILES) throw new Error(`Choose between 1 and ${MAX_SECONDARY_FILES} secondary audio files.`);
  const seen = new Set();
  const sources = Array.from(files, file => {
    const {at, ...source} = recorderSource(file.name), key = file.name.toLowerCase();
    if (seen.has(key)) throw new Error(`Duplicate secondary file: ${file.name}.`);
    seen.add(key); return { file, source, at, epoch:unixStart(file.name) };
  });
  // Unix-only batches can order the repeated hour at the end of daylight saving.
  const order = sources.every(item => Number.isFinite(item.epoch)) ? 'epoch' : 'at';
  return sources.sort((a, b) => a[order] - b[order] || a.source.sequence - b.source.sequence || a.source.name.localeCompare(b.source.name))
    .map(({file, source}) => ({file, source}));
}

export function validateSecondary(value, samples) {
  if (![1, 2, 3, 4].includes(value?.version) || !validSampleRate(value.sampleRate) || !Number.isSafeInteger(samples) || samples <= 0 ||
      !Array.isArray(value.sources) || !value.sources.length || value.sources.length > MAX_SECONDARY_FILES ||
      !Array.isArray(value.ranges) || !value.ranges.length || value.ranges.length > 50000) throw new Error('Invalid secondary recording metadata.');
  const sources = value.sources.map(source => {
    const raw = recorderSource(source?.name);
    // Version 2 stored shifted labels; validate those old labels, then restore
    // the original filename clock. Other versions use filename times directly.
    const expected = value.version === 2 ? legacyNorwaySource(raw) : raw;
    if (expected.date !== source.date || expected.time !== source.time || (raw.time.length === 8 && value.version !== 4))
      throw new Error('Secondary recording dates do not match their filenames.');
    const {at, ...label} = raw;
    if (source.clock === undefined) return label;
    const {epoch, timeZone} = source.clock || {};
    if (value.version !== 4 || raw.time.length !== 8 || !Number.isFinite(epoch) || epoch <= 0 ||
        epoch > 8640000000000000 || typeof timeZone !== 'string') throw new Error('Invalid secondary recording clock.');
    try { new Intl.DateTimeFormat('en', {timeZone}).format(epoch); }
    catch { throw new Error('Invalid secondary recording clock.'); }
    return {...label, clock:{epoch, timeZone}};
  });
  const sorted = sortSecondaryFiles(sources.map(source => ({name:source.name})));
  if (sorted.some((item, index) => item.source.name !== sources[index].name)) throw new Error('Secondary recordings are out of order.');
  let offset = 0, previous = -1, previousEnd = 0;
  const ranges = value.ranges.map(range => {
    if (!Array.isArray(range)) throw new Error('Invalid secondary recording boundaries.');
    const [start, length, source, sourceStart] = range;
    if (start !== offset || !Number.isSafeInteger(length) || length <= 0 || !Number.isSafeInteger(source) ||
        source < previous || source < 0 || source >= sources.length) throw new Error('Invalid secondary recording boundaries.');
    // Date-and-time filenames use one range per retained segment, including
    // the segment's original sample offset on the merged rate within the source.
    const stamped = sources[source].time.length === 8;
    if (range.length !== (stamped ? 4 : 3) || (stamped && (!Number.isSafeInteger(sourceStart) ||
        !Number.isSafeInteger(sourceStart + length) || sourceStart < (source === previous ? previousEnd : 0))))
      throw new Error('Invalid secondary recording timestamps.');
    if (sources[source].clock && sources[source].clock.epoch + (sourceStart + length) * 1000 / value.sampleRate > 8640000000000000)
      throw new Error('Invalid secondary recording clock.');
    offset += length; previous = source; previousEnd = stamped ? sourceStart + length : 0;
    return range.slice();
  });
  if (offset !== samples) throw new Error('Secondary recording boundaries do not match the audio.');
  return { version:value.version === 4 ? 4 : 3, sampleRate:value.sampleRate, sources, ranges,
    ...(value.vad === false ? {vad:false} : {}) };
}
export function secondaryNames(map) {
  const first = map.sources[0], last = map.sources.at(-1);
  const time = source => source.time.replaceAll(':', '-') + (source.time.length === 5 ? '-00' : '');
  const start = `${first.date}_${time(first)}`, end = `${last.date}_${time(last)}`;
  const samples = map.ranges.reduce((sum, [, length]) => sum + length, 0);
  const length = duration(samples * 1000 / map.sampleRate).replaceAll(' ', '');
  return {
    wav: `secondary rec - ${start}_to_${first.date === last.date ? time(last) : end}_(${length}).wav`,
    transcript: `secondary rec - ${start}-000_to_${end}-000_${map.vad === false ? 'No-VAD' : 'VAD'}-${length}.txt`,
  };
}
export function retainedSecondary(map, cuts, kept) {
  if (!map) return null;
  const ranges = []; let offset = 0, index = 0;
  for (const [start, length] of cuts) {
    const end = start + length;
    while (index < map.ranges.length && map.ranges[index][0] + map.ranges[index][1] <= start) index++;
    for (let i = index; i < map.ranges.length && map.ranges[i][0] < end; i++) {
      const [at, size, source, sourceStart] = map.ranges[i], first = Math.max(start, at);
      const count = Math.min(end, at + size) - first;
      if (count <= 0) continue;
      const last = ranges.at(-1);
      const original = sourceStart === undefined ? undefined : sourceStart + first - at;
      if (last?.[2] === source && (original === undefined || last[3] + last[1] === original)) last[1] += count;
      else ranges.push(original === undefined ? [offset, count, source] : [offset, count, source, original]);
      offset += count;
    }
  }
  return validateSecondary({...map, ranges}, kept);
}

export async function attachSecondary(file, map, samples) {
  if (samples === undefined) {
    const format = await wavFormat(file);
    if (!format || format.encoding !== 1 || format.bits !== 16 || format.sampleRate !== map.sampleRate)
      throw new Error('Unsupported secondary WAV format.');
    samples = format.size / format.align;
  }
  const valid = validateSecondary(map, samples);
  const bytes = new TextEncoder().encode(JSON.stringify(valid));
  if (bytes.length > MAX_BYTES) throw new Error('Secondary recording metadata is too large.');
  const chunk = new Uint8Array(8 + bytes.length + bytes.length % 2);
  chunk.set(new TextEncoder().encode(CHUNK)); new DataView(chunk.buffer).setUint32(4, bytes.length, true); chunk.set(bytes, 8);
  const prefix = new Uint8Array(await file.slice(0, 12).arrayBuffer());
  if (prefix.length !== 12 || new TextDecoder().decode(prefix.subarray(0, 4)) !== 'RIFF') throw new Error('The merged WAV could not be read.');
  if (file.size + chunk.length - 8 > 0xffffffff) throw new Error('The merged audio is too large for a WAV file.');
  new DataView(prefix.buffer).setUint32(4, file.size + chunk.length - 8, true);
  return new File([prefix, file.slice(12), chunk], file.name, {type:'audio/wav'});
}

export async function readSecondary(file) {
  if (file.size < 12) return null;
  const head = new Uint8Array(await file.slice(0, 12).arrayBuffer());
  const fourCC = bytes => new TextDecoder().decode(bytes);
  if (fourCC(head.subarray(0, 4)) !== 'RIFF' || fourCC(head.subarray(8)) !== 'WAVE') return null;
  if (new DataView(head.buffer).getUint32(4, true) + 8 !== file.size) return null;
  let offset = 12, chunks = 0, encoded = null, format = null, audioBytes = null;
  const keep = [];
  while (offset + 8 <= file.size && ++chunks <= 4096) {
    const header = new Uint8Array(await file.slice(offset, offset + 8).arrayBuffer());
    const id = fourCC(header.subarray(0, 4)), size = new DataView(header.buffer).getUint32(4, true);
    const next = offset + 8 + size + size % 2;
    if (next > file.size) { if (encoded !== null || id === CHUNK) throw new Error('The secondary WAV is incomplete.'); return null; }
    if (id === CHUNK) {
      if (encoded !== null || size > MAX_BYTES) throw new Error('Invalid secondary recording metadata.');
      encoded = await file.slice(offset + 8, offset + 8 + size).text();
    } else {
      keep.push(file.slice(offset, next));
      if (id === 'fmt ' && size >= 16) format = new DataView(await file.slice(offset + 8, offset + 24).arrayBuffer());
      if (id === 'data') audioBytes = audioBytes === null ? size : NaN;
    }
    offset = next;
  }
  if (encoded === null) return null;
  const align = format?.getUint16(12, true);
  if (offset !== file.size || format?.getUint16(0, true) !== 1 || !align || format.getUint16(2, true) * 2 !== align ||
      format.getUint16(14, true) !== 16 || !audioBytes || audioBytes % align !== 0)
    throw new Error('Unsupported secondary WAV format.');
  let map;
  try {
    const data = JSON.parse(encoded);
    if (data.sampleRate !== format.getUint32(4, true)) throw new Error('Sample rate mismatch.');
    map = validateSecondary(data, audioBytes / align);
  }
  catch { throw new Error('Invalid secondary recording metadata.'); }
  const payload = new Blob(keep);
  new DataView(head.buffer).setUint32(4, payload.size + 4, true);
  return {file:new File([head, payload], secondaryNames(map).wav, {type:'audio/wav'}), secondary:map};
}

// Each source occupies one contiguous span of the merged PCM.
export function secondaryAudioParts(file, map, format) {
  const groups = map.sources.map(() => []);
  for (const range of map.ranges) groups[range[2]].push(range);
  return map.sources.map((source, index) => {
    const ranges = groups[index];
    if (!ranges.length) return {source, ranges, pcm:null};
    const start = ranges[0][0];
    const [last, length] = ranges.at(-1);
    const pcm = file.slice(format.start + start * format.align, format.start + (last + length) * format.align);
    return {source, ranges, pcm};
  });
}

// Make a clean WAV for Soniox and express the timing ranges relative to that source's audio.
export async function secondaryClips(file, map) {
  const format = await wavFormat(file);
  if (!format || format.encoding !== 1 || format.bits !== 16 || format.sampleRate !== map.sampleRate)
    throw new Error('Unsupported secondary WAV format.');
  return secondaryAudioParts(file, map, format).map(({source, ranges, pcm}) => {
    if (!pcm) return {source, file:null, timing:null};
    const start = ranges[0][0];
    const blob = wavBlob([pcm], null, format);
    let timing = null;
    if (ranges[0].length === 4) {
      const {epoch, timeZone} = secondarySourceClock(source);
      timing = {
        sampleRate:format.sampleRate,
        timeZone,
        segments:ranges.map(([offset, size, , sourceStart]) =>
          [offset - start, size, epoch + sourceStart * 1000 / format.sampleRate]),
      };
    }
    const name = source.name.replace(/\.[^.]+$/, '.wav');
    return {source, file:new File([blob], name, {type:'audio/wav'}), timing};
  });
}

export function renderSecondary(map, texts) {
  return [secondaryNames(map).transcript, ...map.sources.map((source, index) =>
    `${source.date} ${source.time} — ${source.name}\n\n${texts[index] ?? '[No speech detected.]'}`
  )].join('\n\n');
}
