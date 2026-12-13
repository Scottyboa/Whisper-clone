import { createManualVADSession } from './manual-vad.mjs?v=20261213-secondary-reimport';
import { SAMPLE_RATE, interleavePCM, wavBlob } from './audio.mjs?v=20261203-native-rate';
import { decodeFileChunks, wavFormat } from './file-audio.mjs?v=20261203-native-rate';
import { vadFrames } from './file-vad.mjs?v=20261213-secondary-reimport';
import { sortSecondaryFiles, validateSecondary, secondaryNames, attachSecondary, secondaryAudioParts } from './secondary-sections.mjs?v=20261213-secondary-reimport';

// All sources in one WAV need a common format. For mixed recordings, use
// the legacy 16 kHz mono format and convert only the retained audio.
async function appendAtCommonRate(pcm, format, parts) {
  if (format.sampleRate === SAMPLE_RATE && format.channels === 1) {
    parts.push(pcm);
    return pcm.size / format.align;
  }
  let written = 0;
  for await (const {frame, valid} of vadFrames(decodeFileChunks(wavBlob([pcm], null, format)))) {
    parts.push(interleavePCM([frame.subarray(0, valid)]));
    written += valid;
  }
  return written;
}

async function prepareSecondaryRecordings(files, onStatus, createSession, wavCrop, processing) {
  const items = sortSecondaryFiles(files), processed = [];
  if (wavCrop && items.length !== 1) throw new Error('Choose one WAV to crop.');
  const session = createSession(processing);
  try {
    for (const [index, {file, source}] of items.entries()) {
      const stamped = source.time.length === 8;
      const result = await session.prepare(file, text => onStatus(`Secondary rec ${index + 1}/${items.length} · ${file.name} · ${text}`),
        stamped, wavCrop);
      if (result.empty) continue;
      const format = await wavFormat(result.file);
      if (!format || format.encoding !== 1 || format.bits !== 16 || !format.size)
        throw new Error(`Audio processing returned an unreadable WAV for ${file.name}.`);
      processed.push({index, result, format});
    }
  } finally { session.close(); }
  return {sources:items.map(item => item.source), processed, vad:processing.detector !== 'none'};
}

function assemblySources(sources, processed) {
  const byInput = new Map(processed.map(entry => [entry.index, entry]));
  const sections = sources.flatMap(({name}, index) => {
    const entry = byInput.get(index);
    if (!entry) return [{name}];
    const {format, result} = entry;
    if (result.secondary) {
      return secondaryAudioParts(result.file, result.secondary, format).map(({source, ranges, pcm}) => ({
        name:source.name, format, pcm, offsets:ranges.map(([, length, , start]) => [start, length]),
      }));
    }
    return [{name, format, pcm:result.file.slice(format.start, format.start + format.size), offsets:result.sourceOffsets}];
  });
  return sortSecondaryFiles(sections);
}

export async function assembleSecondaryRecordings({sources:inputs, processed, vad}, onStatus) {
  if (!processed.length) return {empty:true};

  const entries = assemblySources(inputs, processed);
  const sources = entries.map(({source}) => source);
  const parts = [], ranges = [];
  const first = processed[0].format;
  const mixed = processed.some(({format}) => format.sampleRate !== first.sampleRate || format.channels !== first.channels);
  const sampleRate = mixed ? SAMPLE_RATE : first.sampleRate, channels = mixed ? 1 : first.channels;
  let samples = 0;
  if (mixed) onStatus('Secondary rec · matching audio formats…');
  for (const [index, {file:{pcm, format, offsets}, source}] of entries.entries()) {
    if (!pcm) continue;
    let count;
    if (mixed) count = await appendAtCommonRate(pcm, format, parts);
    else {
      count = pcm.size / format.align;
      parts.push(pcm);
    }
    if (source.time.length === 8) {
      const convert = sample => Math.ceil(sample * sampleRate / format.sampleRate);
      let sourceTotal = 0, previousEnd = 0;
      for (const [sourceStart, length] of offsets || []) {
        const start = convert(sourceTotal);
        sourceTotal += length;
        const size = convert(sourceTotal) - start;
        if (!size) continue;
        const at = Math.max(previousEnd, convert(sourceStart));
        ranges.push([samples + start, size, index, at]);
        previousEnd = at + size;
      }
      if (sourceTotal !== pcm.size / format.align || convert(sourceTotal) !== count)
        throw new Error(`Original recording timestamps could not be preserved for ${source.name}.`);
    } else ranges.push([samples, count, index]);
    samples += count;
  }
  const version = sources.some(source => source.time.length === 8) ? 4 : 3;
  const secondary = validateSecondary({version,sampleRate,sources,ranges,vad}, samples);
  const names = secondaryNames(secondary);
  const clean = new File([wavBlob(parts, null, {sampleRate, channels})], names.wav, {type:'audio/wav'});
  const file = await attachSecondary(clean, secondary, samples);
  onStatus(`Secondary rec · ${inputs.length} files processed · merged WAV ready`);
  return {file, secondary};
}

export async function mergeSecondaryRecordings(files, onStatus = () => {}, createSession = createManualVADSession, wavCrop, processing = {}) {
  const prepared = await prepareSecondaryRecordings(files, onStatus, createSession, wavCrop, processing);
  return assembleSecondaryRecordings(prepared, onStatus);
}

export async function measureSecondaryDuration(files, onStatus, wavCrop, processing) {
  const prepared = await prepareSecondaryRecordings(files, onStatus, createManualVADSession, wavCrop,
    {...processing, detector:'silero'});
  const durations = prepared.sources.map(({name}) => ({name, durationMs:0}));
  let totalMs = 0;
  for (const {index, format} of prepared.processed) {
    const durationMs = format.size / format.align * 1000 / format.sampleRate;
    durations[index].durationMs = durationMs;
    totalMs += durationMs;
  }
  return {totalMs, durations, prepared};
}
