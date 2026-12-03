import { retainedSecondary } from './secondary-sections.mjs?v=20261203-secondary-per-file';
import { SAMPLE_RATE, VAD_RULES, interleavePCM, wavBlob } from './audio.mjs?v=20261203-native-rate';
import { validateTiming } from './wav-timing.mjs?v=20261203-native-rate';

// Streaming box resampling follows the averaging used by the pinned live VAD.
// Preserve fractional sample positions across decoder chunks, including 44.1 kHz.
export async function* vadFrames(chunks) {
  const size = VAD_RULES.frameSamples;
  let frame = new Float32Array(size), used = 0, total = 0, sampleRate;
  let weight = 0, sum = 0;
  for await (const chunk of chunks) {
    if (!Number.isFinite(chunk.sampleRate) || chunk.sampleRate < 1000 || chunk.sampleRate > 384000 ||
        !chunk.channelData?.length || chunk.channelData.some(ch => ch.length !== chunk.channelData[0].length))
      throw new Error('The decoded audio format is invalid.');
    sampleRate ??= chunk.sampleRate;
    if (sampleRate !== chunk.sampleRate) throw new Error('The audio sample rate changed.');
    const ratio = sampleRate / SAMPLE_RATE;
    for (let i = 0; i < chunk.channelData[0].length; i++) {
      let value = 0;
      for (const channel of chunk.channelData) value += channel[i] / chunk.channelData.length;
      if (!Number.isFinite(value)) throw new Error('The file contains invalid audio samples.');
      let left = 1;
      while (left > 1e-9) {
        const take = Math.min(left, ratio - weight);
        sum += value * take; weight += take; left -= take;
        if (weight >= ratio - 1e-9) {
          frame[used++] = sum / ratio; total++; weight = 0; sum = 0;
          if (used === size) { yield { frame, valid: size, total, progress: chunk.progress }; frame = new Float32Array(size); used = 0; }
        }
      }
    }
  }
  // Retain the last fractional sample instead of dropping a quiet final word.
  if (weight > 1e-9) {
    frame[used++] = sum / weight; total++;
    if (used === size) { yield { frame, valid: size, total, progress: 1 }; used = 0; }
  }
  if (used) yield { frame, valid: used, total, progress: 1 };
}

export function retainedTiming(timing, ranges, keptSamples) {
  if (!timing) return null;
  const segments = []; let offset = 0, index = 0;
  for (const [start, length] of ranges) {
    const end = start + length;
    while (index < timing.segments.length && timing.segments[index][0] + timing.segments[index][1] <= start) index++;
    for (let i = index; i < timing.segments.length && timing.segments[i][0] < end; i++) {
      const [at, size, epoch] = timing.segments[i], first = Math.max(start, at), count = Math.min(end, at + size) - first;
      if (count > 0) { segments.push([offset, count, epoch + (first - at) * 1000 / timing.sampleRate]); offset += count; }
    }
  }
  const result = validateTiming({ ...timing, segments }, keptSamples);
  if (!result) throw new Error('Original recording timestamps could not be preserved.');
  return result;
}

export async function trimDecodedAudio({ file, timing, secondary, includeSourceOffsets, wavCrop }, chunks, processor, progress = () => {}) {
  const parts = [], ranges = [], buffered = [];
  let cursor = 0, kept = 0, reported = -1, sampleRate, channels, written = 0;
  const sourceOffset = wavCrop?.startFrame ?? 0;
  const nativeFrame = sample => Math.min(written, Math.round(sample * sampleRate / SAMPLE_RATE));
  async function* trackSource() {
    for await (const chunk of chunks) {
      sampleRate ??= chunk.sampleRate;
      channels ??= chunk.channelData.length;
      if (chunk.channelData.length !== channels) throw new Error('The audio channel count changed.');
      buffered.push({start:written, end:written + chunk.channelData[0].length, data:chunk.channelData});
      written += chunk.channelData[0].length;
      yield chunk;
    }
  }
  const retain = event => {
    if (event.msg !== 'SPEECH_END' || !event.audio?.length) return;
    const start = nativeFrame(cursor - event.audio.length), end = nativeFrame(cursor);
    const originalStart = start + sourceOffset, previous = ranges.at(-1);
    if (start < 0 || (previous && originalStart < previous[0] + previous[1]))
      throw new Error('VAD returned invalid speech boundaries.');
    if (end <= start) return;
    let copied = 0;
    for (const chunk of buffered) {
      const first = Math.max(start, chunk.start), last = Math.min(end, chunk.end);
      if (last <= first) continue;
      parts.push(interleavePCM(chunk.data.map(ch => ch.subarray(first - chunk.start, last - chunk.start))));
      copied += last - first;
    }
    if (copied !== end - start) throw new Error('VAD speech could not be mapped to the original audio.');
    ranges.push([originalStart, copied]); kept += copied;
  };
  try {
    for await (const item of vadFrames(trackSource())) {
      cursor += item.frame.length;
      retain(await processor.process(item.frame));
      // Keep only source samples the detector could still emit as speech.
      if (Array.isArray(processor.audioBuffer)) {
        const first = nativeFrame(cursor - processor.audioBuffer.length * item.frame.length);
        while (buffered[0]?.end <= first) buffered.shift();
      }
      const percent = Math.floor(item.progress * 100);
      if (percent !== reported) { reported = percent; progress(Math.min(.99, item.progress)); }
    }
    retain(processor.endSegment());
    if (!kept) return { file: null, timing: null, empty: true };
    const map = retainedTiming(timing, ranges, kept);
    const result = new File([wavBlob(parts, null, {sampleRate, channels})], (file.name || 'audio').replace(/\.[^.]*$/, '') + '.wav', { type: 'audio/wav' });
    progress(1);
    return { file: result, timing: map, ...(includeSourceOffsets ? {sourceOffsets:ranges} : {}),
      ...(secondary ? {secondary:retainedSecondary(secondary, ranges, kept)} : {}) };
  } finally { processor.reset(); }
}
