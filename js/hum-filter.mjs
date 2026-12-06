import { decodeFileChunks, wavFormat } from './file-audio.mjs?v=20261206-secondary-hum';

// Also read profiles saved by the original console tool on this origin.
export const HUM_PROFILE_KEY = 'whisper-clone:hum-notch:v1';
const MIN_HZ = 25, MAX_HZ = 300, Q = 5;
export const validHumFrequency = value => Number.isFinite(value) && value >= MIN_HZ && value <= MAX_HZ;

export async function measureHum(file) {
  const format = await wavFormat(file);
  const {sampleRate, channels, size, align} = format || {};
  if (!format || size / align < sampleRate * 2)
    throw new Error('Choose a WAV with at least two seconds of steady hum and no speech.');
  const stride = Math.max(1, Math.floor(sampleRate / 1200));
  const endFrame = Math.min(size / align, sampleRate * 8);
  const count = Math.floor(endFrame / stride);
  const signals = Array.from({length:channels}, () => new Float64Array(count));
  let sample = 0;
  for await (const {channelData} of decodeFileChunks(file, {wavCrop:{startFrame:0, endFrame, sampleRate}})) {
    for (let i = 0; i < channelData[0].length && sample < count * stride; i++, sample++) {
      const bin = Math.floor(sample / stride);
      for (let ch = 0; ch < channels; ch++) signals[ch][bin] += channelData[ch][i] / stride;
    }
  }
  let energy = 0;
  for (const signal of signals) for (let i = 0; i < count; i++) {
    signal[i] *= 0.5 - 0.5 * Math.cos(2 * Math.PI * i / (count - 1));
    energy += signal[i] ** 2;
  }
  // Goertzel analysis at half-Hz intervals. Sum channel powers so a hum in
  // opposite phase across the two channels cannot cancel during measurement.
  const firstHz = MIN_HZ - 6;
  const power = Float64Array.from({length:2 * (MAX_HZ + 6 - firstHz) + 1}, (_, bin) => {
    const coefficient = 2 * Math.cos(2 * Math.PI * (firstHz + bin / 2) * stride / sampleRate);
    let total = 0;
    for (const signal of signals) {
      let previous = 0, older = 0;
      for (const x of signal) {
        const next = x + coefficient * previous - older;
        older = previous;
        previous = next;
      }
      total += previous ** 2 + older ** 2 - coefficient * previous * older;
    }
    return total;
  });
  let best = -1;
  for (let i = 12; i < power.length - 12; i++) {
    const nearby = (power[i - 12] + power[i - 6] + power[i + 6] + power[i + 12]) / 4;
    if (power[i] > 10 * nearby && power[i] > energy * count * .01 &&
        power[i] >= power[i - 1] && power[i] >= power[i + 1] &&
        (best < 0 || power[i] > power[best])) best = i;
  }
  if (best < 0) throw new Error('No clear hum found between 25 and 300 Hz. Try a clip with only the hum.');
  return firstHz + best / 2;
}

export async function* removeHum(chunks, frequency) {
  if (!validHumFrequency(frequency)) throw new Error('Capture a hum profile before using hum removal.');
  let sampleRate, state1, state2, b0, b1, a2;
  for await (const chunk of chunks) {
    if (!sampleRate) {
      sampleRate = chunk.sampleRate;
      const phase = 2 * Math.PI * frequency / sampleRate;
      const alpha = Math.sin(phase) / (2 * Q);
      b0 = 1 / (1 + alpha);
      b1 = -2 * Math.cos(phase) * b0;
      a2 = (1 - alpha) * b0;
      state1 = new Float64Array(chunk.channelData.length);
      state2 = new Float64Array(state1.length);
    }
    if (chunk.sampleRate !== sampleRate || chunk.channelData.length !== state1.length)
      throw new Error('The audio format changed while removing hum.');
    const channelData = chunk.channelData.map((source, ch) => {
      const filtered = new Float32Array(source.length);
      let first = state1[ch], second = state2[ch];
      for (let i = 0; i < source.length; i++) {
        const x = source[i], y = b0 * x + first;
        first = b1 * (x - y) + second;
        second = b0 * x - a2 * y;
        filtered[i] = Math.max(-1, Math.min(1, y));
      }
      state1[ch] = first; state2[ch] = second;
      return filtered;
    });
    yield { ...chunk, channelData };
  }
}
