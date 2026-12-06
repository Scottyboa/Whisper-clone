// FireRed expects Kaldi-compatible 80-bin features: 25 ms windows, a 10 ms
// hop, DC removal, pre-emphasis, Povey window and model CMVN, without dither.
function makeFbank(cmvn) {
  const view = new DataView(cmvn), bins = 80, hop = 160, width = 400, fft = 512;
  if (view.byteLength !== 1311 || view.getUint32(6, true) !== 2 || view.getUint32(11, true) !== 81) {
    throw new Error("Invalid FireRedVAD CMVN statistics.");
  }
  const count = view.getFloat64(15 + 80 * 8, true);
  const means = new Float64Array(bins), scales = new Float64Array(bins);
  for (let i = 0; i < bins; i++) {
    means[i] = view.getFloat64(15 + i * 8, true) / count;
    scales[i] = 1 / Math.sqrt(Math.max(1e-20, view.getFloat64(15 + (81 + i) * 8, true) / count - means[i] ** 2));
  }
  const mel = hz => 1127 * Math.log1p(hz / 700);
  const low = mel(20), step = (mel(8000) - low) / (bins + 1);
  const weights = Array.from({length:bins}, (_, i) => {
    const left = low + i * step, center = left + step, right = center + step;
    const points = [];
    for (let k = 0; k < fft / 2; k++) {
      const x = mel(k * 16000 / fft);
      if (x > left && x < right) points.push([k, x < center ? (x - left) / step : (right - x) / step]);
    }
    return points;
  });
  const window = Float64Array.from({length:width}, (_, i) =>
    (0.5 - 0.5 * Math.cos(2 * Math.PI * i / (width - 1))) ** 0.85);
  const reversed = Uint16Array.from({length:fft}, (_, index) => {
    let result = 0;
    for (let bit = 0; bit < 9; bit++, index >>= 1) result = (result << 1) | (index & 1);
    return result;
  });
  const cos = Float64Array.from({length:fft / 2}, (_, k) => Math.cos(-2 * Math.PI * k / fft));
  const sin = Float64Array.from({length:fft / 2}, (_, k) => Math.sin(-2 * Math.PI * k / fft));
  const real = new Float64Array(fft), imag = new Float64Array(fft), power = new Float64Array(fft / 2);
  let remaining = new Float32Array(0);

  return {
    reset() { remaining = new Float32Array(0); },
    extract(frame) {
      const input = new Float32Array(remaining.length + frame.length);
      input.set(remaining); input.set(frame, remaining.length);
      const rows = Math.max(0, 1 + Math.floor((input.length - width) / hop));
      const output = new Float32Array(rows * bins);
      for (let row = 0; row < rows; row++) {
        const at = row * hop;
        let mean = 0;
        for (let i = 0; i < width; i++) mean += input[at + i];
        mean /= width;
        real.fill(0); imag.fill(0);
        let previous = input[at] - mean;
        for (let i = 0; i < width; i++) {
          const sample = input[at + i] - mean;
          real[reversed[i]] = (sample - 0.97 * previous) * 32768 * window[i];
          previous = sample;
        }
        for (let size = 2; size <= fft; size *= 2) {
          const half = size / 2;
          for (let start = 0; start < fft; start += size) {
            for (let i = 0; i < half; i++) {
              const a = start + i, b = a + half, k = i * fft / size;
              const re = real[b] * cos[k] - imag[b] * sin[k];
              const im = real[b] * sin[k] + imag[b] * cos[k];
              real[b] = real[a] - re; imag[b] = imag[a] - im;
              real[a] += re; imag[a] += im;
            }
          }
        }
        for (let k = 0; k < power.length; k++) power[k] = real[k] ** 2 + imag[k] ** 2;
        for (let i = 0; i < bins; i++) {
          let energy = 0;
          for (const [k, weight] of weights[i]) energy += power[k] * weight;
          output[row * bins + i] = (Math.log(Math.max(1.1920929e-7, energy)) - means[i]) * scales[i];
        }
      }
      remaining = input.slice(rows * hop);
      return output;
    },
  };
}

export async function createFireRedProcessor(rules) {
  const assets = 'https://raw.githubusercontent.com/eschmidbauer/fireredvad-onnx/faa757dafa0058d0b231ec82e084ec910a3a46d5/onnx_models/';
  const runtime = 'https://cdn.jsdelivr.net/npm/onnxruntime-web@1.22.0/dist/';
  const load = async (name, sha256) => {
    const response = await fetch(assets + name, {credentials:'omit', referrerPolicy:'no-referrer'});
    if (!response.ok) throw new Error('Could not load FireRedVAD model assets.');
    const bytes = await response.arrayBuffer();
    const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
    if (Array.from(digest, value => value.toString(16).padStart(2, '0')).join('') !== sha256)
      throw new Error('Could not verify the FireRedVAD model assets.');
    return bytes;
  };
  const [ort, model, cmvn] = await Promise.all([
    import(runtime + 'ort.wasm.min.mjs'),
    load('fireredvad_stream_vad_with_cache.onnx', '9d67fa8cc3c0d54b3a3f83b2f6905d98a2740693635296bd2fde5679f3ab2f11'),
    load('cmvn.ark', 'c87f6f13edf0f0ec7535ddfc9cc3387d9268cb234b70182d566c5e2edf3ca473'),
  ]);
  ort.env.wasm.numThreads = 1;
  ort.env.wasm.wasmPaths = runtime;
  self.ort = ort;
  await import('../vendor/vad/bundle.min.js');
  const modelSession = await ort.InferenceSession.create(model, {executionProviders:['wasm']});
  const fbank = makeFbank(cmvn), shape = [8, 1, 128, 19], smooth = [];
  let cache;
  const reset = () => {
    fbank.reset();
    smooth.length = 0;
    cache = new ort.Tensor('float32', new Float32Array(8 * 128 * 19), shape);
  };
  return new self.vad.FrameProcessor(async frame => {
    const features = fbank.extract(frame);
    if (!features.length) return {isSpeech:0, notSpeech:1};
    const result = await modelSession.run({
      feat:new ort.Tensor('float32', features, [1, features.length / 80, 80]),
      caches_in:cache,
    });
    cache = result.caches_out;
    let speech = 0;
    for (const probability of result.probs.data) {
      smooth.push(probability);
      if (smooth.length > 5) smooth.shift();
      speech = Math.max(speech, smooth.reduce((sum, value) => sum + value, 0) / smooth.length);
    }
    return {isSpeech:speech, notSpeech:1 - speech};
  }, reset, rules);
}
