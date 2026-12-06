import { VAD_RULES } from './audio.mjs?v=20261203-native-rate';
import { decodeFileChunks, decodedChunks } from './file-audio.mjs?v=20261206-secondary-hum';
import { keepDecodedAudio, trimDecodedAudio } from './file-vad.mjs?v=20261206-secondary-hum';
import { removeHum } from './hum-filter.mjs?v=20261206-secondary-hum';

let nativeResolve, nativeReject, modelPromise;
const thresholds = {
  silero:[[VAD_RULES.positiveSpeechThreshold, VAD_RULES.negativeSpeechThreshold], [.25, .20], [.20, .15]],
  firered:[[.40, .30], [.30, .23], [.20, .15]],
};
async function getProcessor(detector, sensitivity) {
  if (!modelPromise) modelPromise = (async () => {
    const [positiveSpeechThreshold, negativeSpeechThreshold] = thresholds[detector][sensitivity];
    const rules = {...VAD_RULES, positiveSpeechThreshold, negativeSpeechThreshold};
    if (detector === 'firered') {
      const { createFireRedProcessor } = await import('./firered-vad.mjs?v=20261206-secondary-hum');
      return createFireRedProcessor(rules);
    }
    await import('../vendor/ort/ort.min.js');
    await import('../vendor/vad/bundle.min.js');
    const model = await self.vad.NonRealTimeVAD.new({ ...rules,
      modelURL: new URL('../vendor/vad/silero_vad_legacy.onnx', import.meta.url).href,
      ortConfig: ort => {
        ort.env.wasm.wasmPaths = new URL('../vendor/ort/', import.meta.url).href;
        ort.env.wasm.numThreads = 1;
      },
    });
    return model.frameProcessor;
  })();
  return modelPromise;
}
self.onmessage = async ({ data }) => {
  if (data.nativeAudio || data.nativeError) {
    if (data.nativeError) nativeReject?.(new Error(data.nativeError));
    else nativeResolve?.(data.nativeAudio);
    return;
  }
  try {
    const {prepared} = data;
    const {detector = 'silero', sensitivity = 0, humFrequency} = prepared;
    const processor = detector === 'none' ? null : await getProcessor(detector, sensitivity);
    const decodeOther = sampleRate => new Promise((resolve, reject) => {
      nativeResolve = resolve; nativeReject = reject; self.postMessage({ decodeNative: true, sampleRate });
    });
    const chunks = decodeFileChunks(prepared.file, {
      wavCrop: prepared.wavCrop,
      flacDecoder: async () => {
        const { FLACDecoder } = await import('../vendor/flac/flac-decoder.min.mjs');
        const decoder = new FLACDecoder(); await decoder.ready; return decoder;
      },
      decodeOther,
    });
    const progress = value => self.postMessage({ progress: value });
    const prepare = decoded => {
      const audio = humFrequency === undefined ? decoded : removeHum(decoded, humFrequency);
      if (!processor) return keepDecodedAudio(prepared, audio, progress);
      processor.reset(); processor.resume();
      return trimDecodedAudio(prepared, audio, processor, progress);
    };
    let result;
    try { result = await prepare(chunks); }
    catch (error) {
      // Bound native fallback allocations on unusual FLACs. Long files keep the
      // streaming path or fail before upload; a decoder failure never sends raw audio.
      if (!error.nativeExpected || error.nativeExpected > 32000000) throw error;
      const native = await decodeOther(error.nativeRate);
      if (native.sampleRate !== error.nativeRate || native.channelData.some(ch => Math.abs(ch.length - error.nativeExpected) > 1)) throw error;
      result = await prepare(decodedChunks(native));
    }
    self.postMessage({ result });
  } catch (error) { self.postMessage({ error: error.message || 'Audio preparation failed.' }); }
};
