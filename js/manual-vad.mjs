import { prepareAudio } from './audio-import.mjs?v=20261214-timeline';

const active = new Map();
// Web Audio decodes to the context rate. Read the MP3 frame header first so
// a recorder's MP3 is decoded at its own rate when the format is recognized.
async function mp3SampleRate(file) {
  if (!/\.mp3$/i.test(file.name)) return null;
  const tag = new Uint8Array(await file.slice(0, 10).arrayBuffer());
  let offset = 0;
  if (tag.length === 10 && tag[0] === 73 && tag[1] === 68 && tag[2] === 51 && tag.subarray(6).every(n => n < 128))
    offset = 10 + tag.subarray(6).reduce((size, byte) => size * 128 + byte, 0) + (tag[3] === 4 && tag[5] & 16 ? 10 : 0);
  const header = new Uint8Array(await file.slice(offset, offset + 4).arrayBuffer());
  if (header.length < 4 || header[0] !== 255 || (header[1] & 230) !== 226) return null;
  const version = (header[1] >> 3) & 3, rate = [44100, 48000, 32000][(header[2] >> 2) & 3];
  return version === 1 || !rate ? null : rate / (version === 3 ? 1 : version === 2 ? 2 : 4);
}

async function decodeNative(file, requestedRate) {
  const Context = globalThis.OfflineAudioContext || globalThis.webkitOfflineAudioContext;
  if (!Context) throw new Error('This browser cannot decode this audio format. Use WAV or FLAC.');
  const context = new Context(1, 1, requestedRate || await mp3SampleRate(file) || 16000);
  let buffer;
  try { buffer = await context.decodeAudioData(await file.arrayBuffer()); }
  catch { throw new Error('This audio file could not be decoded. Nothing was uploaded.'); }
  return { sampleRate: buffer.sampleRate,
    channelData: Array.from({ length: buffer.numberOfChannels }, (_, i) => buffer.getChannelData(i).slice()) };
}

function createVADRunner() {
  if (typeof Worker === 'undefined') throw new Error('Audio preparation requires a browser with Web Worker support.');
  const worker = new Worker(new URL('./manual-vad-worker.mjs?v=20261214-timeline', import.meta.url), {type:'module'});
  let pending = null, closed = false;
  const finish = (error, result) => {
    const job = pending; pending = null;
    if (job) error ? job.reject(error) : job.resolve(result);
  };
  const close = (error = new Error('Audio preparation cancelled.')) => {
    if (closed) return; closed = true; active.delete(worker); worker.terminate(); finish(error);
  };
  active.set(worker, close);
  worker.onerror = () => close(new Error('The VAD worker could not run. Nothing was uploaded.'));
  worker.onmessageerror = () => close(new Error('The VAD result could not be read. Nothing was uploaded.'));
  worker.onmessage = async ({data}) => {
    const job = pending;
    if (!job || closed) return;
    if (data.decodeNative) {
      try {
        const nativeAudio = await decodeNative(job.prepared.file, data.sampleRate);
        if (!closed && pending === job) worker.postMessage({nativeAudio}, nativeAudio.channelData.map(channel => channel.buffer));
      } catch (error) { finish(error); }
    } else if (typeof data.progress === 'number') job.progress(data.progress);
    else finish(data.error ? new Error(data.error) : null, data.result);
  };
  return {
    run(prepared, progress) {
      if (closed) return Promise.reject(new Error('Audio preparation cancelled.'));
      if (pending) return Promise.reject(new Error('Audio preparation is already running.'));
      return new Promise((resolve, reject) => {
        pending = {prepared, progress, resolve, reject};
        try { worker.postMessage({prepared}); } catch (error) { finish(error); }
      });
    }, close,
  };
}
async function runVAD(prepared, progress) {
  const runner = createVADRunner();
  try { return await runner.run(prepared, progress); }
  finally { runner.close(); }
}
// A batch loads one model, resets inference state between source files, and
// releases the worker on success, failure or page close.
export function createManualVADSession(processing = {}) {
  const runner = createVADRunner();
  return {
    prepare:(file, status, includeSourceOffsets = false, wavCrop, audioRanges) => prepareManualAudio(file, status,
      (prepared, progress) => runner.run({ ...prepared, ...processing, includeSourceOffsets, wavCrop, audioRanges }, progress), processing),
    close:runner.close,
  };
}

export async function prepareManualAudio(file, onStatus = () => {}, run = runVAD, processing = {}) {
  onStatus('Reading recording metadata…');
  const prepared = await prepareAudio(file, value => onStatus(`Reading recording metadata… ${Math.round(value * 100)}%`));
  if (prepared.empty) return processing.durationOnly ? {durationMs:0} : prepared;
  const useVAD = processing.detector !== 'none';
  const operation = useVAD ? 'Detecting speech' : processing.humFrequency === undefined ? 'Preparing audio' : 'Removing hum';
  onStatus(useVAD ? 'Loading speech detector…' : operation + '…');
  const result = await run(prepared, value => onStatus(`${operation}… ${Math.round(value * 100)}%`));
  if (processing.durationOnly) {
    if (!Number.isFinite(result?.durationMs) || result.durationMs < 0) throw new Error('Silero did not return a valid duration.');
    return result;
  }
  if (!result?.empty && (!result?.file || result.file.type !== 'audio/wav')) throw new Error('Audio preparation did not produce readable WAV audio. Nothing was uploaded.');
  return result;
}

export function cancelManualVAD() { for (const cancel of [...active.values()]) cancel(); }
