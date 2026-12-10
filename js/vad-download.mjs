import { attachSecondary } from './secondary-sections.mjs?v=20261210-secondary-wav-names';
import { timingChunk } from './wav-timing.mjs?v=20261203-native-rate';

import { wavFormat } from './file-audio.mjs?v=20261203-native-rate';

// Manual VAD returns a clean provider WAV plus its separately composed clock
// map. Keep that map in downloaded WAVs so reimport can still label clock times.
export async function vadDownloadFile({ file, timing, secondary }) {
  const name = (file.name || 'audio.wav').replace(/\.[^.]*$/, '') + '-VAD.wav';
  if (!timing) {
    const result = new File([file], name, {type:'audio/wav'});
    return secondary ? attachSecondary(result, secondary) : result;
  }
  const format = await wavFormat(file);
  if (!format || format.encoding !== 1 || format.bits !== 16 || format.sampleRate !== timing.sampleRate)
    throw new Error('The VAD WAV could not be read.');
  const header = new Uint8Array(await file.slice(0, 12).arrayBuffer());
  const view = new DataView(header.buffer);
  const samples = format.size / format.align;
  const metadata = timingChunk(timing, samples);
  if (!metadata) throw new Error('Original recording timestamps could not be saved.');
  const size = file.size + metadata.length;
  if (size - 8 > 0xffffffff) throw new Error('The processed audio is too large for a WAV file.');
  view.setUint32(4, size - 8, true);
  // Blob slices avoid copying a long recording into a second PCM buffer.
  const result = new File([header, file.slice(12), metadata], name, {type:'audio/wav'});
  return secondary ? attachSecondary(result, secondary, samples) : result;
}
