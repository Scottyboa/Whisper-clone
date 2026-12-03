// Keep timing only for frames still retained by the pinned VAD's audioBuffer.
export class CaptureTiming {
  constructor() { this.frames = []; }
  add(samples, epoch, native) { this.frames.push({ samples, epoch, native }); }
  retain(count) {
    if (!count) this.frames = [];
    else if (this.frames.length > count) this.frames = this.frames.slice(-count);
  }
  nativeSpeech(samples, sampleRate) {
    const frames = [];
    let remaining = samples;
    for (let i = this.frames.length - 1; i >= 0 && remaining > 0; i--) {
      const frame = this.frames[i];
      if (!frame.native || frame.samples > remaining) return null;
      frames.push(frame);
      remaining -= frame.samples;
    }
    if (remaining || !frames.length) return null;
    const parts = [], timing = [];
    let length = 0;
    for (const {native, epoch} of frames.reverse()) {
      if (!native.length) continue;
      const previous = timing.at(-1);
      if (previous && Math.abs(previous[2] + previous[1] * 1000 / sampleRate - epoch) < 1)
        previous[1] += native.length;
      else timing.push([length, native.length, epoch]);
      parts.push(native);
      length += native.length;
    }
    return length ? {parts, length, sampleRate, timing:timing.every(segment => Number.isFinite(segment[2])) ? timing : null} : null;
  }
  speech(samples) {
    const pieces = []; let remaining = samples;
    for (let i = this.frames.length - 1; i >= 0 && remaining > 0; i--) {
      const frame = this.frames[i], length = Math.min(remaining, frame.samples);
      if (!Number.isFinite(frame.epoch)) return null;
      pieces.push([length, frame.epoch + (frame.samples - length) / 16]); remaining -= length;
    }
    if (remaining || !pieces.length) return null;
    const result = []; let offset = 0;
    for (const [length, epoch] of pieces.reverse()) {
      const previous = result.at(-1);
      if (previous && Math.abs(previous[2] + previous[1] / 16 - epoch) < 1) previous[1] += length;
      else result.push([offset, length, epoch]);
      offset += length;
    }
    return result;
  }
}
