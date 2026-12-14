import test from 'node:test';
import assert from 'node:assert/strict';
import { wavBlob } from '../js/audio.mjs';
import { decodeFileChunks } from '../js/file-audio.mjs';
import { keepDecodedAudio, trimDecodedAudio } from '../js/file-vad.mjs';
import { prepareAudio } from '../js/audio-import.mjs';
import { sortSecondaryFiles, secondaryClips } from '../js/secondary-sections.mjs';
import { mergeSecondaryRecordings } from '../js/secondary-recordings.mjs';
import { inspectCropTimeline, planSecondaryCrop, readCropClock } from '../js/secondary-crop.mjs';

const rate = 16000;
const name = '2026-12-14_12-00-00_to_12-00-12_(0m4s).wav';
const file = new File([wavBlob([new Int16Array(rate * 4).fill(1000)], {
  version:1, sampleRate:rate, timeZone:'Europe/Oslo',
  segments:[[0,rate * 2,Date.parse('2026-12-14T11:00:01Z')],[rate * 2,rate * 2,Date.parse('2026-12-14T11:00:10Z')]],
})], name, {type:'audio/wav'});
const clock = time => readCropClock('2026-12-14', time);

test('capture-clock ranges skip removed silence and preserve embedded clocks after export and reimport', async () => {
  const timeline = await inspectCropTimeline(sortSecondaryFiles([file]));
  assert.throws(()=>planSecondaryCrop(timeline,'clock',[[clock('12:00:04'),clock('12:00:09')]]),/no audio/);
  const plan = planSecondaryCrop(timeline,'clock',[[clock('12:00:02'),clock('12:00:11')]]);
  assert.deepEqual(plan.get(name),[[1000,3000]]);
  const output = await mergeSecondaryRecordings([file],()=>{},()=>({
    async prepare(file,_status,includeSourceOffsets,_crop,audioRanges) {
      return keepDecodedAudio({...await prepareAudio(file), includeSourceOffsets, audioRanges});
    },close(){},
  }),undefined,{detector:'none'},plan);
  const prepared = await prepareAudio(output.file);
  const exportedTimeline = await inspectCropTimeline(sortSecondaryFiles([output.file]));
  assert.deepEqual(planSecondaryCrop(exportedTimeline,'clock',[[clock('12:00:10'),clock('12:00:11')]]).get(output.file.name),[[1000,2000]]);
  const [clip] = await secondaryClips(prepared.file, prepared.secondary);
  assert.deepEqual(clip.timing.segments,[[0,rate,Date.parse('2026-12-14T11:00:02Z')],
    [rate,rate,Date.parse('2026-12-14T11:00:10Z')]]);
  assert.equal(clip.timing.timeZone,'Europe/Oslo');
});

test('elapsed ranges span selected files end to end, with overlaps counted only once', () => {
  const timeline = [{name:'one.wav',durationMs:4000,clocks:null}, {name:'two.mp3',durationMs:3000,clocks:null}];
  assert.throws(()=>planSecondaryCrop(timeline,'clock',[[0,1000]]),/Time within selection/);
  const plan = planSecondaryCrop(timeline,'elapsed',[[3000,5000],[4500,5500],[6250,7000]]);
  assert.deepEqual([...plan],[['one.wav',[[3000,4000]]],['two.mp3',[[0,1500],[2250,3000]]]]);
});

test('discontinuous frame cuts report original offsets for both WAV and browser-decoded audio', async () => {
  const audioRanges = [[500,1000],[2500,3000]];
  const fakeMP3 = new File(['foo'],'2026-12-14 120000.mp3');
  for (const input of [file, fakeMP3]) {
    const chunks = decodeFileChunks(input,{audioRanges,decodeOther:async()=>({sampleRate:rate,channelData:[new Float32Array(rate * 4)]})});
    const result = await keepDecodedAudio({file:input,audioRanges,includeSourceOffsets:true},chunks);
    assert.deepEqual(result.sourceOffsets,[[8000,8000],[40000,8000]]);
  }
});

test('a VAD segment spanning two crop windows maps back to both original offsets', async () => {
  const audioRanges = [[500,1000],[2500,3000]];
  let frames = 0;
  const processor = {
    process(frame) { frames += frame.length; return {msg:'SPEECH_START'}; },
    endSegment() { return {msg:'SPEECH_END',audio:new Float32Array(frames)}; },
    reset() {},
  };
  const chunks = decodeFileChunks(file,{audioRanges});
  const result = await trimDecodedAudio({...await prepareAudio(file), audioRanges, includeSourceOffsets:true},chunks,processor);
  assert.deepEqual(result.sourceOffsets,[[8000,8000],[40000,8000]]);
  assert.deepEqual(result.timing.segments,[[0,8000,Date.parse('2026-12-14T11:00:01.500Z')],
    [8000,8000,Date.parse('2026-12-14T11:00:10.500Z')]]);
});
