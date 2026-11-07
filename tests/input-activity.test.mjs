import test from 'node:test';
import assert from 'node:assert/strict';
import { inputActivityInfo, inputActivityLabel } from '../js/input-activity.mjs';
import { Recorder } from '../js/recorder.mjs';

const epoch = new Date(2026, 9, 21, 16, 3, 12).getTime();
const sound = new Float32Array(1536).fill(0.02);
const activity = lastSpeechAt => ({ inputActivityVersion: 2, lastSpeechAt });

test('speech labels expire after 30 seconds and preserve local clocks and older dates', () => {
  assert.equal(inputActivityLabel({}, epoch), 'Speech activity unavailable');
  assert.equal(inputActivityLabel(activity(null), epoch), 'No speech detected yet');
  assert.equal(inputActivityLabel(activity(epoch), epoch + 5000), 'Speech detected within 30s · 16:03:12 · 5s ago');
  assert.match(inputActivityLabel(activity(epoch), epoch + 30000), /^Speech detected within 30s/);
  assert.match(inputActivityLabel(activity(epoch), epoch + 30001), /^No speech start in past 30s/);
  assert.equal(inputActivityLabel(activity(epoch), epoch + 120000), 'No speech start in past 30s · 16:03:12 · 2m ago');
  assert.equal(inputActivityLabel(activity(epoch), epoch + 3720000), 'No speech start in past 30s · 16:03:12 · 1h 2m ago');
  assert.equal(inputActivityLabel(activity(epoch), epoch + 86400000), 'No speech start in past 30s · 2026-10-21 16:03:12 · 24h 0m ago');
  assert.equal(inputActivityLabel(activity(epoch + 1000), epoch), 'Speech detected within 30s · 16:03:13 · 0s ago');
});

test('unsupported or malformed device activity never appears as silence', () => {
  for (const value of [{}, { inputActivityVersion: 2 }, { inputActivityVersion: 1, lastSoundAt: epoch },
    { ...activity(null), inputActivityVersion: 3 },
    activity('16:03'), activity(0), activity(-1), activity(Infinity), activity(epoch + 10000)]) {
    assert.deepEqual(inputActivityInfo(value, epoch), {});
    assert.equal(inputActivityLabel(value, epoch), 'Speech activity unavailable');
  }
  assert.deepEqual(inputActivityInfo({ ...activity(epoch), samples: sound, level: 0.02 }, epoch), activity(epoch));
});

test('only Silero speech starts update activity, with capture guards and recording resets', async () => {
  let now = epoch;
  const captures = [], recorder = new Recorder({ now: () => now, createVAD: async options => {
    captures.push(options);
    return { drainAndPause: async () => {}, destroy() {}, stream: { getTracks: () => [] } };
  } });
  await recorder.command('start');
  assert.equal(recorder.lastSpeechAt, null);
  captures[0].onInputFrame?.(sound);
  captures[0].onFrameProcessed({ isSpeech: 0.1 }, sound);
  captures[0].onVADMisfire();
  assert.equal(recorder.lastSpeechAt, null, 'raw volume and VAD frames do not count as speech starts');
  now += 1000; captures[0].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, now);
  assert.equal(recorder.samples, 0, 'activity monitoring does not add audio');
  const first = now;
  now += 60000; captures[0].onFrameProcessed({ isSpeech: 0.9 }, sound);
  assert.equal(recorder.lastSpeechAt, first, 'ongoing speech does not manufacture another start event');
  await recorder.command('pause'); captures[0].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, first);
  await recorder.command('resume');
  captures[0].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, first, 'old capture callbacks cannot update the resumed capture');
  captures[1].onSpeechStart(now - 5000);
  assert.equal(recorder.lastSpeechAt, now - 5000, 'delayed inference uses the audio capture time');
  captures[1].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, now);
  const last = now;
  now += 1000;
  const finished = await recorder.command('stop');
  captures[1].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, last);
  assert.equal(finished.blob, null, 'the monitor does not add audio to the VAD output');
  await recorder.command('start');
  assert.equal(recorder.lastSpeechAt, null);
  captures[1].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, null);
  captures[2].onSpeechStart();
  const beforeAbort = recorder.lastSpeechAt;
  const abort = recorder.command('abort'); now += 1000; captures[2].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, beforeAbort, 'Abort invalidates callbacks immediately');
  await abort;
  await recorder.command('start');
  assert.equal(recorder.lastSpeechAt, null);
  recorder.dispose(); captures[3].onSpeechStart();
  assert.equal(recorder.lastSpeechAt, null);
});
