import { renderSecondary, secondaryClips, secondaryNames } from './secondary-sections.mjs?v=20261210-secondary-wav-names';
import { clockLabel } from './wav-timing.mjs?v=20261203-native-rate';
import { prepareAudio } from './audio-import.mjs?v=20261210-secondary-wav-names';
import { prepareManualAudio } from './manual-vad.mjs?v=20261210-secondary-wav-names';
import { CONFIG } from './config.mjs?v=20261212-soniox-v6';
import { enhanceAudioFile } from './audio-enhancement.mjs?v=20261203-native-rate';

export function renderTranscript(result, speakers, timing = null) {
  const tokens = Array.isArray(result.tokens) ? result.tokens : [];
  if (!speakers || !tokens.some(token => token.speaker != null)) {
    return (result.text || tokens.map(token => token.text || '').join('')).trim();
  }
  const lines = []; let current = null, text = '', startedAt = null;
  const flush = () => {
    const stamp = clockLabel(timing, startedAt);
    if (text.trim()) lines.push(`${stamp ? `(${stamp}) ` : ''}${current == null ? '' : `Speaker ${current}: `}${text.trim()}`);
    text = ''; startedAt = null;
  };
  for (const token of tokens) {
    const next = token.speaker ?? current;
    if (next !== current && text.trim()) flush();
    current = next;
    if (startedAt == null && token.text?.trim() && Number.isFinite(token.start_ms)) startedAt = token.start_ms;
    text += token.text || '';
  }
  flush(); return lines.join('\n\n');
}

const wait = ms => new Promise(resolve => setTimeout(resolve, ms));
const CLEANUP_WARNING = 'Provider cleanup failed. Remove this upload from your Soniox account.';
async function transcribeAudio(file, apiKey, speakers, onStatus, onResult, signal) {
  let fileId, transcriptionId;
  const request = async (path, options = {}) => {
    const response = await fetch(`${CONFIG.sonioxBase}/${path}`, {
      ...options, cache: 'no-store', signal: AbortSignal.timeout(300000),
      headers: { Authorization: `Bearer ${apiKey}`, ...options.headers },
    });
    if (!response.ok) {
      const error = new Error(`Soniox request failed (${response.status}).`);
      error.status = response.status; throw error;
    }
    return response;
  };
  const cleanup = async path => {
    for (let attempt = 0; attempt < 3; attempt++) {
      try { await request(path, { method: 'DELETE' }); return true; }
      catch (error) { if (error.status === 404) return true; }
      if (attempt < 2) await wait(1000 * (attempt + 1));
    }
    return false;
  };
  let cleanupOK = true;
  try {
    signal?.throwIfAborted();
    onStatus('Uploading…');
    const form = new FormData(); form.append('file', file, file.name);
    const upload = await (await request('files', { method: 'POST', body: form })).json();
    fileId = upload.id;
    if (!fileId) throw new Error('Soniox did not return a file ID.');
    signal?.throwIfAborted();
    const job = await (await request('transcriptions', { method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify({
      model: CONFIG.sonioxModel, file_id: fileId,
      enable_speaker_diarization: !!speakers, enable_language_identification: true,
    }) })).json();
    transcriptionId = job.id;
    if (!transcriptionId) throw new Error('Soniox did not return a transcription ID.');
    onStatus('Transcribing…');
    const deadline = Date.now() + 60 * 60 * 1000;
    while (true) {
      signal?.throwIfAborted();
      const state = await (await request(`transcriptions/${encodeURIComponent(transcriptionId)}`)).json();
      if (state.status === 'completed') break;
      if (state.status === 'error') throw new Error('Soniox could not transcribe this file.');
      if (Date.now() > deadline) throw new Error('Transcription timed out.');
      await wait(2000);
    }
    signal?.throwIfAborted();
    const result = await (await request(`transcriptions/${encodeURIComponent(transcriptionId)}/transcript`)).json();
    return onResult(result);
  } finally {
    if (transcriptionId) cleanupOK = await cleanup(`transcriptions/${encodeURIComponent(transcriptionId)}`) && cleanupOK;
    if (fileId) cleanupOK = await cleanup(`files/${encodeURIComponent(fileId)}`) && cleanupOK;
    if (!cleanupOK) onStatus(CLEANUP_WARNING, true);
  }
}

export async function transcribeFile(file, apiKey, speakers, onStatus = () => {}, { manualVAD = false, enhancement = false, signal } = {}) {
  onStatus('Preparing audio…');
  let prepared = manualVAD ? await prepareManualAudio(file, onStatus) :
    await prepareAudio(file, value => onStatus(`Preparing audio… ${Math.round(value * 100)}%`));
  if (prepared.empty) throw new Error(manualVAD ? 'No speech detected.' : 'This recording contains no retained speech.');
  if (enhancement) prepared = {...prepared,file:await enhanceAudioFile(prepared.file, onStatus, {signal})};
  if (!prepared.secondary) {
    return transcribeAudio(prepared.file, apiKey, speakers, (status, error) => onStatus(status, undefined, error), result => {
      const text = renderTranscript(result, speakers, prepared.timing);
      onStatus('Cleaning up…', text, false, null);
      return text;
    }, signal);
  }

  const clips = await secondaryClips(prepared.file, prepared.secondary), texts = [];
  let cleanupFailed = false;
  try {
    for (const [index, clip] of clips.entries()) {
      if (!clip.file) continue;
      const prefix = `Secondary rec ${index + 1}/${clips.length} · ${clip.source.name}`;
      try {
        texts[index] = await transcribeAudio(clip.file, apiKey, true, (status, error) => {
          if (error) cleanupFailed = true;
          else onStatus(`${prefix} · ${status}`);
        }, result => renderTranscript(result, true, clip.timing) || '[No transcription returned.]', signal);
      } catch (error) {
        throw new Error(`${prefix} · ${error.message}`, {cause:error});
      }
    }
    const text = renderSecondary(prepared.secondary, texts);
    onStatus('Secondary recordings transcribed.', text, false, {filename:secondaryNames(prepared.secondary).transcript});
    return text;
  } finally {
    if (cleanupFailed) onStatus(CLEANUP_WARNING, undefined, true);
  }
}
