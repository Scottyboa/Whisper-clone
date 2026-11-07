// Devices shares only the most recent Silero speech-start timestamp.
export const INPUT_ACTIVITY_VERSION = 2;
const SPEECH_RECENT_MS = 30000;

export function inputActivityInfo(value, latestAt) {
  if (value?.inputActivityVersion !== INPUT_ACTIVITY_VERSION) return {};
  const at = value.lastSpeechAt;
  if (at !== null && (!Number.isFinite(at) || at <= 0 || at > latestAt)) return {};
  return { inputActivityVersion: INPUT_ACTIVITY_VERSION, lastSpeechAt: at };
}

export function inputActivityLabel(value, now = Date.now()) {
  const activity = inputActivityInfo(value, now + 5000);
  if (!activity.inputActivityVersion) return 'Speech activity unavailable';
  if (activity.lastSpeechAt === null) return 'No speech detected yet';
  const date = new Date(activity.lastSpeechAt), today = new Date(now);
  const pad = n => String(n).padStart(2, '0');
  const time = `${pad(date.getHours())}:${pad(date.getMinutes())}:${pad(date.getSeconds())}`;
  const day = `${date.getFullYear()}-${pad(date.getMonth() + 1)}-${pad(date.getDate())}`;
  const sameDay = date.getFullYear() === today.getFullYear() && date.getMonth() === today.getMonth() && date.getDate() === today.getDate();
  const seconds = Math.max(0, Math.floor((now - activity.lastSpeechAt) / 1000));
  const age = seconds < 60 ? `${seconds}s` : seconds < 3600 ? `${Math.floor(seconds / 60)}m` :
    `${Math.floor(seconds / 3600)}h ${Math.floor(seconds / 60) % 60}m`;
  const recent = now - activity.lastSpeechAt <= SPEECH_RECENT_MS;
  return `${recent ? 'Speech detected within 30s' : 'No speech start in past 30s'} · ${sameDay ? '' : day + ' '}${time} · ${age} ago`;
}
