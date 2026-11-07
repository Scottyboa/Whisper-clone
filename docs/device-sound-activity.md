# Last speech detected in Devices

Each updated recording tab listens for Silero VAD speech-start events and publishes
only its most recent speech-start timestamp in its existing Devices heartbeat. The heartbeat
still overwrites the same session file about every five seconds, subject to Drive
latency. After 30 seconds without an update, Devices marks the tab **Updates
delayed** and labels its status as last reported. It remains listed and selectable
for up to two minutes after its last heartbeat. Connected tabs delete session
files after five minutes without an update, rechecking metadata and using an
ETag condition so a renewed heartbeat survives cleanup. A transient missing
listing or failed read preserves the last-known row until its heartbeat expires;
cached observations never extend that time. Rows are updated in place to preserve
selection and clicks. Commands to delayed tabs still require acknowledgement and
expire after 60 seconds. This feature creates no additional Drive files and
stores no audio samples or activity history.

Devices shows the timestamp in the viewing computer's local time, with seconds
and elapsed age. **Speech detected within 30s** appears for 30 seconds after a
speech-start event, then changes to **No speech start in past 30s** while keeping
the last timestamp. The viewing tab updates the age every second while Devices
is open, even when the recording tab's heartbeat is delayed. A date is included
for a previous day. A new recording (including
the automatic restart after Stop and transcribe) resets the value to **No speech
detected yet**. Pause/resume preserves it. Finishing or aborting keeps the last
value until the next recording. Silence, input volume and ongoing speech frames
do not advance the timestamp. A continuous speech segment keeps its original
start time until Silero reports a new speech-start event.

The event uses the recording's existing Silero model and thresholds. Speech-start
timestamps use captured frame times so delayed inference cannot make old speech
appear recent. Paused, discarded and superseded captures cannot update the value.

An optional `inputActivityVersion: 2` and `lastSpeechAt` (Unix milliseconds or
`null`) extend the existing session schema. Version 1 raw-volume reports, older
tabs, unknown versions and invalid timestamps show **Speech activity unavailable**.
Devices commands continue to work across versions. Save any active recording
before refreshing that tab to load the update. Both recording and viewing tabs
need the update to use the feature. The main recording UI is unchanged.

