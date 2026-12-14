# Secondary recordings

Use **Secondary rec** to select up to 1,000 files. A selection can mix these
filename formats.

- Date and time, such as `2026-12-02 23-09-48.mp3`,
  `2026-12-02 23-09-48.wav`, or `2026-12-08 002200.mp3`. The time can also use
  colons, slashes, underscores, or dots. File decoding uses the existing audio support.
- Recording WAV with start, stop, and retained duration, such as
  `2026-12-10_09-48-20_to_14-09-12_(24m42s).wav`. The stop date may appear
  before the stop time in recordings that cross midnight. The first timestamp
  is used as the source's start label.
- A WAV exported by Secondary rec, such as
  `secondary rec - 2026-12-13_12-15-01_to_16-11-08_(2h38m46s).wav`. When the
  WAV still contains its source metadata, the original sections and timestamps
  carry over. Select **No VAD** to skip a second speech-detection pass.
- Unix timestamp in seconds, such as `1796280496.WAV`. The number is the recording start time.
- Recorder sequence and minute, such as `R-00058_2610251719_SVOS.WAV` or
  `R-00059_2610252019_REC.WAV`.

The app uses explicit date and time labels as written. Unix timestamps are
displayed in Europe/Oslo, with daylight saving applied at the time of the
recording. Unix-only selections sort by the timestamp itself. Mixed selections
sort by the displayed date and time, then by recorder sequence for tied legacy
clips. The app validates names and rejects duplicates. File modification times
are ignored. Explicit date and time labels use years 2000–2099.

Use **Keep time ranges → + Add range** to keep multiple sections before
processing. **Recording date and time** matches the recorder's clock, including
original clock metadata in supported WAVs. Both date fields start at your
device's current date. Clock ranges may cover several files and recorded gaps
contribute zero audio. **Time within selection** measures from the start of the
first file and joins selected files end to end in recording order. Use it when
an already trimmed file lacks a reliable clock. Overlapping ranges count once.
The preview lists the matching files and their selected durations before VAD.

With one PCM or IEEE float WAV selected, the same dialog also offers **Crop audio**.
Start and End are positions within the file, with the whole file selected by
default. Use MM:SS or HH:MM:SS, with optional fractional seconds. The decoder
reads only the selected sample range before hum removal or speech detection. For filenames with second-precision start times, the transcript and generated WAV metadata include the original
sample positions, including the crop offset.

Use **Capture hum** with a hum-only WAV of at least two seconds. The browser
measures the strongest narrow peak from up to the first eight seconds between
25 and 300 Hz and saves only its frequency locally. **Remove saved hum** is
off by default. When enabled, it applies a notch filter to each source after
cropping and before speech detection. The filtered samples go to the WAV
download and Soniox. The capture WAV is not uploaded.

Choose **Silero** (default), **FireRedVAD**, or **No VAD**. Enter a Silero
threshold greater than 0 and at most 1. The default for Secondary rec is
0.025. Lower thresholds make Silero more sensitive. FireRedVAD
uses a sensitivity dropdown. No VAD retains all audio in the selected range,
and works with or without hum removal.
FireRedVAD downloads the pinned [FireRedTeam streaming model](https://github.com/FireRedTeam/FireRedVAD)
and ONNX Runtime Web when selected. The detector runs locally in the browser.

The main **Audio enhancement** checkbox is off by default and applies after speech detection when enabled, or after the selected audio is prepared
without VAD. It filters low rumble at 70 Hz and adjusts levels with up to
about 6 dB boost. Downloads and transcription share the same completed processed
audio, with source metadata intact.
The setting is captured when confirming the Secondary rec options.

The options prompt offers four mutually exclusive output checkboxes:

- Transcribe only: merge and transcribe without a WAV download.
- WAV download + transcribe: the same processing plus a merged WAV
  download. This option is checked each time the prompt opens.
- WAV download only: merge the locally processed audio and
  download one WAV, without transcription or Drive export. No Soniox key is
  needed. Existing transcript text, its export name and speaker-label choice
  are preserved. The merged WAV stays selected for later manual processing,
  with its filename dates and source metadata intact. When using VAD, an entirely silent batch downloads nothing. Failures restore the controls without a partial download.
- Silero VAD duration only: run Silero with the chosen threshold and show the
  total retained time across the selection in the output box as HH:MM:SS.mmm.
  For multiple files, each filename and its retained time appear beneath the
  total in recording order, including files with zero retained audio.
  Cropping and optional hum removal still apply. This mode runs locally and keeps
  the retained audio in the open tab. When audio was kept, **Transcribe!** opens
  transcription options with optional merged WAV download and automatic OneDrive
  export. Confirming uses the retained audio from the duration check without
  running the detector again.

Selecting one clears the other choices. Transcription modes require a Soniox key;
the download-only action is **Merge and download**. With no mode selected, the
action button becomes Exit. Cancel, the red close button and Escape also dismiss
the prompt without processing. The two transcription modes keep
speaker labels, filename-based dates, original-file sections, metadata and the
same transcript title/export name. The merged audio stays selected in memory
for a manual retry in either mode.

The separate checkbox, **Automatically export after transcription**, is off each
time the prompt opens. It is available with either transcription mode and is
cleared/disabled in WAV-download-only mode. When enabled,
choose one or more OneDrive destinations: **Original (Transcripts)**,
**translations** and **temp**. Original and temp start checked; these choices
are independent of EX.Drive. At least one destination is required to continue.
With no transcription mode selected, export is disabled and Exit still does no work.
Microsoft sign-in/consent is obtained before processing, and the selected account
and destinations are held for that batch. Failed sign-in stops before VAD/STT;
reconnect Microsoft or turn off automatic export and retry. The completed upload
uses silent authentication and cannot switch accounts mid-job.

Silero uses the same default model as manual transcription. Each detector runs
in the browser, with one worker/model reused for the batch and state reset
between files. No VAD does not load a detector. Standard WAV formats are decoded in bounded chunks and converted
to retained PCM16 at the source sample rate and channel count. MP3 uses the browser audio decoder at the rate indicated by the MP3 header when available. A batch containing different sample rates or channel counts merges into one 16 kHz mono WAV. Processing is sequential, and Blob slices
are combined without copying all retained PCM into another full-length array.
A decoding or VAD failure stops the batch before any Soniox request.
The worker is released on success, error or page close.

The downloaded WAV starts with `secondary rec - ` and uses the usual recording
filename format. The interval uses the filename dates and times of the first and last selected files;
the last filename time is the last clip's start label, not a measured stop time.
Unix and date-and-time filenames keep their exact seconds. Older names use 00 in output filenames.
The parenthesized duration is the merged retained audio duration, rounded with
the app's existing duration formatter. Both dates appear when crossing midnight.
Silence between clips is not reinserted. Original files are not modified.

In either transcription mode, the app prepares all selected files, then submits the processed audio for each source to Soniox in order, with speaker
diarization on. Each request uses that source's portion of the combined WAV.
The app appends the returned text into one transcript after all requests
succeed. Each section shows the date, time and original filename. Speaker
numbers are assigned independently per file and can refer to different
speakers in different sections. For Unix and date-and-time filenames, speaker
timestamps add back the audio positions removed by cropping or VAD. Silence already
removed by the recorder is unavailable. A source without detected speech gets
a section marker and needs no Soniox request. If a Soniox request fails, the
app reports the source filename and keeps the combined WAV selected for retry.
With VAD on, an entirely silent batch produces no WAV or provider job.

The transcript's first line is its title in the full-interval TXT format, with
a VAD or No-VAD duration, prefixed `secondary rec - `. EX.Drive keeps that filename when saving to
the chosen folders. With automatic export enabled, the finished transcript is
saved to the selected folders with the same secondary filename, after successful
transcription. The queued upload uses that job's text, not later output-field edits.
Audio is never exported to OneDrive. Silent batches and failed transcription do
not upload a transcript. Upload failures, including partial saves, are reported;
the completed text remains in the output field for EX.Drive retry. Existing files
are not overwritten, and the app does not automatically retry failed exports.
Normal transcription and Drive import reset the special export filename.
Audio download failures are reported independently and do not prevent Soniox
processing. The merged file remains selected for retry if the provider fails.
Recording and its existing email/Devices commands continue independently.

## Source metadata and reimport

A private `wcsr` RIFF chunk stores source names, times and retained sample
ranges. Version 4 also stores the original sample positions for recordings
with second-precision filenames. Version 3 stores the legacy filename labels. Version 1 WAVs already used
raw labels and remain supported. Version 2 WAVs from the temporary clock patch
are validated using their old metadata rules, then restored to the original
filename labels on import. Reimport and additional VAD passes preserve the labels and any source offsets.
Imported secondary audio receives its generated filename based on those labels
for further processing/downloads. Players can ignore the private chunk.
Reimport validates the metadata and strips it before provider upload. A later
manual VAD pass composes new cuts through the source sample ranges.

Legacy voice-activated clips keep their minute-precision headings. Legacy app WAV/FLAC clock maps continue
to use their existing separate metadata support. Re-encoding with another tool
may remove private metadata.

Metadata is bounded to 2 MiB and 50,000 ranges; merged audio must fit the normal
RIFF/WAV 32-bit size limit. Large batches still need memory for retained audio
and temporary Blobs. Closing/reloading interrupts unfinished work and uses the
existing unfinished-work prompt. No source files or audio archives are stored
in localStorage, sessionStorage or IndexedDB. Only the completed TXT is uploaded
to OneDrive when automatic export is explicitly selected (or via EX.Drive).

## Validation

Run `node --test tests/*.test.mjs`. Set WHISPER_TEST_CHROME to Chromium to include
the real worker/model browser checks. They use synthetic speech and a mocked
Soniox service, validating per-source uploads, real WAV playback, the silent source
section, the filename interval, model reuse and metadata after a fresh VAD pass.

