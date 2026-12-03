# Maqam: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- audio-period: scenario 6.1 (Possibly a block is skipped: the device does not wait / Late block): which message of AudioPeriod does WHEN "a block arrives late" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- audio-period: scenario 7.1 (Every block is on time / On time): which message of AudioPeriod does THEN "the block SHALL be played within one period P" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- audio-period: scenario 8.1 (No missed audio deadline / Full load): which message of AudioPeriod does WHEN "NAM, the sympathetic strings and the reverb all run" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 18.1 (Entry ids are stable / Edit): which message of MaqamLive does WHEN "an entry is edited" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 19.1 (Jump passes / Jump): which message of MaqamLive does WHEN "the performer jumps on the timeline" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 20.1 (Just intonation / Tuning): which message of MaqamLive does WHEN "a maqam is chosen" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 21.1 (Session round trip / Round trip): which message of MaqamLive does WHEN "a session is saved and loaded" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 22.1 (The LLM never saves, loads, records or plays / LLM answer): which message of MaqamLive does WHEN "the LLM returns commands" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 23.1 (A failed recording leaves no partial mp4 / Failed recording): which message of MaqamLive does WHEN "a recording fails" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 24.1 (Renders are deterministic / Render twice): which message of MaqamLive does WHEN "a session is rendered twice" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline
- maqam-live: scenario 25.1 (Cache writes stay in the cache / Download): which message of MaqamLive does WHEN "a NAM model is downloaded" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `Position`
- `ReadOrWrite`
- `Failed`
- `Render`
- `Encode`
- `Encoded`
- `WriteMp4`
- `Saved`
- `EncodeFailed`
- `RenderFailed`
- `Ask`
- `Answer`
- `LlmFailed`
- `Download`
- `Model`
- `CacheWrite`
- `DownloadFailed`
