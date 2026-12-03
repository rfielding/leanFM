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

- `Position` The protocol lets Shown follow it. Offered, proved over MaqamLive: WHEN `Position` is sent THE SYSTEM SHALL send `Shown` next (stronglyImplies (on Position) (allNext (on Shown)))
- `ReadOrWrite` The protocol lets Done or Failed follow it. Offered, proved over MaqamLive: WHEN `ReadOrWrite` is sent THE SYSTEM SHALL send `Done` or `Failed` next (stronglyImplies (on ReadOrWrite) (allNext (or (on Done) (on Failed))))
- `Failed` The protocol lets LoadFailed follow it. Offered, proved over MaqamLive: WHEN `Failed` is sent THE SYSTEM SHALL send `LoadFailed` next (stronglyImplies (on Failed) (allNext (on LoadFailed)))
- `Render` The protocol lets Encode follow it. Offered, proved over MaqamLive: WHEN `Render` is sent THE SYSTEM SHALL send `Encode` next (stronglyImplies (on Render) (allNext (on Encode)))
- `Encode` The protocol lets Encoded or EncodeFailed follow it. Offered, proved over MaqamLive: WHEN `Encode` is sent THE SYSTEM SHALL send `Encoded` or `EncodeFailed` next (stronglyImplies (on Encode) (allNext (or (on Encoded) (on EncodeFailed))))
- `Encoded` The protocol lets WriteMp4 follow it. Offered, proved over MaqamLive: WHEN `Encoded` is sent THE SYSTEM SHALL send `WriteMp4` next (stronglyImplies (on Encoded) (allNext (on WriteMp4)))
- `WriteMp4` The protocol lets Written follow it. Offered, proved over MaqamLive: WHEN `WriteMp4` is sent THE SYSTEM SHALL send `Written` next (stronglyImplies (on WriteMp4) (allNext (on Written)))
- `Saved` The protocol lets RecordDone follow it. Offered, proved over MaqamLive: WHEN `Saved` is sent THE SYSTEM SHALL send `RecordDone` next (stronglyImplies (on Saved) (allNext (on RecordDone)))
- `EncodeFailed` The protocol lets RenderFailed follow it. Offered, proved over MaqamLive: WHEN `EncodeFailed` is sent THE SYSTEM SHALL send `RenderFailed` next (stronglyImplies (on EncodeFailed) (allNext (on RenderFailed)))
- `RenderFailed` The protocol lets RecordFailed follow it. Offered, proved over MaqamLive: WHEN `RenderFailed` is sent THE SYSTEM SHALL send `RecordFailed` next (stronglyImplies (on RenderFailed) (allNext (on RecordFailed)))
- `Ask` The protocol lets Commands, Answer or LlmFailed follow it. Offered, proved over MaqamLive: WHEN `Ask` is sent THE SYSTEM SHALL send `Commands` or `Answer` or `LlmFailed` next (stronglyImplies (on Ask) (allNext (or (on Commands) (on Answer) (on LlmFailed))))
- `Answer` The protocol lets Explained follow it. Offered, proved over MaqamLive: WHEN `Answer` is sent THE SYSTEM SHALL send `Explained` next (stronglyImplies (on Answer) (allNext (on Explained)))
- `LlmFailed` The protocol lets AskFailed follow it. Offered, proved over MaqamLive: WHEN `LlmFailed` is sent THE SYSTEM SHALL send `AskFailed` next (stronglyImplies (on LlmFailed) (allNext (on AskFailed)))
- `Download` The protocol lets Model or DownloadFailed follow it. Offered, proved over MaqamLive: WHEN `Download` is sent THE SYSTEM SHALL send `Model` or `DownloadFailed` next (stronglyImplies (on Download) (allNext (or (on Model) (on DownloadFailed))))
- `Model` The protocol lets CacheWrite follow it. Offered, proved over MaqamLive: WHEN `Model` is sent THE SYSTEM SHALL send `CacheWrite` next (stronglyImplies (on Model) (allNext (on CacheWrite)))
- `CacheWrite` The protocol lets Cached follow it. Offered, proved over MaqamLive: WHEN `CacheWrite` is sent THE SYSTEM SHALL send `Cached` next (stronglyImplies (on CacheWrite) (allNext (on Cached)))
- `DownloadFailed` The protocol lets NamFailed follow it. Offered, proved over MaqamLive: WHEN `DownloadFailed` is sent THE SYSTEM SHALL send `NamFailed` next (stronglyImplies (on DownloadFailed) (allNext (on NamFailed)))
