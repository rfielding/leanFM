<!-- Written by make ears from openspec/specs/maqam-live/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

maqam-live: the requirements of OpenSpec area maqam-live restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Timeline first, audio second

#### Acceptance Criteria

1. IF `Phrase` is sent THEN THE SYSTEM SHALL have already sent `Command`

### Requirement 2: After a command is shown, the audio gets no phrase until the next command

#### Acceptance Criteria

1. WHEN `Shown` is sent THE SYSTEM SHALL NOT send `Phrase` until `Command`

### Requirement 3: A rejected command changes nothing

#### Acceptance Criteria

1. WHEN `Rejected` is sent THE SYSTEM SHALL NOT send `Phrase` until `Command`

### Requirement 4: Every command is answered

#### Acceptance Criteria

1. WHEN `Command` is sent THE SYSTEM SHALL send `Shown` or `Rejected` before the conversation ends

### Requirement 5: Every save or load is answered

#### Acceptance Criteria

1. WHEN `Session` is sent THE SYSTEM SHALL send `Loaded` or `LoadFailed` before the conversation ends

### Requirement 6: The audio resyncs only after the disk succeeds

#### Acceptance Criteria

1. IF `Resync` is sent THEN THE SYSTEM SHALL have already sent `Done`

### Requirement 7: A failed load leaves the audio alone

#### Acceptance Criteria

1. WHEN `LoadFailed` is sent THE SYSTEM SHALL NOT send `Resync` until `Session`

### Requirement 8: Every recording is answered

#### Acceptance Criteria

1. WHEN `Record` is sent THE SYSTEM SHALL send `RecordDone` or `RecordFailed` before the conversation ends

### Requirement 9: A recording is reported done only after its mp4 is written

#### Acceptance Criteria

1. IF `RecordDone` is sent THEN THE SYSTEM SHALL have already sent `Written`

### Requirement 10: Every prompt is answered

#### Acceptance Criteria

1. WHEN `Prompt` is sent THE SYSTEM SHALL send `Applied` or `RolledBack` or `Explained` or `AskFailed` before the conversation ends

### Requirement 11: LLM commands are checked before any is applied

#### Acceptance Criteria

1. IF `Apply` is sent THEN THE SYSTEM SHALL have already sent `Commands`

### Requirement 12: Returned LLM commands are applied or rolled back

#### Acceptance Criteria

1. WHEN `Commands` is sent THE SYSTEM SHALL send `Applied` or `RolledBack` before the conversation ends

### Requirement 13: A rolled-back LLM edit applies nothing

#### Acceptance Criteria

1. WHEN `RolledBack` is sent THE SYSTEM SHALL NOT send `Apply` until `Prompt`

### Requirement 14: Every NAM fetch is answered

#### Acceptance Criteria

1. WHEN `Fetch` is sent THE SYSTEM SHALL send `NamLoaded` or `NamFailed` before the conversation ends

### Requirement 15: A download is cached before it is loaded

#### Acceptance Criteria

1. IF `NamModel` is sent THEN THE SYSTEM SHALL have already sent `Cached`

### Requirement 16: Quit stops the audio

#### Acceptance Criteria

1. WHEN `Quit` is sent THE SYSTEM SHALL send `Stop`

### Requirement 17: The app stops only after Quit

#### Acceptance Criteria

1. The scenario "Stop" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 18: Entry ids are stable

#### Acceptance Criteria

1. The scenario "Edit" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 19: Jump passes

#### Acceptance Criteria

1. The scenario "Jump" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 20: Just intonation

#### Acceptance Criteria

1. The scenario "Tuning" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 21: Session round trip

#### Acceptance Criteria

1. The scenario "Round trip" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 22: The LLM never saves, loads, records or plays

#### Acceptance Criteria

1. The scenario "LLM answer" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 23: A failed recording leaves no partial mp4

#### Acceptance Criteria

1. The scenario "Failed recording" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 24: Renders are deterministic

#### Acceptance Criteria

1. The scenario "Render twice" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 25: Cache writes stay in the cache

#### Acceptance Criteria

1. The scenario "Download" does not go into EARS yet: its WHEN names no message of the protocol
