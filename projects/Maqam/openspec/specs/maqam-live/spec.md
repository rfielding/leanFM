# maqam-live Specification

## Purpose

The live app: the performer's commands, the timeline, the audio, sessions on disk, recordings, LLM edits and NAM models. Restated from spec/Maqam.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Timeline first, audio second

The system SHALL NOT send the audio a phrase before the performer's command.

#### Scenario: Phrase after command
- **WHEN** the app sends a `Phrase`
- **THEN** the performer SHALL already have sent a `Command`

### Requirement: After a command is shown, the audio gets no phrase until the next command

The system SHALL NOT send the audio a phrase between showing a command and the next command.

#### Scenario: Shown command
- **WHEN** the app sends `Shown`
- **THEN** the app SHALL NOT send a `Phrase` until the performer's next `Command`

### Requirement: A rejected command changes nothing

The system SHALL NOT send the audio a phrase after rejecting a command, until the next command.

#### Scenario: Rejected command
- **WHEN** the app sends `Rejected`
- **THEN** the app SHALL NOT send a `Phrase` until the performer's next `Command`

### Requirement: Every command is answered

The system SHALL answer every command.

#### Scenario: Command answered
- **WHEN** the performer sends a `Command`
- **THEN** the app SHALL send `Shown` or `Rejected` before the conversation ends

### Requirement: Every save or load is answered

The system SHALL answer every save or load.

#### Scenario: Session answered
- **WHEN** the performer sends a `Session`
- **THEN** the app SHALL send `Loaded` or `LoadFailed` before the conversation ends

### Requirement: The audio resyncs only after the disk succeeds

The system SHALL NOT resync the audio before the disk has succeeded.

#### Scenario: Resync after disk
- **WHEN** the app sends `Resync`
- **THEN** the disk SHALL already have sent `Done`

### Requirement: A failed load leaves the audio alone

The system SHALL NOT resync the audio after a failed load, until the next save or load.

#### Scenario: Failed load
- **WHEN** the app sends `LoadFailed`
- **THEN** the app SHALL NOT send `Resync` until the performer's next `Session`

### Requirement: Every recording is answered

The system SHALL answer every recording.

#### Scenario: Recording answered
- **WHEN** the performer sends `Record`
- **THEN** the app SHALL send `RecordDone` or `RecordFailed` before the conversation ends

### Requirement: A recording is reported done only after its mp4 is written

The system SHALL NOT report a recording done before its mp4 is written.

#### Scenario: Done after written
- **WHEN** the app sends `RecordDone`
- **THEN** ffmpeg SHALL already have sent `Written`

### Requirement: Every prompt is answered

The system SHALL answer every prompt.

#### Scenario: Prompt answered
- **WHEN** the performer sends a `Prompt`
- **THEN** the app SHALL send `Applied`, `RolledBack`, `Explained` or `AskFailed` before the conversation ends

### Requirement: LLM commands are checked before any is applied

The system SHALL NOT apply an LLM's commands before they are returned and checked.

#### Scenario: Apply after commands
- **WHEN** the app sends `Apply`
- **THEN** the LLM SHALL already have sent `Commands`

### Requirement: Returned LLM commands are applied or rolled back

The system SHALL apply or roll back every set of LLM commands.

#### Scenario: Commands used
- **WHEN** the LLM sends `Commands`
- **THEN** the app SHALL send `Applied` or `RolledBack` before the conversation ends

### Requirement: A rolled-back LLM edit applies nothing

The system SHALL NOT apply anything after rolling back an LLM edit, until the next prompt.

#### Scenario: Rolled back
- **WHEN** the app sends `RolledBack`
- **THEN** the app SHALL NOT send `Apply` until the performer's next `Prompt`

### Requirement: Every NAM fetch is answered

The system SHALL answer every NAM fetch.

#### Scenario: Fetch answered
- **WHEN** the performer sends `Fetch`
- **THEN** the app SHALL send `NamLoaded` or `NamFailed` before the conversation ends

### Requirement: A download is cached before it is loaded

The system SHALL NOT load a NAM model before it is cached.

#### Scenario: Load after cache
- **WHEN** the app sends `NamModel`
- **THEN** the disk SHALL already have sent `Cached`

### Requirement: Quit stops the audio

The system SHALL stop the audio when the performer quits.

#### Scenario: Quit
- **WHEN** the performer sends `Quit`
- **THEN** the app SHALL send `Stop`

### Requirement: The app stops only after Quit

The system SHALL NOT stop before the performer quits.

#### Scenario: Stop
- **WHEN** the conversation ends
- **THEN** the performer SHALL already have sent `Quit`

### Requirement: Entry ids are stable

The system SHALL keep each timeline entry's id across edits.

#### Scenario: Edit
- **WHEN** an entry is edited
- **THEN** its id SHALL stay the same

### Requirement: Jump passes

The system SHALL pass the jump tests of the timeline.

#### Scenario: Jump
- **WHEN** the performer jumps on the timeline
- **THEN** the playhead SHALL land where the jump says

### Requirement: Just intonation

The system SHALL tune the maqam's intervals in just intonation.

#### Scenario: Tuning
- **WHEN** a maqam is chosen
- **THEN** its intervals SHALL be just ratios

### Requirement: Session round trip

The system SHALL load back exactly the session it saved.

#### Scenario: Round trip
- **WHEN** a session is saved and loaded
- **THEN** the loaded session SHALL equal the saved one

### Requirement: The LLM never saves, loads, records or plays

The system SHALL NOT let an LLM answer save, load, record or play.

#### Scenario: LLM answer
- **WHEN** the LLM returns commands
- **THEN** none of them SHALL save, load, record or play

### Requirement: A failed recording leaves no partial mp4

The system SHALL NOT leave a partial mp4 behind a failed recording.

#### Scenario: Failed recording
- **WHEN** a recording fails
- **THEN** no partial mp4 SHALL remain

### Requirement: Renders are deterministic

The system SHALL render the same audio from the same session.

#### Scenario: Render twice
- **WHEN** a session is rendered twice
- **THEN** both renders SHALL be identical

### Requirement: Cache writes stay in the cache

The system SHALL write downloads only inside its cache.

#### Scenario: Download
- **WHEN** a NAM model is downloaded
- **THEN** it SHALL be written inside the cache
