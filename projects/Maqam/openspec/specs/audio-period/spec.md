# audio-period Specification

## Purpose

One audio period: the device pulls a block, the audio renders it, and the device plays or skips it. Restated from spec/AudioPeriod.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A block is rendered only after its release

The system SHALL NOT hand over a block before the device pulls it.

#### Scenario: Block after pull
- **WHEN** the audio sends a `Block`
- **THEN** the device SHALL already have sent `Pull`

### Requirement: Every released block is handed over

The system SHALL hand over every block the device pulls.

#### Scenario: Pull answered
- **WHEN** the device sends `Pull`
- **THEN** the audio SHALL send a `Block`

### Requirement: The device judges a block only after it is handed over

The system SHALL NOT play or skip a block before it is handed over.

#### Scenario: Played after block
- **WHEN** the device sends `Played`
- **THEN** the audio SHALL already have sent a `Block`

#### Scenario: Skipped after block
- **WHEN** the device sends `Skipped`
- **THEN** the audio SHALL already have sent a `Block`

### Requirement: Every handed-over block is played or skipped

The system SHALL play or skip every block handed over.

#### Scenario: Block judged
- **WHEN** the audio sends a `Block`
- **THEN** the device SHALL send `Played` or `Skipped`

### Requirement: A played block is never also skipped

The system SHALL NOT skip a block it played.

#### Scenario: Played
- **WHEN** the device sends `Played`
- **THEN** the device SHALL NOT send `Skipped`

### Requirement: Possibly a block is skipped: the device does not wait

The system MAY skip a block: the device does not wait.

#### Scenario: Late block
- **WHEN** a block arrives late
- **THEN** the device MAY send `Skipped`

### Requirement: Every block is on time

The system SHALL hand over and play every block within one period of its pull.

#### Scenario: On time
- **WHEN** the device sends `Pull`
- **THEN** the block SHALL be played within one period P

### Requirement: No missed audio deadline

The system SHALL NOT skip a block while NAM, the sympathetic strings and the reverb all run.

#### Scenario: Full load
- **WHEN** NAM, the sympathetic strings and the reverb all run
- **THEN** the device SHALL NOT skip a block
