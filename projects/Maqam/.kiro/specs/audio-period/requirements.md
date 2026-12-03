<!-- Written by make ears from openspec/specs/audio-period/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

audio-period: the requirements of OpenSpec area audio-period restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A block is rendered only after its release

#### Acceptance Criteria

1. IF `Block` is sent THEN THE SYSTEM SHALL have already sent `Pull`

### Requirement 2: Every released block is handed over

#### Acceptance Criteria

1. WHEN `Pull` is sent THE SYSTEM SHALL send `Block`

### Requirement 3: The device judges a block only after it is handed over

#### Acceptance Criteria

1. IF `Played` is sent THEN THE SYSTEM SHALL have already sent `Block`
2. IF `Skipped` is sent THEN THE SYSTEM SHALL have already sent `Block`

### Requirement 4: Every handed-over block is played or skipped

#### Acceptance Criteria

1. WHEN `Block` is sent THE SYSTEM SHALL send `Played` or `Skipped`

### Requirement 5: A played block is never also skipped

#### Acceptance Criteria

1. IF `Played` is sent THEN THE SYSTEM SHALL NOT send `Skipped`

### Requirement 6: Possibly a block is skipped: the device does not wait

#### Acceptance Criteria

1. The scenario "Late block" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 7: Every block is on time

#### Acceptance Criteria

1. The scenario "On time" does not go into EARS yet: its THEN names no message of the protocol

### Requirement 8: No missed audio deadline

#### Acceptance Criteria

1. The scenario "Full load" does not go into EARS yet: its WHEN names no message of the protocol
