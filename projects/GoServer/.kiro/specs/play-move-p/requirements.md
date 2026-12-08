<!-- Written by make ears from openspec/specs/play-move-p/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

play-move-p: the requirements of OpenSpec area play-move-p restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A move is played or refused

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL send `MovePlayed` or `RequestRejected`

### Requirement 2: Watchers are told of every played move

#### Acceptance Criteria

1. WHEN `MovePlayed` is sent THE SYSTEM SHALL send `MoveNotice`

### Requirement 3: A refused move is told to no one

#### Acceptance Criteria

1. IF `RequestRejected` is sent THEN THE SYSTEM SHALL NOT send `MoveNotice`

### Requirement 4: A group with no liberty is captured

#### Acceptance Criteria

1. The scenario "The stone in the corner is captured" does not go into EARS yet: its THEN names two messages
2. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`
3. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 5: Suicide is legal and costs the mover

#### Acceptance Criteria

1. The scenario "A stone played into a held corner is removed" does not go into EARS yet: its THEN names two messages
2. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`
3. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`
4. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 6: A capture comes first

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 7: One move can capture two players

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`
2. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 8: Every dead group is marked first

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`
2. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 9: A group is captured once

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL be able to send `MovePlayed`

### Requirement 10: A move on an occupied point is refused

#### Acceptance Criteria

1. The scenario "The occupied centre is refused" does not go into EARS yet: its THEN names two messages

### Requirement 11: The turn goes round

#### Acceptance Criteria

1. The scenario "A pass by player 2 gives the turn to player 0" does not go into EARS yet: its THEN names two messages
