<!-- Written by make ears from openspec/specs/game-p/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

game-p: the requirements of OpenSpec area game-p restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A game starts only after it is created

#### Acceptance Criteria

1. IF `GameStarted` is sent THEN THE SYSTEM SHALL have already sent `GameCreated`

### Requirement 2: A created game starts before its session can end

#### Acceptance Criteria

1. WHEN `GameCreated` is sent THE SYSTEM SHALL send `GameStarted` before the conversation ends

### Requirement 3: No turn is played before the start

#### Acceptance Criteria

1. IF `BotTurn` is sent THEN THE SYSTEM SHALL have already sent `GameStarted`
2. IF `ClockRanOut` is sent THEN THE SYSTEM SHALL have already sent `GameStarted`
3. IF `Passed` is sent THEN THE SYSTEM SHALL have already sent `GameStarted`

### Requirement 4: Seats and the seat plan change only before the start

#### Acceptance Criteria

1. IF `GameStarted` is sent THEN THE SYSTEM SHALL NOT send `TakeSeat` or `LeaveSeat` or `SetSeatPlan`

### Requirement 5: Games always finish

#### Acceptance Criteria

1. WHEN `GameStarted` is sent THE SYSTEM SHALL send `Finished` before the conversation ends

### Requirement 6: A finished game has no more turns

#### Acceptance Criteria

1. IF `Finished` is sent THEN THE SYSTEM SHALL NOT send `BotTurn` or `ClockRanOut` or `Passed`
