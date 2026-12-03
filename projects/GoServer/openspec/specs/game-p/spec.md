# game-p Specification

## Purpose

One game: created, seated, started, played turn by turn, and finished. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A game starts only after it is created

The system SHALL NOT start a game before creating it.

#### Scenario: Start after creation
- **WHEN** the server sends `GameStarted`
- **THEN** the server SHALL already have sent `GameCreated`

### Requirement: A created game starts before its session can end

The system SHALL start every game it created.

#### Scenario: Created game starts
- **WHEN** the server sends `GameCreated`
- **THEN** the server SHALL send `GameStarted` before the conversation ends

### Requirement: No turn is played before the start

The system SHALL NOT play a turn before the game starts.

#### Scenario: BotTurn after the start
- **WHEN** the server sends `BotTurn`
- **THEN** the server SHALL already have sent `GameStarted`

#### Scenario: ClockRanOut after the start
- **WHEN** the server sends `ClockRanOut`
- **THEN** the server SHALL already have sent `GameStarted`

#### Scenario: Passed after the start
- **WHEN** the server sends `Passed`
- **THEN** the server SHALL already have sent `GameStarted`

### Requirement: Seats and the seat plan change only before the start

The system SHALL NOT change seats or the seat plan once the game has started.

#### Scenario: Seats fixed
- **WHEN** the server sends `GameStarted`
- **THEN** the person SHALL NOT send `TakeSeat`, `LeaveSeat` or `SetSeatPlan`

### Requirement: Games always finish

The system SHALL finish every game it started.

#### Scenario: Started game finishes
- **WHEN** the server sends `GameStarted`
- **THEN** the server SHALL send `Finished` before the conversation ends

### Requirement: A finished game has no more turns

The system SHALL NOT play a turn after the game finished.

#### Scenario: No turn after the end
- **WHEN** the server sends `Finished`
- **THEN** the server SHALL NOT send `BotTurn`, `ClockRanOut` or `Passed`
