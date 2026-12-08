# bot-turn-p Specification

## Purpose

A bot's search for a move. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every bot search is answered

The system SHALL answer every bot search with a chosen move.

#### Scenario: Search answered
- **WHEN** the server sends `BotTurn`
- **THEN** the bot SHALL send `BotMoveChosen`

### Requirement: A bot result is applied or dropped as stale

The system SHALL apply a bot's result or drop it as stale.

#### Scenario: Result used
- **WHEN** the bot sends `BotMoveChosen`
- **THEN** the server SHALL send `Applied` or `Stale`

### Requirement: A late bot result may be dropped

The system MAY drop a bot result that arrives too late.

#### Scenario: Late result
- **WHEN** the bot sends `BotMoveChosen` late
- **THEN** the server MAY send `Stale`

### Requirement: Watchers are told of every applied bot move

When a bot's or an autopilot's move is applied, the system SHALL tell the game's watchers, as it does for a person's move. The notice is only a hint to fetch the game's state.

#### Scenario: Applied move told
- **WHEN** the server records `Applied`
- **THEN** the server SHALL send `BotMoveNotice` to the watchers

### Requirement: A stale bot result is told to no one

A bot result dropped as stale SHALL NOT be told to the watchers: nothing was played.

#### Scenario: Stale result untold
- **WHEN** the server records `Stale`
- **THEN** the server SHALL NOT send `BotMoveNotice` to the watchers
