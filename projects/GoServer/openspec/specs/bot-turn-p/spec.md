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
