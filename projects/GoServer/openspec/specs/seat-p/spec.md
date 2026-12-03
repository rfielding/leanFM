# seat-p Specification

## Purpose

A person's seat in a game, and their requests about it. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A seat is asked for before any play

The system SHALL NOT take play from a person before they asked for a seat.

#### Scenario: PlayMove after a seat
- **WHEN** the person sends `PlayMove`
- **THEN** the person SHALL already have sent `TakeSeat`

#### Scenario: SetAutopilot after a seat
- **WHEN** the person sends `SetAutopilot`
- **THEN** the person SHALL already have sent `TakeSeat`

#### Scenario: ProposeMerge after a seat
- **WHEN** the person sends `ProposeMerge`
- **THEN** the person SHALL already have sent `TakeSeat`

#### Scenario: RespondMerge after a seat
- **WHEN** the person sends `RespondMerge`
- **THEN** the person SHALL already have sent `TakeSeat`

### Requirement: Every request about a game is answered or refused

The system SHALL answer or refuse every request about a game.

#### Scenario: PlayMove answered
- **WHEN** the person sends `PlayMove`
- **THEN** the server SHALL send `MovePlayed` or `RequestRejected` before the conversation ends

#### Scenario: SetAutopilot answered
- **WHEN** the person sends `SetAutopilot`
- **THEN** the server SHALL send `AutopilotSet` or `RequestRejected` before the conversation ends

#### Scenario: ProposeMerge answered
- **WHEN** the person sends `ProposeMerge`
- **THEN** the server SHALL send `MergeProposed` or `RequestRejected` before the conversation ends

#### Scenario: RespondMerge answered
- **WHEN** the person sends `RespondMerge`
- **THEN** the server SHALL send `MergeResponded` or `RequestRejected` before the conversation ends

#### Scenario: GetGameState answered
- **WHEN** the person sends `GetGameState`
- **THEN** the server SHALL send `GameState` or `RequestRejected` before the conversation ends
