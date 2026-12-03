# challenge Specification

## Purpose

A challenge: the seats being arranged before a game starts. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: The challenge can end only with the game started

The system SHALL end a challenge only once its game has started.

#### Scenario: Challenge ends
- **WHEN** the challenge ends
- **THEN** its last message SHALL be `GameStarted`

### Requirement: A refused request leaves the challenge open

The system MAY still start the game after refusing a request.

#### Scenario: Refused request
- **WHEN** the server sends `RequestRejected`
- **THEN** the game MAY still start with `GameStarted`
