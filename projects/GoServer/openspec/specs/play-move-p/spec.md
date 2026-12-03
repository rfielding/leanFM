# play-move-p Specification

## Purpose

A person's move. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A move is played or refused

The system SHALL play or refuse every move.

#### Scenario: Move answered
- **WHEN** the person sends `PlayMove`
- **THEN** the server SHALL send `MovePlayed` or `RequestRejected`
