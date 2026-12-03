# turn-order Specification

## Purpose

Values of the game: seat, turn and move number. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A turn never ends twice

The system SHALL NOT end one turn twice.

#### Scenario: One end per turn
- **WHEN** a turn ends
- **THEN** the same turn SHALL NOT end again
