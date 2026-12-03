# turn Specification

## Purpose

One turn of a game. Restated from spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Turns always end

The system SHALL end every turn, by a move applied, a stale result, a clock running out or a pass.

#### Scenario: Turn ends
- **WHEN** a turn begins
- **THEN** it SHALL end with `Applied`, `Stale`, `ClockRanOut` or `Passed`

### Requirement: A turn never ends twice

The system SHALL NOT end one turn twice.

#### Scenario: One end per turn
- **WHEN** a turn ends
- **THEN** the same turn SHALL NOT end again
