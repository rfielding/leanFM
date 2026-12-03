# recovery Specification

## Purpose

A replica that became unavailable restarting, recovering its accepted log from a peer, and becoming
available again. Restated from spec/PaxosKV.leanfm's requirements over Recovery.

## Requirements

### Requirement: Recovery precedes availability

The system SHALL NOT report a replica available before it has recovered its accepted log.

#### Scenario: Available after recovery
- **WHEN** the replica reports `Available`
- **THEN** it SHALL already have sent a `RecoverAcceptedLog`

### Requirement: A restarted replica becomes available

The system SHALL bring a restarted replica back to availability.

#### Scenario: Restart
- **WHEN** the replica sends `Restarted`
- **THEN** it SHALL report `Available`

### Requirement: Possibly one replica unavailable

The system MAY have one replica unavailable at a time.

#### Scenario: Replica down
- **WHEN** a replica stops answering
- **THEN** the web tier MAY see it as `Unavailable`
