# takeover Specification

## Purpose

A new leader taking over from two old replicas with a prepare and promise round before it accepts.
Restated from spec/PaxosKV.leanfm's requirements over Takeover.

## Requirements

### Requirement: A takeover accepts only after a promise

The system SHALL NOT accept during a takeover before an old replica has promised.

#### Scenario: Accept after promise
- **WHEN** the new leader sends an `Accept`
- **THEN** an old replica SHALL already have sent a `Promise`

### Requirement: A takeover always finishes

The system SHALL finish every takeover with a durable acceptance.

#### Scenario: Takeover finishes
- **WHEN** a new leader starts a takeover
- **THEN** a replica SHALL eventually send a `DurableAccepted`
