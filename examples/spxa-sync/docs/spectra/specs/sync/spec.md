# sync Specification

## Purpose

Keep a shared document's editors connected.

## Requirements

### Requirement: Reconnection

The system SHALL reconnect an editor whose connection drops.

#### Scenario: Dropped connection
- **WHEN** the connection drops unexpectedly
- **THEN** the system SHALL attempt to reconnect with exponential backoff
- **AND** the system SHALL merge any offline changes

### Requirement: Presence

The system SHALL show who is editing.

#### Scenario: Editor leaves
- **WHEN** the connection drops unexpectedly
- **THEN** the system SHALL NOT show the editor as present
