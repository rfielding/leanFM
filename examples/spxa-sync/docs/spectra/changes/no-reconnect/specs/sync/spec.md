## ADDED Requirements

### Requirement: No Reconnection

The system SHALL NOT reconnect after the connection drops; the editor must reload the document.

#### Scenario: Dropped connection
- **WHEN** the connection drops unexpectedly
- **THEN** the system SHALL NOT attempt to reconnect
