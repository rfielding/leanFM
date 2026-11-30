## ADDED Requirements

### Requirement: Draw the decided scenarios
The server SHALL draw every decided scenario on the protocol it was decided over.

#### Scenario: A drawing is answered
- **WHEN** a client sends a `Call` for openspec_diagram
- **THEN** the server sends an `Answer` with the drawing
