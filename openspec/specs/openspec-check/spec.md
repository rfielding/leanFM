# openspec_check Specification

## Purpose
LeanFM checks a project's OpenSpec files deterministically. These scenarios speak of LeanFM's own MCP
protocol, McpCall: a `Call` from a client and an `Answer` from the server. openspec_check decides them
over it.

## Requirements

### Requirement: Answer every check
The server SHALL answer every openspec_check call.

#### Scenario: A call is answered
- **WHEN** a client sends a `Call`
- **THEN** the server sends an `Answer`

#### Scenario: A project without OpenSpec is refused, not ignored
- **GIVEN** a project with no openspec directory
- **WHEN** a client sends a `Call` naming it
- **THEN** the server sends an `Answer` that refuses it

### Requirement: Translate scenarios by their words
The server SHALL translate a scenario by its step words and its backquoted message names, and nothing else.

#### Scenario: A scenario naming no message
- **WHEN** a scenario names no message and speaks of no start or end of the conversation
- **THEN** it stays sorry, saying why, and asks which message its step means
