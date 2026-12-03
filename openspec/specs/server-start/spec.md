# server-start Specification

## Purpose

A LeanFM server starting, as it tells whoever launched it. Restated from
LeanFM/LLMGenerated/LeanFM.leanfm's requirements over ServerStart.

## Requirements

### Requirement: A server listens only after reaching main

The server SHALL NOT listen before it has reached main.

#### Scenario: Listening after main
- **WHEN** the server reports `Listening`
- **THEN** it SHALL already have reported `MainEntered`

### Requirement: A launched server comes to listen

The server SHALL come to listen once launched.

#### Scenario: Launch
- **WHEN** the shell sends `Launch`
- **THEN** the server SHALL report `Listening`
