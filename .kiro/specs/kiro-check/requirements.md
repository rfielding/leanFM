# Requirements Document

## Introduction

kiro_check reads a project's Kiro specs and checks them with LeanFM: each acceptance criterion that
names a protocol's messages becomes CTL by its EARS pattern alone, and is decided over the protocol.
These criteria speak of LeanFM's own MCP protocol, McpCall (a `Call` from a client, an `Answer`
from the server), and kiro_check checks them.

## Requirements

### Requirement 1

**User Story:** As an agent, I want every kiro_check request answered, so that a check never hangs.

#### Acceptance Criteria

1. WHEN a client sends a `Call` THE SYSTEM SHALL send an `Answer`

### Requirement 2

**User Story:** As an operator, I want a request that names a file outside the project refused, so
that no path escapes the project root.

#### Acceptance Criteria

1. IF a client sends a `Call` naming a file outside the project THEN THE SYSTEM SHALL send an `Answer` that refuses it

### Requirement 3

**User Story:** As a reviewer, I want each criterion translated by its pattern alone, so that the
step from prose to CTL is one I can follow.

#### Acceptance Criteria

1. THE SYSTEM SHALL translate a criterion by its EARS pattern and its backquoted message names, and nothing else
