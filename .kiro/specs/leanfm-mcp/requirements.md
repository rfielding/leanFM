<!-- Written by make ears from openspec/specs/leanfm-mcp/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

leanfm-mcp: the requirements of OpenSpec area leanfm-mcp restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: No project view or tool before the server is initialized

#### Acceptance Criteria

1. IF `ProjectView` is sent THEN THE SYSTEM SHALL have already sent `Initialized`
2. IF `SessionTool` is sent THEN THE SYSTEM SHALL have already sent `Initialized`

### Requirement 2: Every page the view asks for is shown or refused

#### Acceptance Criteria

1. WHEN `Page` is sent THE SYSTEM SHALL send `Paged` or `Refused`

### Requirement 3: A page past the end can be asked for, and is refused

#### Acceptance Criteria

1. WHEN `Page` is sent THE SYSTEM SHALL be able to send `OverBound`

### Requirement 4: Every protocol the view loads is drawn or refused

#### Acceptance Criteria

1. WHEN `Load` is sent THE SYSTEM SHALL send `Drawn` or `Refused`

### Requirement 5: A project view too large to answer is reported to the agent as failed

#### Acceptance Criteria

1. WHEN `TooLarge` is sent THE SYSTEM SHALL send `Failed`

### Requirement 6: When the agent quits, the server says goodbye

#### Acceptance Criteria

1. WHEN `Quit` is sent THE SYSTEM SHALL send `ByeDone`

### Requirement 7: A file the project does not list is refused

#### Acceptance Criteria

1. WHEN `NotListed` is sent THE SYSTEM SHALL send `Refused` next

### Requirement 8: The session ends only with Bye

#### Acceptance Criteria

1. The scenario "End" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 9: The session can always end

#### Acceptance Criteria

1. The scenario "Any point" does not go into EARS yet: its WHEN names no message of the protocol
