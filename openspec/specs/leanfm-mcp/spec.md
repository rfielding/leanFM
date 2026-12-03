# leanfm-mcp Specification

## Purpose

LeanFM's own MCP conversation: an agent, its host, the view, the server and the disk. Restated from
LeanFM/LLMGenerated/LeanFM.leanfm's requirements over LeanFMMcp; the protocol, and the MCP grammar the
host follows, are the LeanFM layer.

## Requirements

### Requirement: No project view or tool before the server is initialized

The host SHALL NOT ask for a project view or a tool before the server is initialized.

#### Scenario: Project view after initialize
- **WHEN** the host asks for a `ProjectView`
- **THEN** the server SHALL already have answered `Initialized`

#### Scenario: Tool after initialize
- **WHEN** the host calls a `SessionTool`
- **THEN** the server SHALL already have answered `Initialized`

### Requirement: Every page the view asks for is shown or refused

The host SHALL show or refuse every page the view asks for.

#### Scenario: Page answered
- **WHEN** the view asks for a `Page`
- **THEN** the host SHALL send `Paged` or `Refused`

### Requirement: A page past the end the view was shown can be asked for, and is refused

The server MAY be asked for a page past the end the view was shown, and refuses it.

#### Scenario: Page past the end
- **WHEN** the view asks for a `Page`
- **THEN** the server MAY answer `OverBound`

### Requirement: Every protocol the view loads is drawn or refused

The host SHALL draw or refuse every protocol the view loads.

#### Scenario: Load answered
- **WHEN** the view asks to `Load` a protocol
- **THEN** the host SHALL send `Drawn` or `Refused`

### Requirement: A project view too large to answer is reported to the agent as failed

The host SHALL report a project view too large to answer to the agent as failed.

#### Scenario: Too large
- **WHEN** the server answers `TooLarge`
- **THEN** the host SHALL report `Failed`

### Requirement: When the agent quits, the server says goodbye

The server SHALL say goodbye when the agent quits.

#### Scenario: Quit
- **WHEN** the agent sends `Quit`
- **THEN** the server SHALL answer `ByeDone`

### Requirement: A file the project does not list is refused

The host SHALL refuse at once a file the project does not list.

#### Scenario: Unlisted file
- **WHEN** the server answers `NotListed`
- **THEN** the next message SHALL be `Refused`

### Requirement: The session ends only with Bye

The conversation SHALL end only after the server has said goodbye.

#### Scenario: End
- **WHEN** the conversation ends
- **THEN** its last message SHALL be `ByeDone`

### Requirement: The session can always end

The conversation SHALL be able to end from wherever it is.

#### Scenario: Any point
- **WHEN** the conversation is at any point
- **THEN** it SHALL still be able to end
