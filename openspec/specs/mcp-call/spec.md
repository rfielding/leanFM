# mcp-call Specification

## Purpose

One MCP request to a LeanFM server, as its log records it. Restated from
LeanFM/LLMGenerated/LeanFM.leanfm's requirements over McpCall; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every MCP request a server takes is answered

The server SHALL answer every MCP request it takes.

#### Scenario: Request answered
- **WHEN** a client sends a `Call`
- **THEN** the server SHALL send an `Answer`
