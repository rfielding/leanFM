# pull-page Specification

## Purpose

A shard pulling a page of records from a peer. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every page request is answered

The system SHALL answer every page request.

#### Scenario: Page answered
- **WHEN** a shard sends a `RecordsRequest`
- **THEN** the peer SHALL send a `RecordsResponse`
