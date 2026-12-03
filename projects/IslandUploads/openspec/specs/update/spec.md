# update Specification

## Purpose

A browser's update of a record on its shard. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every update is answered

The system SHALL answer every update.

#### Scenario: Update answered
- **WHEN** the browser sends an `UpdateRequest`
- **THEN** the shard SHALL send an `UpdateResponse` or an `UpdateRejected`

### Requirement: An update may be rejected

The system MAY reject an update.

#### Scenario: Rejected update
- **WHEN** the browser sends an `UpdateRequest`
- **THEN** the shard MAY send an `UpdateRejected`
