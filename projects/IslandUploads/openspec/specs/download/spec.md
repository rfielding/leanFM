# download Specification

## Purpose

A browser's ranged download of a blob. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every download is answered

The system SHALL answer every download.

#### Scenario: Download answered
- **WHEN** the browser sends a `DownloadRequest`
- **THEN** the shard SHALL send a `DownloadResponse`, an `AccessDenied` or a `RangeNotSatisfiable`

### Requirement: A range may be unsatisfiable

The system MAY refuse a range it cannot satisfy.

#### Scenario: Bad range
- **WHEN** the browser sends a `DownloadRequest`
- **THEN** the shard MAY send a `RangeNotSatisfiable`
