# import-range Specification

## Purpose

A shard importing a byte range of a blob from a peer. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every blob range request is answered

The system SHALL answer every blob range request.

#### Scenario: Range answered
- **WHEN** a shard sends a `BlobRequest`
- **THEN** the peer SHALL send a `BlobResponse` or a `BlobMissing`

### Requirement: A peer may be missing a blob

The system MAY find a peer missing a blob.

#### Scenario: Missing blob
- **WHEN** a shard sends a `BlobRequest`
- **THEN** the peer MAY send a `BlobMissing`
