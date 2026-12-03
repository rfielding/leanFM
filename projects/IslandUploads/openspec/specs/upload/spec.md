# upload Specification

## Purpose

A browser's chunked upload to its shard. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: An upload never ends before it is finished or rejected

The system SHALL NOT end an upload's conversation before it is finished or rejected.

#### Scenario: Unfinished upload
- **WHEN** the browser sends an `UploadStart`
- **THEN** the shard SHALL send an `UploadResponse` or an `UploadRejected` before the conversation ends

### Requirement: No part is sent before the upload is started

The system SHALL NOT accept a part before the upload has started.

#### Scenario: Part after start
- **WHEN** the browser sends an `UploadPart`
- **THEN** the shard SHALL already have sent `UploadStarted`

### Requirement: Every part is answered next, by an acknowledgement or a rejection

The system SHALL answer every part at once, by an acknowledgement or a rejection.

#### Scenario: Part answered
- **WHEN** the browser sends an `UploadPart`
- **THEN** the next message SHALL be an `UploadPartAck` or an `UploadRejected`

### Requirement: No upload succeeds before it is finished

The system SHALL NOT report an upload's success before the browser has finished it.

#### Scenario: Success after finish
- **WHEN** the shard sends an `UploadResponse`
- **THEN** the browser SHALL already have sent `UploadFinish`

### Requirement: Every finish is answered next

The system SHALL answer every finish at once.

#### Scenario: Finish answered
- **WHEN** the browser sends `UploadFinish`
- **THEN** the next message SHALL be an `UploadResponse` or an `UploadRejected`

### Requirement: A rejected part does not end the upload

The system MAY still complete an upload after rejecting one of its parts.

#### Scenario: Rejected part
- **WHEN** the shard sends an `UploadRejected` for a part
- **THEN** the upload MAY still end with an `UploadResponse`
