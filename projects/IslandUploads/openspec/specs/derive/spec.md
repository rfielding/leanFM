# derive Specification

## Purpose

A job a shard hands to a worker, such as a thumbnail or a transcode of an uploaded file. Restated in spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every job is answered

The system SHALL answer every job, by its result or its failure.

#### Scenario: Job answered
- **WHEN** the shard sends a `JobRequest`
- **THEN** the worker SHALL send a `JobResult` or a `JobFailed`

### Requirement: A job may fail

The system MAY fail a job.

#### Scenario: Failed job
- **WHEN** the shard sends a `JobRequest`
- **THEN** the worker MAY send a `JobFailed`
