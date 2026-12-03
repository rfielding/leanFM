<!-- Written by make ears from openspec/specs/upload/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

upload: the requirements of OpenSpec area upload restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: An upload never ends before it is finished or rejected

#### Acceptance Criteria

1. WHEN `UploadStart` is sent THE SYSTEM SHALL send `UploadResponse` or `UploadRejected` before the conversation ends

### Requirement 2: No part is sent before the upload is started

#### Acceptance Criteria

1. IF `UploadPart` is sent THEN THE SYSTEM SHALL have already sent `UploadStarted`

### Requirement 3: Every part is answered next, by an acknowledgement or a rejection

#### Acceptance Criteria

1. WHEN `UploadPart` is sent THE SYSTEM SHALL send `UploadPartAck` or `UploadRejected` next

### Requirement 4: No upload succeeds before it is finished

#### Acceptance Criteria

1. IF `UploadResponse` is sent THEN THE SYSTEM SHALL have already sent `UploadFinish`

### Requirement 5: Every finish is answered next

#### Acceptance Criteria

1. WHEN `UploadFinish` is sent THE SYSTEM SHALL send `UploadResponse` or `UploadRejected` next

### Requirement 6: A rejected part does not end the upload

#### Acceptance Criteria

1. WHEN `UploadRejected` is sent THE SYSTEM SHALL be able to send `UploadResponse`
