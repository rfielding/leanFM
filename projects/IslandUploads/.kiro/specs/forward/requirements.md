<!-- Written by make ears from openspec/specs/forward/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

forward: the requirements of OpenSpec area forward restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every forwarded call is answered by the door

#### Acceptance Criteria

1. WHEN `ApiRequest` is sent THE SYSTEM SHALL send `ApiResponse` or `AccessDenied`

### Requirement 2: The host is asked before it replies

#### Acceptance Criteria

1. IF `ApiReply` is sent THEN THE SYSTEM SHALL have already sent `ApiForward`

### Requirement 3: The door answers only after the host's reply

#### Acceptance Criteria

1. IF `ApiResponse` is sent THEN THE SYSTEM SHALL have already sent `ApiReply`

### Requirement 4: A denied call never reaches the host

#### Acceptance Criteria

1. IF `AccessDenied` is sent THEN THE SYSTEM SHALL NOT send `ApiForward`
