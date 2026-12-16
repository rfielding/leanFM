<!-- Written by make ears from openspec/specs/socket/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

socket: the requirements of OpenSpec area socket restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: No frame up before the upgrade is accepted

#### Acceptance Criteria

1. IF `FrameUp` is sent THEN THE SYSTEM SHALL have already sent `WsAccepted`

### Requirement 2: No frame down before the upgrade is accepted

#### Acceptance Criteria

1. IF `FrameDown` is sent THEN THE SYSTEM SHALL have already sent `WsAccepted`

### Requirement 3: A denied upgrade carries no frames

#### Acceptance Criteria

1. WHEN `AccessDenied` is sent THE SYSTEM SHALL NOT send `FrameUp`, and SHALL NOT send `FrameDown`

### Requirement 4: A websocket never ends before its up direction is closed or denied

#### Acceptance Criteria

1. WHEN `WsUpgrade` is sent THE SYSTEM SHALL send `CloseUp` or `AccessDenied` before the conversation ends

### Requirement 5: A websocket never ends before its down direction is closed or denied

#### Acceptance Criteria

1. WHEN `WsUpgrade` is sent THE SYSTEM SHALL send `CloseDown` or `AccessDenied` before the conversation ends

### Requirement 6: Frames may still go down after the up direction closes

#### Acceptance Criteria

1. WHEN `CloseUp` is sent THE SYSTEM SHALL be able to send `FrameDown`

### Requirement 7: Frames may still go up after the down direction closes

#### Acceptance Criteria

1. WHEN `CloseDown` is sent THE SYSTEM SHALL be able to send `FrameUp`
