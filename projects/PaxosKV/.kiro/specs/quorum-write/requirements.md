<!-- Written by make ears from openspec/specs/quorum-write/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

quorum-write: the requirements of OpenSpec area quorum-write restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: No success before a durable acceptance

#### Acceptance Criteria

1. IF `PutResult` is sent THEN THE SYSTEM SHALL have already sent `DurableAccepted`

### Requirement 2: Every write is answered

#### Acceptance Criteria

1. WHEN `PutRequest` is sent THE SYSTEM SHALL send `PutResponse`

### Requirement 3: A late acceptance may arrive after the answer

#### Acceptance Criteria

1. WHEN `PutResponse` is sent THE SYSTEM SHALL be able to send `DurableAccepted`

### Requirement 4: A write never ends before its answer

#### Acceptance Criteria

1. WHEN `PutRequest` is sent THE SYSTEM SHALL send `PutResponse` before the conversation ends

### Requirement 5: Last committed slot wins

#### Acceptance Criteria

1. The scenario "Disagreeing replicas" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 6: An acknowledged write survives a total shutdown

#### Acceptance Criteria

1. The scenario "Total shutdown" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 7: A write is answered under message loss and reordering

#### Acceptance Criteria

1. The scenario "Lossy network" does not go into EARS yet: its WHEN names no message of the protocol
