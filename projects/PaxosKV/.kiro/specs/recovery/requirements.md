<!-- Written by make ears from openspec/specs/recovery/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

recovery: the requirements of OpenSpec area recovery restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Recovery precedes availability

#### Acceptance Criteria

1. IF `Available` is sent THEN THE SYSTEM SHALL have already sent `RecoverAcceptedLog`

### Requirement 2: A restarted replica becomes available

#### Acceptance Criteria

1. WHEN `Restarted` is sent THE SYSTEM SHALL send `Available`

### Requirement 3: Possibly one replica unavailable

#### Acceptance Criteria

1. The scenario "Replica down" does not go into EARS yet: its WHEN names no message of the protocol
