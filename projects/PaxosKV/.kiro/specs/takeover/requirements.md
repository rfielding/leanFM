<!-- Written by make ears from openspec/specs/takeover/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

takeover: the requirements of OpenSpec area takeover restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A takeover accepts only after a promise

#### Acceptance Criteria

1. IF `Accept` is sent THEN THE SYSTEM SHALL have already sent `Promise`

### Requirement 2: A takeover always finishes

#### Acceptance Criteria

1. The scenario "Takeover finishes" does not go into EARS yet: its WHEN names no message of the protocol
