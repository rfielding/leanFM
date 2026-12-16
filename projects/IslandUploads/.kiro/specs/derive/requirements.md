<!-- Written by make ears from openspec/specs/derive/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

derive: the requirements of OpenSpec area derive restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every job is answered

#### Acceptance Criteria

1. WHEN `JobRequest` is sent THE SYSTEM SHALL send `JobResult` or `JobFailed`

### Requirement 2: A job may fail

#### Acceptance Criteria

1. WHEN `JobRequest` is sent THE SYSTEM SHALL be able to send `JobFailed`
