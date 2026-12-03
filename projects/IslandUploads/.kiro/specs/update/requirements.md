<!-- Written by make ears from openspec/specs/update/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

update: the requirements of OpenSpec area update restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every update is answered

#### Acceptance Criteria

1. WHEN `UpdateRequest` is sent THE SYSTEM SHALL send `UpdateResponse` or `UpdateRejected`

### Requirement 2: An update may be rejected

#### Acceptance Criteria

1. WHEN `UpdateRequest` is sent THE SYSTEM SHALL be able to send `UpdateRejected`
