<!-- Written by make ears from openspec/specs/import-range/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

import-range: the requirements of OpenSpec area import-range restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every blob range request is answered

#### Acceptance Criteria

1. WHEN `BlobRequest` is sent THE SYSTEM SHALL send `BlobResponse` or `BlobMissing`

### Requirement 2: A peer may be missing a blob

#### Acceptance Criteria

1. WHEN `BlobRequest` is sent THE SYSTEM SHALL be able to send `BlobMissing`
