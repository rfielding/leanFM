<!-- Written by make ears from openspec/specs/download/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

download: the requirements of OpenSpec area download restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every download is answered

#### Acceptance Criteria

1. WHEN `DownloadRequest` is sent THE SYSTEM SHALL send `DownloadResponse` or `AccessDenied` or `RangeNotSatisfiable`

### Requirement 2: A range may be unsatisfiable

#### Acceptance Criteria

1. WHEN `DownloadRequest` is sent THE SYSTEM SHALL be able to send `RangeNotSatisfiable`
