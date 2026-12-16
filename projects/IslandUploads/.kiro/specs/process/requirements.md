<!-- Written by make ears from openspec/specs/process/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

process: the requirements of OpenSpec area process restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every uploaded file is processed

#### Acceptance Criteria

1. WHEN `LabelRequest` is sent THE SYSTEM SHALL send `Processed`

### Requirement 2: A file with a face may go to celebrity detection

#### Acceptance Criteria

1. WHEN `LabelResult` is sent THE SYSTEM SHALL be able to send `CelebrityRequest`

### Requirement 3: Celebrity detection runs only on a labelled image

#### Acceptance Criteria

1. IF `CelebrityRequest` is sent THEN THE SYSTEM SHALL have already sent `LabelResult`

### Requirement 4: Translation runs only on extracted text

#### Acceptance Criteria

1. IF `TranslateRequest` is sent THEN THE SYSTEM SHALL have already sent `ExtractResult`

### Requirement 5: Labelling and extraction run in parallel

#### Acceptance Criteria

1. WHEN `LabelResult` is sent THE SYSTEM SHALL be able to send `ExtractResult`
2. WHEN `ExtractResult` is sent THE SYSTEM SHALL be able to send `LabelResult`

### Requirement 6: Every labelled image is looked at for a face

#### Acceptance Criteria

1. WHEN `LabelResult` is sent THE SYSTEM SHALL send `CelebrityRequest` or `NoFace`

### Requirement 7: Every celebrity request is answered

#### Acceptance Criteria

1. WHEN `CelebrityRequest` is sent THE SYSTEM SHALL send `CelebrityResult`

### Requirement 8: Every extraction request is answered

#### Acceptance Criteria

1. WHEN `ExtractRequest` is sent THE SYSTEM SHALL send `ExtractResult`

### Requirement 9: Every extracted text is translated or found empty

#### Acceptance Criteria

1. WHEN `ExtractResult` is sent THE SYSTEM SHALL send `TranslateRequest` or `NoText`

### Requirement 10: Every translation request is answered

#### Acceptance Criteria

1. WHEN `TranslateRequest` is sent THE SYSTEM SHALL send `TranslateResult`

### Requirement 11: A file is processed only after its face is decided

#### Acceptance Criteria

1. IF `Processed` is sent THEN THE SYSTEM SHALL have already sent `CelebrityResult` or `NoFace`

### Requirement 12: A file is processed only after its text is decided

#### Acceptance Criteria

1. IF `Processed` is sent THEN THE SYSTEM SHALL have already sent `TranslateResult` or `NoText`
