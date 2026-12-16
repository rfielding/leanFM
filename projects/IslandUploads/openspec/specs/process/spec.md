# process Specification

## Purpose

An uploaded file processed by labelling, celebrity detection, text extraction and translation. Restated in spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every uploaded file is processed

The system SHALL process every uploaded file.

#### Scenario: File processed
- **WHEN** the shard sends a `LabelRequest`
- **THEN** the shard SHALL send `Processed`

### Requirement: A file with a face may go to celebrity detection

The system MAY send a labelled image to celebrity detection.

#### Scenario: Face found
- **WHEN** the labeler sends a `LabelResult`
- **THEN** the shard MAY send a `CelebrityRequest`

### Requirement: Celebrity detection runs only on a labelled image

The system SHALL NOT ask for celebrity detection before the image is labelled.

#### Scenario: Detection after label
- **WHEN** the shard sends a `CelebrityRequest`
- **THEN** the labeler SHALL already have sent a `LabelResult`

### Requirement: Translation runs only on extracted text

The system SHALL NOT ask for a translation before the text is extracted.

#### Scenario: Translation after extraction
- **WHEN** the shard sends a `TranslateRequest`
- **THEN** the extractor SHALL already have sent an `ExtractResult`

### Requirement: Labelling and extraction run in parallel

The system SHALL let labelling and extraction finish in either order.

#### Scenario: Labelling first
- **WHEN** the labeler sends a `LabelResult`
- **THEN** the extractor MAY still send an `ExtractResult`

#### Scenario: Extraction first
- **WHEN** the extractor sends an `ExtractResult`
- **THEN** the labeler MAY still send a `LabelResult`

### Requirement: Every labelled image is looked at for a face

The system SHALL decide for every labelled image whether it shows a face.

#### Scenario: Face decided
- **WHEN** the labeler sends a `LabelResult`
- **THEN** the shard SHALL send a `CelebrityRequest` or a `NoFace`

### Requirement: Every celebrity request is answered

The system SHALL answer every celebrity request.

#### Scenario: Celebrity answered
- **WHEN** the shard sends a `CelebrityRequest`
- **THEN** the celebrity detector SHALL send a `CelebrityResult`

### Requirement: Every extraction request is answered

The system SHALL answer every extraction request.

#### Scenario: Extraction answered
- **WHEN** the shard sends an `ExtractRequest`
- **THEN** the extractor SHALL send an `ExtractResult`

### Requirement: Every extracted text is translated or found empty

The system SHALL decide for every extracted text whether there is text to translate.

#### Scenario: Text decided
- **WHEN** the extractor sends an `ExtractResult`
- **THEN** the shard SHALL send a `TranslateRequest` or a `NoText`

### Requirement: Every translation request is answered

The system SHALL answer every translation request.

#### Scenario: Translation answered
- **WHEN** the shard sends a `TranslateRequest`
- **THEN** the translator SHALL send a `TranslateResult`

### Requirement: A file is processed only after its face is decided

The system SHALL NOT say a file is processed before celebrity detection is answered or no face is found.

#### Scenario: Processed after face
- **WHEN** the shard sends `Processed`
- **THEN** the shard SHALL already have sent `CelebrityResult` or `NoFace`

### Requirement: A file is processed only after its text is decided

The system SHALL NOT say a file is processed before translation is answered or no text is found.

#### Scenario: Processed after text
- **WHEN** the shard sends `Processed`
- **THEN** the shard SHALL already have sent `TranslateResult` or `NoText`
