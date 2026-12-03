# process Specification

## Purpose

An uploaded file processed by labelling, celebrity detection, text extraction and translation. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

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
