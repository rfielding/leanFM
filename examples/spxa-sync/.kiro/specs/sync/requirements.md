# Requirements Document

## Introduction

The Spectra example's two requirements about a dropped connection, written in EARS by hand: one
feature and one guarantee that contradict each other in words (clause selfhost.requirements.openspec.spectra).

## Requirements

### Requirement 1: Reconnection

#### Acceptance Criteria

1. WHEN the connection drops unexpectedly THE SYSTEM SHALL attempt to reconnect with exponential backoff

### Requirement 2: No Reconnection

#### Acceptance Criteria

1. IF the connection drops unexpectedly THEN THE SYSTEM SHALL NOT attempt to reconnect
