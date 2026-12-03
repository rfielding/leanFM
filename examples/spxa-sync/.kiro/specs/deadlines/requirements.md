# Requirements Document

## Introduction

Two deadlines over examples/spxa-sync/Sync.leanfm (clause selfhost.requirements.ears.deadlines): the
response that must follow is decided by CTL, and how soon is a matter of runs.

## Requirements

### Requirement 1: Resync in time

#### Acceptance Criteria

1. WHEN the server sends `Reconnect` THE SYSTEM SHALL send `Resynced` within 2 seconds

### Requirement 2: Close in time

#### Acceptance Criteria

1. WHEN the editor sends `Open` THE SYSTEM SHALL send `Close` within 1 s
