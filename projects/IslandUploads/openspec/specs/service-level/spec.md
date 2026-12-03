# service-level Specification

## Purpose

The service level measured from a busy log (spec/throughput.reduce). Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: At any load the service moves at least 15 MB/s

The system SHALL move at least 15 MB/s in all, at any load.

#### Scenario: Busy service
- **WHEN** many uploads are in flight
- **THEN** every task together SHALL move at least 15000 kB/s
