# replicate Specification

## Purpose

A shard telling a peer which records it has. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every IHave is answered

The system SHALL answer every IHave.

#### Scenario: IHave answered
- **WHEN** a shard sends an `IHaveRequest`
- **THEN** the peer SHALL send an `IHaveResponse`
