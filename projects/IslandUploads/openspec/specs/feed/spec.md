# feed Specification

## Purpose

A browser's request for a page of its feed. Restated from spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every feed request is answered

The system SHALL answer every feed request.

#### Scenario: Feed answered
- **WHEN** the browser sends a `FeedRequest`
- **THEN** the shard SHALL send a `FeedResponse` or an `AccessDenied`

### Requirement: A feed request may be denied

The system MAY deny a feed request.

#### Scenario: Denied feed
- **WHEN** the browser sends a `FeedRequest`
- **THEN** the shard MAY send an `AccessDenied`
