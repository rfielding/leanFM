# forward Specification

## Purpose

A browser's call to a hosted task, through the door that checks it. Restated in spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: Every forwarded call is answered by the door

The system SHALL answer every call the browser makes through the door.

#### Scenario: Call answered
- **WHEN** the browser sends an `ApiRequest`
- **THEN** the door SHALL send an `ApiResponse` or an `AccessDenied`

### Requirement: The host is asked before it replies

The system SHALL NOT let the host reply to a call it was not given.

#### Scenario: Reply after forward
- **WHEN** the host sends an `ApiReply`
- **THEN** the door SHALL already have sent `ApiForward`

### Requirement: The door answers only after the host's reply

The system SHALL NOT answer a forwarded call before the host replies.

#### Scenario: Response after reply
- **WHEN** the door sends an `ApiResponse`
- **THEN** the host SHALL already have sent `ApiReply`

### Requirement: A denied call never reaches the host

The system SHALL NOT forward a call it denied.

#### Scenario: Denied call
- **WHEN** the door sends an `AccessDenied`
- **THEN** the door SHALL NOT send `ApiForward`
