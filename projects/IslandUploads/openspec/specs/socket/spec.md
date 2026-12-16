# socket Specification

## Purpose

A browser's websocket to a hosted task, through the door, with each direction closed on its own. Restated in spec/IslandUploads.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: No frame up before the upgrade is accepted

The system SHALL NOT carry a frame up before the upgrade is accepted.

#### Scenario: Frame up after accept
- **WHEN** the browser sends a `FrameUp`
- **THEN** the host SHALL already have sent `WsAccepted`

### Requirement: No frame down before the upgrade is accepted

The system SHALL NOT carry a frame down before the upgrade is accepted.

#### Scenario: Frame down after accept
- **WHEN** the host sends a `FrameDown`
- **THEN** the host SHALL already have sent `WsAccepted`

### Requirement: A denied upgrade carries no frames

The system SHALL NOT carry frames on a denied upgrade.

#### Scenario: Denied upgrade
- **WHEN** the door sends an `AccessDenied`
- **THEN** the browser SHALL NOT send `FrameUp` and the host SHALL NOT send `FrameDown`

### Requirement: A websocket never ends before its up direction is closed or denied

The system SHALL NOT end a websocket before its up direction is closed or the upgrade denied.

#### Scenario: Up direction closed
- **WHEN** the browser sends a `WsUpgrade`
- **THEN** the browser SHALL send a `CloseUp` or the door an `AccessDenied` before the conversation ends

### Requirement: A websocket never ends before its down direction is closed or denied

The system SHALL NOT end a websocket before its down direction is closed or the upgrade denied.

#### Scenario: Down direction closed
- **WHEN** the browser sends a `WsUpgrade`
- **THEN** the host SHALL send a `CloseDown` or the door an `AccessDenied` before the conversation ends

### Requirement: Frames may still go down after the up direction closes

The system MAY carry frames down after the up direction closes.

#### Scenario: Down after up closes
- **WHEN** the browser sends a `CloseUp`
- **THEN** the host MAY still send a `FrameDown`

### Requirement: Frames may still go up after the down direction closes

The system MAY carry frames up after the down direction closes.

#### Scenario: Up after down closes
- **WHEN** the host sends a `CloseDown`
- **THEN** the browser MAY still send a `FrameUp`
