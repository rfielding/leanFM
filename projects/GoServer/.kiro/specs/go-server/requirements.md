<!-- Written by make ears from openspec/specs/go-server/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

go-server: the requirements of OpenSpec area go-server restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A person enters a room only after signing in

#### Acceptance Criteria

1. IF `EnterRoom` is sent THEN THE SYSTEM SHALL have already sent `SessionIssued`

### Requirement 2: A person in a room can enter another room

#### Acceptance Criteria

1. WHEN `RoomEntered` is sent THE SYSTEM SHALL be able to send `EnterRoom`

### Requirement 3: Nothing is asked of a room before it is entered

#### Acceptance Criteria

1. IF `ListGames` is sent THEN THE SYSTEM SHALL have already sent `RoomEntered`
2. IF `CreateRoom` is sent THEN THE SYSTEM SHALL have already sent `RoomEntered`
3. IF `SendRoomChat` is sent THEN THE SYSTEM SHALL have already sent `RoomEntered`
4. IF `CreateGame` is sent THEN THE SYSTEM SHALL have already sent `RoomEntered`
5. IF `JoinGame` is sent THEN THE SYSTEM SHALL have already sent `RoomEntered`

### Requirement 4: Every sign-in attempt is answered

#### Acceptance Criteria

1. WHEN `IssueSession` is sent THE SYSTEM SHALL send `SessionIssued` or `SignInRefused` before the conversation ends

### Requirement 5: A refused sign-in ends the person's part

#### Acceptance Criteria

1. IF `SignInRefused` is sent THEN THE SYSTEM SHALL end the conversation

### Requirement 6: A signed-in person does not sign in again in that session

#### Acceptance Criteria

1. IF `SessionIssued` is sent THEN THE SYSTEM SHALL NOT send `IssueSession`

### Requirement 7: Every request in the room is answered or refused

#### Acceptance Criteria

1. WHEN `EnterRoom` is sent THE SYSTEM SHALL send `RoomEntered` or `RequestRejected` before the conversation ends
2. WHEN `CreateRoom` is sent THE SYSTEM SHALL send `RoomCreated` or `RequestRejected` before the conversation ends
3. WHEN `SendRoomChat` is sent THE SYSTEM SHALL send `RoomChat` or `RequestRejected` before the conversation ends
4. WHEN `ListGames` is sent THE SYSTEM SHALL send `GamesListed` or `RequestRejected` before the conversation ends
5. WHEN `JoinGame` is sent THE SYSTEM SHALL send `GameJoined` or `RequestRejected` before the conversation ends
6. WHEN `CreateGame` is sent THE SYSTEM SHALL send `GameCreated` or `RequestRejected` before the conversation ends
7. WHEN `WatchGame` is sent THE SYSTEM SHALL send `WatchStarted` or `RequestRejected` before the conversation ends

### Requirement 8: A person moves only in a game they joined

#### Acceptance Criteria

1. IF `PlayMove` is sent THEN THE SYSTEM SHALL have already sent `GameJoined`

### Requirement 9: After signing out a person asks nothing more of a room or a game

#### Acceptance Criteria

1. IF `SignedOut` is sent THEN THE SYSTEM SHALL NOT send `CreateRoom` or `SendRoomChat` or `CreateGame` or `JoinGame` or `PlayMove`
