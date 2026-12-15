# go-server Specification

## Purpose

A person's part of GoServer: signing in, the rooms, and the games joined there. Restated in spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

## Requirements

### Requirement: A person enters a room only after signing in

The system SHALL NOT let a person enter a room before signing in.

#### Scenario: Enter after sign-in
- **WHEN** the person sends `EnterRoom`
- **THEN** the server SHALL already have sent `SessionIssued`

### Requirement: A person in a room can enter another room

The system MAY let a person in a room enter another room.

#### Scenario: Another room
- **WHEN** the server sends `RoomEntered`
- **THEN** the person MAY still send `EnterRoom`

### Requirement: Nothing is asked of a room before it is entered

The system SHALL NOT take a request about a room before the person has entered it.

#### Scenario: ListGames after entering
- **WHEN** the person sends `ListGames`
- **THEN** the server SHALL already have sent `RoomEntered`

#### Scenario: CreateRoom after entering
- **WHEN** the person sends `CreateRoom`
- **THEN** the server SHALL already have sent `RoomEntered`

#### Scenario: SendRoomChat after entering
- **WHEN** the person sends `SendRoomChat`
- **THEN** the server SHALL already have sent `RoomEntered`

#### Scenario: CreateGame after entering
- **WHEN** the person sends `CreateGame`
- **THEN** the server SHALL already have sent `RoomEntered`

#### Scenario: JoinGame after entering
- **WHEN** the person sends `JoinGame`
- **THEN** the server SHALL already have sent `RoomEntered`

### Requirement: Every sign-in attempt is answered

The system SHALL answer every sign-in attempt.

#### Scenario: Sign-in answered
- **WHEN** the person sends `IssueSession`
- **THEN** the server SHALL send `SessionIssued` or `SignInRefused` before the conversation ends

### Requirement: A refused sign-in ends the person's part

The system SHALL end the person's part of the conversation when it refuses a sign-in; the browser signs in again on a new connection.

#### Scenario: Refused
- **WHEN** the server sends `SignInRefused`
- **THEN** the person's part of the conversation SHALL end

### Requirement: A signed-in person does not sign in again in that session

The system SHALL NOT take a second sign-in in a session.

#### Scenario: No second sign-in
- **WHEN** the server sends `SessionIssued`
- **THEN** the person SHALL NOT send `IssueSession`

### Requirement: Every request in the room is answered or refused

The system SHALL answer or refuse every request made in a room.

#### Scenario: EnterRoom answered
- **WHEN** the person sends `EnterRoom`
- **THEN** the server SHALL send `RoomEntered` or `RequestRejected` before the conversation ends

#### Scenario: CreateRoom answered
- **WHEN** the person sends `CreateRoom`
- **THEN** the server SHALL send `RoomCreated` or `RequestRejected` before the conversation ends

#### Scenario: SendRoomChat answered
- **WHEN** the person sends `SendRoomChat`
- **THEN** the server SHALL send `RoomChat` or `RequestRejected` before the conversation ends

#### Scenario: ListGames answered
- **WHEN** the person sends `ListGames`
- **THEN** the server SHALL send `GamesListed` or `RequestRejected` before the conversation ends

#### Scenario: JoinGame answered
- **WHEN** the person sends `JoinGame`
- **THEN** the server SHALL send `GameJoined` or `RequestRejected` before the conversation ends

#### Scenario: CreateGame answered
- **WHEN** the person sends `CreateGame`
- **THEN** the server SHALL send `GameCreated` or `RequestRejected` before the conversation ends

#### Scenario: WatchGame answered
- **WHEN** the person sends `WatchGame`
- **THEN** the server SHALL send `WatchStarted` or `RequestRejected` before the conversation ends

### Requirement: A person moves only in a game they joined

The system SHALL NOT take a move from a person before they joined the game.

#### Scenario: Move after joining
- **WHEN** the person sends `PlayMove`
- **THEN** the server SHALL already have sent `GameJoined`

### Requirement: After signing out a person asks nothing more of a room or a game

The system SHALL NOT take a request about a room or a game after the person signed out.

#### Scenario: Nothing after sign-out
- **WHEN** the server sends `SignedOut`
- **THEN** the person SHALL NOT send `CreateRoom`, `SendRoomChat`, `CreateGame`, `JoinGame` or `PlayMove`
