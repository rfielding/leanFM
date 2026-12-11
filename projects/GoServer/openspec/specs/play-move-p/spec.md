# play-move-p Specification

## Purpose

A person's move. Restated in spec/GoServer.leanfm's requirements; the protocol itself is the LeanFM layer.

A played move is also told to the game's watchers: people with the game open who may read its state. A notice only says that the game changed and its state should be fetched again; it may be lost on the way, and the state always comes from the game state itself.

The board rules are written as scenarios on 3 by 3 and 5 by 5 boards with three players, numbered 0, 1 and 2 as in spec/Board.lean. A position is the player to move, the rows from the top (as many rows as points in a row, which sets the board's size), where a dot is an empty point and a digit is that player's stone, and each player's losses (the stones they have had captured), in player order. In a move, x is the column and y the row, both counted from 0 at the top left.

A point's neighbours are the points to its left, right, above and below it; past the edge of the board there is no point, so a point on the edge has fewer neighbours and the edge is never captured. A group is a stone together with every stone of the same player reached from it through neighbours. A liberty of a group is an empty neighbour of one of its stones. A game starts on an empty board with player 0 to move and no losses. A move is a pass or a stone placed on a point, and the position also records which players have passed since the last stone was placed.

## Requirements

### Requirement: A move is played or refused

The system SHALL play or refuse every move.

#### Scenario: Move answered
- **WHEN** the person sends `PlayMove`
- **THEN** the server SHALL send `MovePlayed` or `RequestRejected`

### Requirement: Watchers are told of every played move

The system SHALL tell the game's watchers of every played move, as a hint to fetch the game's state.

#### Scenario: A played move is told to the watchers
- **WHEN** the server sends `MovePlayed`
- **THEN** the server SHALL send `MoveNotice` to the watchers

### Requirement: A refused move is told to no one

The system SHALL NOT tell anyone of a refused move.

#### Scenario: A refused move is not told
- **WHEN** the server sends `RequestRejected`
- **THEN** the server SHALL NOT send `MoveNotice` to the watchers

### Requirement: A group with no liberty is captured

A stone that takes another player's group's last liberty SHALL capture that group: its stones are removed and counted as their player's losses, and the watchers SHALL be told of the move.

#### Scenario: The stone in the corner is captured
- **GIVEN** the position:
      player 0 to move
      1..
      0..
      ...
- **WHEN** the person sends `PlayMove` with kind place, x 1, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the server SHALL send `MoveNotice` to the watchers
- **AND** the position is:
      player 1 to move
      .0.
      0..
      ...
      losses 0 1 0

#### Scenario: Every group keeps a liberty, so nothing is captured
- **GIVEN** the position:
      player 0 to move
      .....
      .1...
      .10..
      ..0..
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 1
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .....
      .10..
      .10..
      ..0..
      .....
      losses 0 0 0

#### Scenario: A stone short its last liberty is captured
- **GIVEN** the position:
      player 0 to move
      .....
      ..0..
      .01..
      ..0..
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 3, y 2
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .....
      ..0..
      .0.0.
      ..0..
      .....
      losses 0 1 0

### Requirement: Suicide is legal and costs the mover

A stone placed where its group has no liberty, capturing nothing, SHALL be removed and counted as the mover's loss; it is still a played move, and the watchers SHALL be told of it.

#### Scenario: A stone played into a held corner is removed
- **GIVEN** the position:
      player 0 to move
      .1.
      2..
      ...
- **WHEN** the person sends `PlayMove` with kind place, x 0, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the server SHALL send `MoveNotice` to the watchers
- **AND** the position is:
      player 1 to move
      .1.
      2..
      ...
      losses 1 0 0

#### Scenario: A stone played into an eye is removed
- **GIVEN** the position:
      player 0 to move
      .....
      ..1..
      .1.1.
      ..1..
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 2
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .....
      ..1..
      .1.1.
      ..1..
      .....
      losses 1 0 0

#### Scenario: A suicide removes the mover's whole group
- **GIVEN** the position:
      player 0 to move
      00.1.
      1111.
      .....
      .....
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      ...1.
      1111.
      .....
      .....
      .....
      losses 3 0 0

#### Scenario: The points a suicide empties can become two eyes
- **GIVEN** the position:
      player 1 to move
      ...1.
      1111.
      .....
      .....
      .....
      losses 3 0 0
- **WHEN** the person sends `PlayMove` with kind place, x 1, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 2 to move
      .1.1.
      1111.
      .....
      .....
      .....
      losses 3 0 0

### Requirement: A capture comes first

A placed stone that captures SHALL stay, even when it had no empty neighbour when it was placed.

#### Scenario: The placed stone captures and stays
- **GIVEN** the position:
      player 0 to move
      .10
      10.
      0..
- **WHEN** the person sends `PlayMove` with kind place, x 0, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      0.0
      .0.
      0..
      losses 0 2 0

### Requirement: One move can capture two players

A stone that takes the last liberty of two players' groups SHALL capture both.

#### Scenario: Two groups are captured at once
- **GIVEN** the position:
      player 0 to move
      1.2
      0.0
      ...
- **WHEN** the person sends `PlayMove` with kind place, x 1, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .0.
      0.0
      ...
      losses 0 1 1

#### Scenario: Two separate groups lose their last liberty at one point
- **GIVEN** the position:
      player 0 to move
      .0.0.
      01.20
      .0.0.
      .....
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 1
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .0.0.
      0.0.0
      .0.0.
      .....
      .....
      losses 0 1 1

### Requirement: Every dead group is marked first

Every group a stone leaves with no liberty SHALL be captured, judged on the board as it stands when the stone is placed, so removing one group gives no liberty to another.

#### Scenario: Two touching groups both die
- **GIVEN** the position:
      player 0 to move
      112
      1.2
      000
- **WHEN** the person sends `PlayMove` with kind place, x 1, y 1
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      ...
      .0.
      000
      losses 0 3 2

#### Scenario: A group and the stone it touches both die
- **GIVEN** the position:
      player 0 to move
      .00..
      0120.
      01...
      .0...
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 2
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .00..
      0..0.
      0.0..
      .0...
      .....
      losses 0 2 1

### Requirement: A group is captured once

A group that touches the placed stone on several sides SHALL be captured once, its stones counted once in its player's losses.

#### Scenario: One group on three sides costs five stones, not fifteen
- **GIVEN** the position:
      player 0 to move
      .000.
      01110
      01.10
      .0.0.
      .....
- **WHEN** the person sends `PlayMove` with kind place, x 2, y 2
- **THEN** the server SHALL send `MovePlayed`
- **AND** the position is:
      player 1 to move
      .000.
      0...0
      0.0.0
      .0.0.
      .....
      losses 0 5 0

### Requirement: A move on an occupied point is refused

A stone placed on a point that holds a stone SHALL be refused, the position SHALL stay as it was, and the watchers SHALL NOT be told.

#### Scenario: The occupied centre is refused
- **GIVEN** the position:
      player 0 to move
      ...
      .1.
      ...
- **WHEN** the person sends `PlayMove` with kind place, x 1, y 1
- **THEN** the server SHALL send `RequestRejected`
- **AND** the server SHALL NOT send `MoveNotice` to the watchers
- **AND** the position is:
      player 0 to move
      ...
      .1.
      ...
      losses 0 0 0

### Requirement: The turn goes round

After a move the turn SHALL pass to the next player, and from the last player back to player 0; a pass is a played move, and the watchers SHALL be told of it.

#### Scenario: A pass by player 2 gives the turn to player 0
- **GIVEN** the position:
      player 2 to move
      ...
      ...
      ...
- **WHEN** the person sends `PlayMove` with kind pass, x 0, y 0
- **THEN** the server SHALL send `MovePlayed`
- **AND** the server SHALL send `MoveNotice` to the watchers
- **AND** the position is:
      player 0 to move
      ...
      ...
      ...
      losses 0 0 0
