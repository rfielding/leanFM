# GoServer: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- turn: scenario 2.1 (A turn never ends twice / One end per turn): which message of Turn does WHEN "a turn ends" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `SeatPlanSet` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, GamesListed or RequestRejected follow it. Offered, proved over GoServer: WHEN `SeatPlanSet` is sent THE SYSTEM SHALL send `ListGames` or `SetSeatPlan` or `TakeSeat` or `LeaveSeat` or `StartGame` or `GamesListed` or `RequestRejected` next (stronglyImplies (on SeatPlanSet) (allNext (or (on ListGames) (on SetSeatPlan) (on TakeSeat) (on LeaveSeat) (on StartGame) (on GamesListed) (on RequestRejected))))
- `SeatTaken` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, PlayMove, SetAutopilot, ProposeMerge, RespondMerge, GetGameState, GamesListed or RequestRejected follow it. Offered, proved over GoServer: WHEN `SeatTaken` is sent THE SYSTEM SHALL send `ListGames` or `SetSeatPlan` or `TakeSeat` or `LeaveSeat` or `StartGame` or `PlayMove` or `SetAutopilot` or `ProposeMerge` or `RespondMerge` or `GetGameState` or `GamesListed` or `RequestRejected` next (stronglyImplies (on SeatTaken) (allNext (or (on ListGames) (on SetSeatPlan) (on TakeSeat) (on LeaveSeat) (on StartGame) (on PlayMove) (on SetAutopilot) (on ProposeMerge) (on RespondMerge) (on GetGameState) (on GamesListed) (on RequestRejected))))
- `SeatLeft` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, GamesListed or RequestRejected follow it. Offered, proved over GoServer: WHEN `SeatLeft` is sent THE SYSTEM SHALL send `ListGames` or `SetSeatPlan` or `TakeSeat` or `LeaveSeat` or `StartGame` or `GamesListed` or `RequestRejected` next (stronglyImplies (on SeatLeft) (allNext (or (on ListGames) (on SetSeatPlan) (on TakeSeat) (on LeaveSeat) (on StartGame) (on GamesListed) (on RequestRejected))))
- `StartGame` The protocol lets ListGames, GameStarted, RequestRejected or GamesListed follow it. Offered, proved over GoServer: WHEN `StartGame` is sent THE SYSTEM SHALL send `ListGames` or `GameStarted` or `RequestRejected` or `GamesListed` next (stronglyImplies (on StartGame) (allNext (or (on ListGames) (on GameStarted) (on RequestRejected) (on GamesListed))))
- `SignOut` The protocol lets ListGames, SignedOut, GamesListed or RequestRejected follow it. Offered, proved over GoServer: WHEN `SignOut` is sent THE SYSTEM SHALL send `ListGames` or `SignedOut` or `GamesListed` or `RequestRejected` next (stronglyImplies (on SignOut) (allNext (or (on ListGames) (on SignedOut) (on GamesListed) (on RequestRejected))))
