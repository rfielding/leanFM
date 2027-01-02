# GoServer: open questions

Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.
Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.

## Which message is meant

- turn: scenario 2.1 (A turn never ends twice / One end per turn): which message of Turn does WHEN "a turn ends" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline

## Not translated yet

- none

## Possible, and named by no scenario: what must follow each?

- `SeatPlanSet` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, GamesListed or RequestRejected follow it.
- `SeatTaken` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, GamesListed, RequestRejected, PlayMove, SetAutopilot, ProposeMerge, RespondMerge or GetGameState follow it.
- `SeatLeft` The protocol lets ListGames, SetSeatPlan, TakeSeat, LeaveSeat, StartGame, GamesListed or RequestRejected follow it.
- `StartGame` The protocol lets ListGames, GameStarted, RequestRejected or GamesListed follow it.
- `SignOut` The protocol lets ListGames, SignedOut, GamesListed or RequestRejected follow it.
