<!-- Written by make ears from openspec/specs/seat-p/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

seat-p: the requirements of OpenSpec area seat-p restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A seat is asked for before any play

#### Acceptance Criteria

1. IF `PlayMove` is sent THEN THE SYSTEM SHALL have already sent `TakeSeat`
2. IF `SetAutopilot` is sent THEN THE SYSTEM SHALL have already sent `TakeSeat`
3. IF `ProposeMerge` is sent THEN THE SYSTEM SHALL have already sent `TakeSeat`
4. IF `RespondMerge` is sent THEN THE SYSTEM SHALL have already sent `TakeSeat`

### Requirement 2: Every request about a game is answered or refused

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL send `MovePlayed` or `RequestRejected` before the conversation ends
2. WHEN `SetAutopilot` is sent THE SYSTEM SHALL send `AutopilotSet` or `RequestRejected` before the conversation ends
3. WHEN `ProposeMerge` is sent THE SYSTEM SHALL send `MergeProposed` or `RequestRejected` before the conversation ends
4. WHEN `RespondMerge` is sent THE SYSTEM SHALL send `MergeResponded` or `RequestRejected` before the conversation ends
5. WHEN `GetGameState` is sent THE SYSTEM SHALL send `GameState` or `RequestRejected` before the conversation ends
