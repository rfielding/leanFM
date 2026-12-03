<!-- Written by make ears from openspec/specs/bot-turn-p/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

bot-turn-p: the requirements of OpenSpec area bot-turn-p restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every bot search is answered

#### Acceptance Criteria

1. WHEN `BotTurn` is sent THE SYSTEM SHALL send `BotMoveChosen`

### Requirement 2: A bot result is applied or dropped as stale

#### Acceptance Criteria

1. WHEN `BotMoveChosen` is sent THE SYSTEM SHALL send `Applied` or `Stale`

### Requirement 3: A late bot result may be dropped

#### Acceptance Criteria

1. WHEN `BotMoveChosen` is sent THE SYSTEM SHALL be able to send `Stale`
