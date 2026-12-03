<!-- Written by make ears from openspec/specs/turn/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

turn: the requirements of OpenSpec area turn restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Turns always end

#### Acceptance Criteria

1. WHEN the conversation starts THE SYSTEM SHALL send `Applied` or `Stale` or `ClockRanOut` or `Passed`

### Requirement 2: A turn never ends twice

#### Acceptance Criteria

1. The scenario "One end per turn" does not go into EARS yet: its WHEN names no message of the protocol
