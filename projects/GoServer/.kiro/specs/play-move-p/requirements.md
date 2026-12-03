<!-- Written by make ears from openspec/specs/play-move-p/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

play-move-p: the requirements of OpenSpec area play-move-p restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A move is played or refused

#### Acceptance Criteria

1. WHEN `PlayMove` is sent THE SYSTEM SHALL send `MovePlayed` or `RequestRejected`
