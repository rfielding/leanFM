<!-- Written by make ears from openspec/specs/challenge/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

challenge: the requirements of OpenSpec area challenge restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: The challenge can end only with the game started

#### Acceptance Criteria

1. The scenario "Challenge ends" does not go into EARS yet: its WHEN names no message of the protocol

### Requirement 2: A refused request leaves the challenge open

#### Acceptance Criteria

1. WHEN `RequestRejected` is sent THE SYSTEM SHALL be able to send `GameStarted`
