<!-- Written by make ears from openspec/specs/server-start/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

server-start: the requirements of OpenSpec area server-start restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: A server listens only after reaching main

#### Acceptance Criteria

1. IF `Listening` is sent THEN THE SYSTEM SHALL have already sent `MainEntered`

### Requirement 2: A launched server comes to listen

#### Acceptance Criteria

1. WHEN `Launch` is sent THE SYSTEM SHALL send `Listening`
