<!-- Written by make ears from openspec/specs/service-level/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

service-level: the requirements of OpenSpec area service-level restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: At any load the service moves at least 15 MB/s

#### Acceptance Criteria

1. The scenario "Busy service" is measured: (always (above total 15000)) holds over measured values (check_signal)
