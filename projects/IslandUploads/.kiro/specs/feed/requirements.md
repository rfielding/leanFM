<!-- Written by make ears from openspec/specs/feed/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->
# Requirements Document

## Introduction

feed: the requirements of OpenSpec area feed restated in EARS by openspec_check, scenario N.k as criterion N.k

## Requirements

### Requirement 1: Every feed request is answered

#### Acceptance Criteria

1. WHEN `FeedRequest` is sent THE SYSTEM SHALL send `FeedResponse` or `AccessDenied`

### Requirement 2: A feed request may be denied

#### Acceptance Criteria

1. WHEN `FeedRequest` is sent THE SYSTEM SHALL be able to send `AccessDenied`
