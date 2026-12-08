# counter-p Specification

## Purpose

A counter that adds small amounts, the fixture of scripts/scenario_check_test.py.

## Requirements

### Requirement: A small amount is added

An amount up to 5 SHALL be added to the count.

#### Scenario: Two is added to three
- **GIVEN** the counter:
      count 3
- **WHEN** the person sends `Add` with amount 2
- **THEN** the server SHALL send `Added`
- **AND** the counter is:
      count 5

### Requirement: A large amount is refused

An amount over 5 SHALL be refused, and the count SHALL stay as it was.

#### Scenario: Nine is refused
- **GIVEN** the counter:
      count 3
- **WHEN** the person sends `Add` with amount 9
- **THEN** the server SHALL send `AddRefused`
- **AND** the counter is:
      count 3

### Requirement: Every add is answered

The system SHALL answer every add.

#### Scenario: Add answered
- **WHEN** the person sends `Add`
- **THEN** the server SHALL send `Added` or `AddRefused`
