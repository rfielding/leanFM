# quorum-write Specification

## Purpose

A browser's write through the web tier to three key-value replicas, acknowledged after a quorum has
durably accepted it. Restated from spec/PaxosKV.leanfm's requirements over QuorumWrite; the protocol
itself is the LeanFM layer and is not repeated here.

## Requirements

### Requirement: No success before a durable acceptance

The system SHALL NOT report a write's result before a replica has durably accepted it.

#### Scenario: Result after acceptance
- **WHEN** the web tier sends a `PutResult`
- **THEN** a replica SHALL already have sent a `DurableAccepted`

### Requirement: Every write is answered

The system SHALL answer every write.

#### Scenario: Write answered
- **WHEN** the browser sends a `PutRequest`
- **THEN** the web tier SHALL send a `PutResponse`

### Requirement: A late acceptance may arrive after the answer

The system MAY receive a replica's acceptance after the browser has been answered.

#### Scenario: Late acceptance
- **WHEN** the web tier has sent a `PutResponse`
- **THEN** a late `DurableAccepted` MAY still arrive

### Requirement: A write never ends before its answer

The system SHALL NOT let a write's conversation end before the browser is answered.

#### Scenario: Unanswered write
- **WHEN** the browser sends a `PutRequest`
- **THEN** the web tier SHALL send a `PutResponse` before the conversation ends

### Requirement: Last committed slot wins

The system SHALL keep the value of the last committed slot when replicas disagree.

#### Scenario: Disagreeing replicas
- **WHEN** two replicas hold different values for one key
- **THEN** the system SHALL keep the value of the last committed slot

### Requirement: An acknowledged write survives a total shutdown

The system SHALL keep every write it acknowledged across a shutdown of every replica.

#### Scenario: Total shutdown
- **WHEN** every replica shuts down after a write was acknowledged
- **THEN** the system SHALL still hold the write when they restart

### Requirement: A write is answered under message loss and reordering

The system SHALL answer a write when replica messages are lost or reordered.

#### Scenario: Lossy network
- **WHEN** replica messages are lost or reordered
- **THEN** the system SHALL still answer the browser
