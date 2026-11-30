## ADDED Requirements

### Requirement: Refund on decline
The shop SHALL refund a payment the bank declines.

#### Scenario: Declined
- **WHEN** the bank answers `Declined`
- **THEN** the shop sends a `Refund`

## MODIFIED Requirements

### Requirement: Receipts
The shop SHALL send a receipt once the bank has charged.

#### Scenario: Charged
- **WHEN** the bank answers `Charged`
- **THEN** the shop answers with a `Receipt`
