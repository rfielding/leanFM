# Checkout Specification

## Purpose
Placing an order, over the protocol PlaceOrder (examples/sessions/PlaceOrder.leanfm). Failures are
planted so that openspec_check has something to find.

## Requirements

### Requirement: Quote every order
The shop SHALL quote every order.

#### Scenario: Quoted
- **WHEN** the customer sends a `CreateOrder`
- **THEN** the shop answers with a `Quote`

### Requirement: Charge every payment
The shop SHALL charge the card for every payment.

#### Scenario: Charged
- **WHEN** the customer sends a `Pay`
- **THEN** the shop sends the bank a `Charge`

### Requirement: No charge when sold out
The shop MUST NOT charge for an order it could not fill.

#### Scenario: Sold out is never charged
- **WHEN** the shop answers `SoldOut`
- **THEN** the shop does NOT send a `Charge`

### Requirement: Receipts
The shop SHALL send a receipt for every payment.

#### Scenario: Paid
- **WHEN** the customer sends a `Pay`
- **THEN** the shop answers with a `Receipt`
