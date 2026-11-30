# Requirements Document

## Introduction

Stock and payment over PlaceOrder (examples/sessions/PlaceOrder.leanfm), judged as a game with the
Shop as the system: the Shop chooses between a quote and sold out; the Client and the Bank are the
environment. Two criteria conflict, and one is defeated by the Bank.

## Requirements

### Requirement 1

**User Story:** As a customer, I want an answer I can act on.

#### Acceptance Criteria

1. WHEN the customer sends a `CreateOrder` THE SYSTEM SHALL send a `Quote`
2. WHEN the customer sends a `CreateOrder` THE SYSTEM SHALL send a `SoldOut`

### Requirement 2

**User Story:** As a customer, I want my payment handled.

#### Acceptance Criteria

1. WHEN the customer sends a `Pay` THE SYSTEM SHALL send a `Receipt`
2. WHEN the customer sends a `Pay` THE SYSTEM SHALL send the bank a `Charge`
