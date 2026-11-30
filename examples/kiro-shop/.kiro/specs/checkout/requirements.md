# Requirements Document

## Introduction

Checkout for the shop of examples/sessions/PlaceOrder.leanfm, written in EARS. Some criteria hold of
the protocol; some are planted to fail, so kiro_check has something to catch.

## Requirements

### Requirement 1

**User Story:** As a client, I want every order answered, so that I am never left waiting.

#### Acceptance Criteria

1. WHEN the client sends a `CreateOrder` THE SYSTEM SHALL answer with a `Quote`
2. WHEN the client sends a `Pay` THE SYSTEM SHALL send a `Charge` to the bank

### Requirement 2

**User Story:** As a client, I want a receipt for every payment.

#### Acceptance Criteria

1. WHEN the client sends a `Pay` THE SYSTEM SHALL send a `Receipt`

### Requirement 3

**User Story:** As the shop, I never want to charge for an item that is sold out.

#### Acceptance Criteria

1. IF the shop answers `SoldOut` THEN THE SYSTEM SHALL send a `Charge` to the bank
2. IF the client asks for a `Refund` THEN THE SYSTEM SHALL send a `Receipt`
