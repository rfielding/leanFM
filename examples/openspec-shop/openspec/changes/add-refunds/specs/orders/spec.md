# Delta for Orders

## ADDED Requirements

### Requirement: Place an order
The shop SHALL accept a refund request after payment.

#### Scenario: Refund
- WHEN a paid customer asks for a refund
- THEN the shop refunds the payment

## MODIFIED Requirements

### Requirement: Ship orders
The shop SHALL ship within two days.

#### Scenario: Shipping
- WHEN an order is paid
- THEN it ships within two days
