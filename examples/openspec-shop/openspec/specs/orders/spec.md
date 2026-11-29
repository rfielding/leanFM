# Orders Specification

## Purpose
How a customer orders from the shop.

## Requirements

### Requirement: Place an order
The shop SHALL answer every order with a quote or with sold out.

#### Scenario: In stock
- GIVEN the item is in stock
- WHEN the customer sends an order
- THEN the shop answers with a quote

#### Scenario: Sold out
- WHEN the customer orders an item that is sold out
- THEN the shop answers sold out

### Requirement: Refund window
Refunds are accepted within thirty days.
