import LeanFM.Ears

/-! Tests for selfhost.requirements.kiro (decision requirements-kiro): Kiro's requirements and tasks read
as written; each EARS pattern recognized; criteria translated by pattern and backquoted names alone. -/
namespace LeanFM.EarsTests
open LeanFM.Ears

def reqs := "# Requirements Document\n\n## Requirements\n\n### Requirement 1\n\n**User Story:** As a client.\n\n#### Acceptance Criteria\n\n1. WHEN the client sends a `Pay` THE SYSTEM SHALL send a `Receipt`\n2. IF a `Forged` call arrives THEN THE SYSTEM SHALL send a `Reject`\n\n### Requirement 2: Steady\n\n#### Acceptance Criteria\n\n1. WHILE the shop is open THE SYSTEM SHALL answer\n2. THE SYSTEM SHALL log every `Pay`\n"
#guard (requirementsOf reqs).map (·.number) == ["1", "2"]
#guard (requirementsOf reqs).flatMap (·.criteria.map (·.id)) == ["1.1", "1.2", "2.1", "2.2"]
#guard (requirementsOf reqs)[1]!.title == "Steady"
-- the patterns, case-insensitive, with an optional THEN in the event form
#guard (classify "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt`").1 == .event
#guard (classify "when a `Pay` arrives then the system shall send a `Receipt`").1 == .event
#guard (classify "IF a `Forged` call arrives THEN THE SYSTEM SHALL send a `Reject`").1 == .unwanted
#guard (classify "WHILE open THE SYSTEM SHALL answer").1 == .state
#guard (classify "WHERE refunds are enabled THE SYSTEM SHALL refund").1 == .optional
#guard (classify "THE SYSTEM SHALL log").1 == .ubiquitous
#guard (classify "Payments are logged").1 == .none_
-- a feature is strong implication, a guarantee weak, by pattern alone
def msgs := ["Pay", "Receipt", "Forged", "Reject"]
#guard (translate msgs { id := "1.1", text := "WHEN the client sends a `Pay` THE SYSTEM SHALL send a `Receipt`" }).formula == some "(leadsTo (on Pay) (on Receipt))"
#guard (translate msgs { id := "1.2", text := "IF a `Forged` call arrives THEN THE SYSTEM SHALL send a `Reject`" }).formula == some "(weaklyImplies (on Forged) (inevitably (on Reject)))"
-- everything else is sorry, saying why
#guard (translate msgs { id := "2.1", text := "WHILE the shop is open THE SYSTEM SHALL answer" }).why == "LeanFM does not translate the state-driven pattern yet"
#guard (translate msgs { id := "x", text := "Payments are logged" }).why == "it follows no EARS pattern"
#guard (translate msgs { id := "x", text := "WHEN the shop opens THE SYSTEM SHALL send a `Receipt`" }).why == "its trigger names no message of the protocol"
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` and a `Reject`" }).why == "its response names two messages"
-- a backquoted name that is no message is reported, never silently sorry
#guard (translate msgs { id := "x", text := "WHEN a `Refund` arrives THE SYSTEM SHALL send a `Receipt`" }).unknown == ["Refund"]
-- tasks and the criteria their _Requirements_ lines name
#guard tasksOf "- [x] 1. Pay\n  - _Requirements: 1.1, 2.3_\n- [ ] 2. Later\n  - _Requirements: 3.1_" ==
  [{ text := "1. Pay", done := true, refs := ["1.1", "2.3"] }, { text := "2. Later", done := false, refs := ["3.1"] }]

-- OpenSpec scenarios: step words with or without **, AND continuing, NOT making a guarantee
#guard (stepsOf ["**GIVEN** stock", "**WHEN** a `Pay` arrives", "AND it is valid", "- THEN a `Receipt` is sent"]).map (·.1) == ["GIVEN", "WHEN", "WHEN", "THEN"]
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN the shop sends a `Receipt`"]).formula == some "(leadsTo (on Pay) (on Receipt))"
#guard (translateScenario msgs ["**WHEN** a `Forged` call arrives", "**THEN** the shop does NOT send a `Receipt`"]).formula == some "(weaklyImplies (on Forged) (never (on Receipt)))"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is never sent"]).pattern == .unwanted
#guard (translateScenario msgs ["GIVEN a `Pay` was made", "WHEN a `Forged` arrives", "THEN a `Reject` is sent"]).why == "a GIVEN naming a message is not translated yet"
#guard (translateScenario msgs ["THEN a `Receipt` is sent"]).why == "it has no WHEN step"
#guard (translateScenario msgs ["WHEN the customer orders", "THEN a `Receipt` is sent"]).why == "its WHEN names no message of the protocol"
#guard (translateScenario msgs ["WHEN a `Refund` arrives", "THEN a `Receipt` is sent"]).unknown == ["Refund"]
-- NOTHING and NOTE are not NOT
#guard !(forbids "the shop sends a NOTE") && forbids "the shop does not answer" && !(forbids "nothing else")

end LeanFM.EarsTests
