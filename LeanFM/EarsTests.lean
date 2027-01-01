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
-- a response of several parts is their conjunction, each part read alone (selfhost.requirements.ears.shapes)
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` and a `Reject`" }).formula ==
  some "(and (leadsTo (on Pay) (on Receipt)) (leadsTo (on Pay) (on Reject)))"
#guard (translate msgs { id := "x", text := "WHEN `Pay` is sent THE SYSTEM SHALL send `Receipt`, and SHALL NOT send `Reject`" }).formula ==
  some "(and (leadsTo (on Pay) (on Receipt)) (weaklyImplies (on Pay) (never (on Reject))))"
#guard (translate msgs { id := "x", text := "IF `Pay` is sent THEN THE SYSTEM SHALL send `Receipt`, and SHALL send `Reject`" }).formula ==
  some "(and (weaklyImplies (on Pay) (inevitably (on Receipt))) (weaklyImplies (on Pay) (inevitably (on Reject))))"
-- a possibility and an obligation together stay sorry
#guard (translate msgs { id := "x", text := "WHEN `Pay` is sent THE SYSTEM SHALL send `Receipt`, and MAY send `Reject`" }).why ==
  "its response mixes a possibility with an obligation, which LeanFM does not translate yet"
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
-- a GIVEN giving a state after a colon: the reply is a possibility over the protocol, the handler decides which
#guard (translateScenario msgs ["GIVEN the position: player 0 to move ... .1. ...", "WHEN a `Forged` arrives", "THEN the server SHALL send `Reject`", "AND the position is: player 0 to move"]).formula == some "(possibly (and (on Forged) (possibly (on Reject))))"
-- a GIVEN without a colon, or with none at all, leaves SHALL as written
#guard (translateScenario msgs ["GIVEN the shop is open", "WHEN a `Forged` arrives", "THEN the server SHALL send `Reject`"]).formula == some "(leadsTo (on Forged) (on Reject))"
-- a scenario's THEN steps, each naming a message, are the parts of one response
def ms4 := ["Pay", "Receipt", "Notice", "Alarm"]
#guard (translateScenario ms4 ["WHEN a `Pay` arrives", "THEN the shop SHALL send `Receipt`", "AND the shop SHALL send `Notice` to the watchers"]).formula ==
  some "(and (leadsTo (on Pay) (on Receipt)) (leadsTo (on Pay) (on Notice)))"
-- under a state, one run the protocol allows: the messages sent in the order written, the forbidden one never after them
def stated := ["GIVEN the account: balance 3", "WHEN a `Pay` arrives", "THEN the shop SHALL send `Receipt`",
  "AND the shop SHALL send `Notice` to the watchers", "AND the shop SHALL NOT send `Alarm`", "AND the account is: balance 1"]
#guard (translateScenario ms4 stated).formula ==
  some "(possibly (and (on Pay) (possibly (and (on Receipt) (possibly (and (on Notice) (never (on Alarm))))))))"
-- the EARS written for it reads back as the same formula
#guard let tr := translateScenario ms4 stated
  earsOf "s" tr == "WHEN `Pay` is sent THE SYSTEM SHALL be able to send `Receipt`, and SHALL be able to send `Notice`, and SHALL be able to not send `Alarm`" &&
  (translate ms4 { id := "s", text := earsOf "s" tr }).formula == tr.formula
#guard let tr := translateScenario ms4 ["WHEN a `Pay` arrives", "THEN the shop SHALL send `Receipt`", "AND the shop SHALL NOT send `Alarm`"]
  (translate ms4 { id := "s", text := earsOf "s" tr }).formula == tr.formula
-- only forbidding under a state stays sorry
#guard (translateScenario ms4 ["GIVEN the account: balance 3", "WHEN a `Pay` arrives", "THEN the shop SHALL NOT send `Alarm`",
  "AND the shop SHALL NOT send `Notice`"]).why == "its THEN only forbids messages under a possibility, which LeanFM does not translate yet"
#guard (translateScenario msgs ["GIVEN a `Pay` was made", "WHEN a `Forged` arrives", "THEN a `Reject` is sent"]).why == "a GIVEN naming a message is not translated yet"
#guard (translateScenario msgs ["THEN a `Receipt` is sent"]).why == "it has no WHEN step"
#guard (translateScenario msgs ["WHEN the customer orders", "THEN a `Receipt` is sent"]).why == "its WHEN names no message of the protocol"
#guard (translateScenario msgs ["WHEN a `Refund` arrives", "THEN a `Receipt` is sent"]).unknown == ["Refund"]
-- NOTHING and NOTE are not NOT
#guard !(forbids "the shop sends a NOTE") && forbids "the shop does not answer" && !(forbids "nothing else")

-- a deadline (within N unit) is kept apart, the response decided by CTL (selfhost.requirements.ears.deadlines)
#guard let tr := translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` within 2 seconds" }
  tr.formula == some "(leadsTo (on Pay) (on Receipt))" && tr.deadline == "2 seconds"
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` within 500ms" }).deadline == "500ms"
-- a deadline on a prohibition or an order is no deadline: sorry, saying so
#guard ((translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL NOT send a `Reject` within 2 seconds" }).why.splitOn "fits only a response that must come").length > 1
-- any other time bound or a count stays sorry: decided without it, a proof would claim more than was checked
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent after 30 s"]).why == "it states a time bound (30 s), which LeanFM does not translate yet"
#guard (translate msgs { id := "x", text := "IF a `Forged` call arrives 3 times THEN THE SYSTEM SHALL send a `Reject`" }).why == "it states a count (3 times), which LeanFM does not translate yet"
#guard let tr := translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent within 1.5 s"]
  tr.formula == some "(leadsTo (on Pay) (on Receipt))" && tr.deadline == "1.5 s"
-- written as EARS, the deadline is kept and read back
#guard let tr := translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent within 1.5 s"]
  let back := translate msgs { id := "x", text := earsOf "x" tr }
  back.formula == tr.formula && back.deadline == "1.5 s"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent at least once"]).formula == none
-- a number that is not a bound does not count: a status code, a requirement number
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` with status 200" }).formula == some "(leadsTo (on Pay) (on Receipt))"
-- an amount is not a time bound, and no formula would carry it either (selfhost.requirements.ears.units)
#guard let tr := translate msgs { id := "x", text := "WHEN a `Pay` of 12 dollars arrives THE SYSTEM SHALL send a `Receipt`" }
  tr.formula == none && tr.why.startsWith "it states an amount (12 dollars)"

-- a criterion wrapped over lines is read whole; a blank line ends it, so a later indented line is not part of it
def wrapped := "### Requirement 1\n\n#### Acceptance Criteria\n\n1. WHEN a client sends a `Pay`\n   THE SYSTEM SHALL send a `Receipt`\n2. WHEN x THE SYSTEM SHALL y\n\n   not a continuation\n"
#guard (requirementsOf wrapped).flatMap (·.criteria.map (·.text)) == ["WHEN a client sends a `Pay` THE SYSTEM SHALL send a `Receipt`", "WHEN x THE SYSTEM SHALL y"]
#guard (translate msgs ((requirementsOf wrapped).head!.criteria.head!)).formula == some "(leadsTo (on Pay) (on Receipt))"

-- an unmatched backquote is said, not read as a criterion naming no message
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt" }).why == "it has an unmatched backquote, so a message name is cut short"
#guard (translateScenario msgs ["WHEN a `Pay arrives", "THEN a `Receipt` is sent"]).why == "it has an unmatched backquote, so a message name is cut short"

-- a negation forbids the message only in the clause that names it
#guard (translateScenario ["Call", "Reply"] ["WHEN a client sends a `Call`", "THEN the server does not crash and sends a `Reply`"]).formula == some "(leadsTo (on Call) (on Reply))"
#guard (translateScenario ["Call", "Reply"] ["WHEN a client sends a `Call`", "THEN the server stays up, but never sends a `Reply`"]).formula == some "(weaklyImplies (on Call) (never (on Reply)))"
#guard (translateScenario ["Call", "Reply"] ["WHEN a client sends a `Call`", "THEN it does NOT send a `Reply`"]).pattern == .unwanted

-- SHALL NOT, or never in the clause naming the response, is a prohibition: a guarantee that it never follows
#guard (translate msgs { id := "x", text := "WHEN a `Forged` call arrives THE SYSTEM SHALL NOT send a `Receipt`" }).formula == some "(weaklyImplies (on Forged) (never (on Receipt)))"
#guard (translate msgs { id := "x", text := "IF a `Forged` call arrives THEN THE SYSTEM SHALL never send a `Receipt`" }).formula == some "(weaklyImplies (on Forged) (never (on Receipt)))"
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL not crash, and send a `Receipt`" }).formula == some "(leadsTo (on Pay) (on Receipt))"

-- an exception or hedge stays sorry: decided without it, a disproof would be a false finding
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` unless the card is blocked" }).why == "it states an exception (unless), which LeanFM does not translate yet"
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt`, if possible" }).formula == none
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent only if the bank agrees"]).why == "it states an exception (only if), which LeanFM does not translate yet"
-- words that merely contain one are not one: EXCEPTIONAL, POSSIBLE alone
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` with exceptional care" }).formula == some "(leadsTo (on Pay) (on Receipt))"

-- a trigger that is the absence of its message stays sorry: on(T) cannot say that T did not happen
#guard (translate ["Ping", "Timeout"] { id := "x", text := "WHEN a client does NOT send a `Ping` THE SYSTEM SHALL send a `Timeout`" }).why == absentTrigger
#guard (translateScenario ["Ping", "Timeout"] ["WHEN a client never sends a `Ping`", "THEN the server sends a `Timeout`"]).why == absentTrigger
-- a negation elsewhere in the WHEN does not count
#guard (translate ["Ping", "Timeout"] { id := "x", text := "WHEN a client that is not idle sends a `Ping` THE SYSTEM SHALL send a `Timeout`" }).formula == none
#guard (translate ["Ping", "Timeout"] { id := "x", text := "WHEN a client sends a `Ping`, not a retry, THE SYSTEM SHALL send a `Timeout`" }).formula == some "(leadsTo (on Ping) (on Timeout))"

-- timing without a number is a bound too: immediately is stronger than eventually
#guard (translate msgs { id := "x", text := "WHEN a `Pay` arrives THE SYSTEM SHALL immediately send a `Receipt`" }).why == "it states a time bound (immediately), which LeanFM does not translate yet"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent before the shop closes"]).formula == none

-- OpenSpec to EARS (selfhost.requirements.openspec.ears): every scenario, written as EARS and read back,
-- gives the scenario's own formula or sorry, and keeps its number
def scenarios : List (String × List (String × List String)) :=
  [("Receipts", [("paid", ["WHEN a `Pay` arrives", "THEN the shop sends a `Receipt`"]),
                 ("forged", ["**WHEN** a `Forged` call arrives", "**THEN** the shop does NOT send a `Receipt`"])]),
   ("Hard", [("given", ["GIVEN a `Pay` was made", "WHEN a `Forged` arrives", "THEN a `Reject` is sent"]),
             ("no when", ["THEN a `Receipt` is sent"]),
             ("bounded", ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent within 2 seconds"])])]
def md := requirementsMd "shop" "test" msgs scenarios
-- a measured requirement's criteria name its claim; the others are translated as before (selfhost.requirements.openspec.measured)
#guard let m := requirementsMd "shop" "test" msgs scenarios [((scenarios.headD ("", [])).1, "(always (above total 1))")]
  (m.splitOn "is measured: (always (above total 1)) holds over measured values (check_signal)").length == ((scenarios.headD ("", [])).2.length + 1) &&
  (m.splitOn "is measured").length == ((scenarios.headD ("", [])).2.length + 1)
#guard (requirementsOf md).flatMap (·.criteria.map (·.id)) == ["1.1", "1.2", "2.1", "2.2", "2.3"]
#guard (requirementsOf md).map (·.title) == ["Receipts", "Hard"]
#guard ((requirementsOf md).flatMap (·.criteria)).map (fun c => (translate msgs c).formula) ==
  scenarios.flatMap (fun (_, scs) => scs.map fun (_, st) => (translateScenario msgs st).formula)
-- a feature is written with WHEN, a guarantee with IF, and an untranslated scenario says why, never as EARS
#guard ((requirementsOf md)[0]!.criteria.map (·.text)) ==
  ["WHEN `Pay` is sent THE SYSTEM SHALL send `Receipt`", "IF `Forged` is sent THEN THE SYSTEM SHALL NOT send `Receipt`"]
#guard ((requirementsOf md)[1]!.criteria.map (fun c => (classify c.text).1)) == [.none_, .none_, .event]
#guard ((requirementsOf md)[1]!.criteria[0]!.text.splitOn "a GIVEN naming a message is not translated yet").length > 1

-- terms (selfhost.requirements.openspec.terms): a bound phrase, without case and as whole words, names its message
def terms := [("the connection drops", "Pay"), ("reconnect", "Receipt")]
#guard bindTerms terms "WHEN The Connection Drops unexpectedly" == "WHEN The Connection Drops `Pay` unexpectedly"
#guard bindTerms terms "THEN the system SHALL NOT attempt to reconnect" == "THEN the system SHALL NOT attempt to reconnect `Receipt`"
-- never inside another word, never twice, and a step without the phrase is unchanged
#guard bindTerms terms "THEN it reconnects" == "THEN it reconnects"
#guard bindTerms terms "THEN reconnect, reconnect" == "THEN reconnect `Receipt`, reconnect"
#guard bindTerms terms "THEN reconnect `Receipt` now" == "THEN reconnect `Receipt` now"
#guard bindTerms terms "THEN nothing" == "THEN nothing"
-- bound, a prose scenario translates
#guard (translateScenario msgs (["WHEN the connection drops", "THEN the system SHALL NOT attempt to reconnect"].map (bindTerms terms))).formula ==
  some "(weaklyImplies (on Pay) (never (on Receipt)))"

-- shapes (selfhost.requirements.ears.shapes): one of several, already, next; in criteria and scenarios alike
#guard (translate msgs { id := "s", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` or a `Reject`" }).formula ==
  some "(leadsTo (on Pay) (or (on Receipt) (on Reject)))"
#guard (translate msgs { id := "s", text := "IF a `Receipt` is sent THEN THE SYSTEM SHALL have already received a `Pay`" }).formula ==
  some "(precedes (on Pay) (on Receipt))"
#guard (translate msgs { id := "s", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` next" }).formula ==
  some "(stronglyImplies (on Pay) (allNext (on Receipt)))"
#guard (translate msgs { id := "s", text := "WHEN a `Pay` arrives THE SYSTEM SHALL NOT send a `Receipt` or a `Reject`" }).formula ==
  some "(weaklyImplies (on Pay) (never (or (on Receipt) (on Reject))))"
#guard (translateScenario msgs ["WHEN a `Receipt` is sent", "THEN a `Pay` has been received before it"]).formula == some "(precedes (on Pay) (on Receipt))"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN the next message is a `Receipt` or a `Reject`"]).formula ==
  some "(stronglyImplies (on Pay) (allNext (or (on Receipt) (on Reject))))"
-- and still means both: two messages joined by and are both required, never one of them; a timing before is still a time bound
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` and a `Reject` are sent"]).formula ==
  some "(and (leadsTo (on Pay) (on Receipt)) (leadsTo (on Pay) (on Reject)))"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent before noon"]).formula == none
-- written as EARS and read back, each shape gives its scenario's formula; an order is written with IF
def shaped : List (String × List (String × List String)) :=
  [("Shapes", [("either", ["WHEN a `Pay` arrives", "THEN a `Receipt` or a `Reject` is sent"]),
               ("order", ["WHEN a `Receipt` is sent", "THEN a `Pay` has already arrived"]),
               ("next", ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent next"]),
               ("neither", ["WHEN a `Forged` arrives", "THEN neither a `Receipt` or a `Pay` is NOT sent"])])]
def shapedMd := requirementsMd "shapes" "test" msgs shaped
#guard ((requirementsOf shapedMd).flatMap (·.criteria)).map (fun c => (translate msgs c).formula) ==
  shaped.flatMap (fun (_, scs) => scs.map fun (_, st) => (translateScenario msgs st).formula)
#guard ((requirementsOf shapedMd)[0]!.criteria[1]!.text).startsWith "IF `Receipt` is sent THEN THE SYSTEM SHALL have already sent `Pay`"
#guard ((requirementsOf shapedMd)[0]!.criteria[2]!.text) == "WHEN `Pay` is sent THE SYSTEM SHALL send `Receipt` next"

-- MAY is a possibility (the protocol allows it), never an obligation; SHOULD stays sorry, saying so
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` MAY be sent"]).formula == some "(possibly (and (on Pay) (possibly (on Receipt))))"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` MAY be sent next"]).formula == some "(possibly (and (on Pay) (someNext (on Receipt))))"
#guard ((translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` should be sent"]).why.splitOn "SHOULD").length > 1
#guard (translate msgs { id := "m", text := "WHEN a `Pay` arrives THE SYSTEM SHALL be able to send a `Receipt`" }).formula == some "(possibly (and (on Pay) (possibly (on Receipt))))"
#guard let tr := translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Reject` MAY be sent next"]
  (translate msgs { id := "x", text := earsOf "x" tr }).formula == tr.formula
-- before the conversation ends: the weak liveness of an actor that may run on, never an order
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` or a `Reject` SHALL be sent before the conversation ends"]).formula ==
  some "(stronglyImplies (on Pay) (allUnless (not stop) (or (on Receipt) (on Reject))))"
#guard (translate msgs { id := "e", text := "WHEN a `Pay` arrives THE SYSTEM SHALL send a `Receipt` before it ends" }).formula ==
  some "(stronglyImplies (on Pay) (allUnless (not stop) (on Receipt)))"
#guard let tr := translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` is sent before the session ends"]
  (translate msgs { id := "x", text := earsOf "x" tr }).formula == tr.formula
-- NOT `Y` until `Z`: Y not sent unless Z comes first, in scenarios and EARS alike, and written back
#guard (translateScenario msgs ["WHEN a `Reject` is sent", "THEN the shop SHALL NOT send a `Receipt` until the next `Pay`"]).formula ==
  some "(stronglyImplies (on Reject) (allUnless (not (on Receipt)) (on Pay)))"
#guard (translate msgs { id := "u", text := "WHEN a `Reject` is sent THE SYSTEM SHALL NOT send a `Receipt` until a `Pay` arrives" }).formula ==
  some "(stronglyImplies (on Reject) (allUnless (not (on Receipt)) (on Pay)))"
#guard let tr := translateScenario msgs ["WHEN a `Reject` is sent", "THEN no `Receipt` is NOT sent until a `Pay`"]
  (translate msgs { id := "x", text := earsOf "x" tr }).formula == tr.formula
-- until without a negation before it is not this shape
#guard (translateScenario msgs ["WHEN a `Reject` is sent", "THEN a `Receipt` is sent until a `Pay`"]).formula != some "(stronglyImplies (on Reject) (allUnless (not (on Receipt)) (on Pay)))"
-- the conversation itself: starts, ends last, ends only after, can always end; no message, no term needed
#guard (translateScenario msgs ["WHEN the conversation starts", "THEN a `Receipt` or a `Reject` SHALL be sent"]).formula == some "(inevitably (or (on Receipt) (on Reject)))"
#guard (translateScenario msgs ["WHEN the session ends", "THEN its last message SHALL be a `Receipt`"]).formula == some "(always (implies stop (on Receipt)))"
#guard (translateScenario msgs ["WHEN it ends", "THEN a `Pay` SHALL already have been sent"]).formula == some "(precedes (on Pay) stop)"
#guard (translateScenario msgs ["WHEN the conversation is at any point", "THEN it SHALL still be able to end"]).formula == some "(always (possibly stop))"
-- a message after which the conversation ends: nothing follows it, a guarantee, written as EARS IF
#guard (translateScenario msgs ["WHEN the server sends `Reject`", "THEN the person's part of the conversation SHALL end"]).formula == some "(always (implies (on Reject) stop))"
#guard (translateScenario msgs ["WHEN the server sends `Reject`", "THEN the conversation SHALL end"]).pattern == .unwanted
#guard earsOf "x" (translateScenario msgs ["WHEN the server sends `Reject`", "THEN the conversation SHALL end"]) == "IF `Reject` is sent THEN THE SYSTEM SHALL end the conversation"
#guard (translate msgs { id := "1", text := "IF `Reject` is sent THEN THE SYSTEM SHALL end the conversation" }).formula == some "(always (implies (on Reject) stop))"
-- negative: a THEN naming a message is not an ending, and one that says NOT is not either
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN a `Receipt` SHALL be sent before it ends"]).formula != some "(always (implies (on Pay) stop))"
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN the conversation SHALL NOT end"]).formula == none
#guard [["WHEN the conversation starts", "THEN a `Receipt` SHALL be sent"], ["WHEN it ends", "THEN the last message SHALL be `Pay`"],
        ["WHEN it ends", "THEN a `Pay` SHALL already have been sent"], ["WHEN anywhere", "THEN it SHALL be able to end"]].all fun st =>
  let tr := translateScenario msgs st
  tr.formula.isSome && (translate msgs { id := "x", text := earsOf "x" tr }).formula == tr.formula
-- a trigger naming a message is never read as the conversation's
#guard (translateScenario msgs ["WHEN a `Pay` starts", "THEN a `Receipt` SHALL be sent"]).formula == some "(leadsTo (on Pay) (on Receipt))"
-- abilities (selfhost.logic.atl): a role that can ensure or prevent its messages, a feature (strong)
#guard (translate msgs { id := "a", text := "WHEN a `Pay` arrives THE `Shop` SHALL be able to ensure a `Receipt`" }).formula ==
  some "(stronglyImplies (on Pay) (can (Shop) (eventually (on Receipt))))"
#guard (translate msgs { id := "a", text := "WHEN a `Pay` arrives THE Bank SHALL be able to prevent a `Receipt`" }).formula ==
  some "(stronglyImplies (on Pay) (can (Bank) (never (on Receipt))))"
#guard (translate msgs { id := "a", text := "WHEN a `Pay` arrives THE `Shop` SHALL be able to ensure a `Receipt`" }).unknown == []
#guard (translateScenario msgs ["WHEN a `Pay` arrives", "THEN the Shop can ensure a `Receipt`"]).formula ==
  some "(stronglyImplies (on Pay) (can (Shop) (eventually (on Receipt))))"
-- a negated ability is sorry, never read as its opposite
#guard (translate msgs { id := "a", text := "WHEN a `Pay` arrives THE `Shop` SHALL NOT be able to ensure a `Receipt`" }).formula == none
-- and the EARS written back reads back to the same formula
#guard let tr := translate msgs { id := "a", text := "WHEN a `Pay` arrives THE `Shop` SHALL be able to prevent a `Receipt`" }
  (translate msgs { id := "a", text := earsOf "a" tr }).formula == tr.formula
end LeanFM.EarsTests
