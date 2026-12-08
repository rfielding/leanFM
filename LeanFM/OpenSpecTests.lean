import LeanFM.OpenSpec

/-! Tests for selfhost.requirements.openspec (decision requirements-openspec): OpenSpec's Markdown read
as written, and every finding decided from the files alone. -/
namespace LeanFM.OpenSpecTests
open LeanFM.OpenSpec

def spec := "# Orders Specification\n\n## Requirements\n\n### Requirement: Place an order\nThe shop SHALL answer every order.\n\n#### Scenario: In stock\n- GIVEN the item is in stock\n- WHEN the customer orders\n- THEN the shop quotes\n\n### Requirement: Refund window\nRefunds are accepted within thirty days.\n"

-- requirements, their text and their scenarios' steps, as written
#guard (requirementsOf "orders" spec).map (·.name) == ["Place an order", "Refund window"]
#guard (requirementsOf "orders" spec).head!.text == "The shop SHALL answer every order."
#guard (requirementsOf "orders" spec).head!.scenarios == [("In stock", ["GIVEN the item is in stock", "WHEN the customer orders", "THEN the shop quotes"])]
-- delta specs by section, and tasks by their boxes
def delta := "# Delta for Orders\n\n## ADDED Requirements\n\n### Requirement: Refunds\nThe shop SHALL refund.\n\n#### Scenario: R\n- WHEN asked\n- THEN refunds\n\n## MODIFIED Requirements\n\n### Requirement: Place an order\nThe shop MUST answer.\n\n## REMOVED Requirements\n\n### Requirement: Old checkout\n"
#guard let d := deltaOf "orders" delta; d.added.map (·.name) == ["Refunds"] && d.modified.map (·.name) == ["Place an order"] && d.removed == ["Old checkout"]
#guard tasksOf "- [x] Do `A`\n- [ ] Do B\nnot a task\n- [X] Do C" == [{ text := "Do `A`", done := true }, { text := "Do B", done := false }, { text := "Do C", done := true }]
#guard quotedNames "Fix `Place an order` and `Refunds`" == ["Place an order", "Refunds"]

def main := requirementsOf "orders" spec
def none_ : String → Option String := fun _ => none
def has (fs : List String) (part : String) : Bool := fs.any fun f => (f.splitOn part).length > 1

-- a requirement with no modal word and no scenario
#guard has (findings main [] none_) "requirement Refund window says none of SHALL, MUST, SHOULD or MAY"
#guard has (findings main [] none_) "requirement Refund window has no scenario"
#guard !has (findings main [] none_) "Place an order"
-- a name given twice in one area
#guard has (findings (main ++ main.take 1) [] none_) "requirement Place an order is named twice"
-- a change modifying or removing what is not there, or adding what is
def ship : Requirement := { area := "orders", name := "Ship orders", text := "MUST", scenarios := [] }
def badDelta : Delta := { area := "orders", modified := [ship], removed := ["Gone"], added := main.take 1 }
def bad : Change := { name := "c1", deltas := [badDelta] }
#guard has (findings main [bad] none_) "change c1: modifies orders requirement Ship orders, which orders does not have"
#guard has (findings main [bad] none_) "change c1: removes orders requirement Gone, which orders does not have"
#guard has (findings main [bad] none_) "change c1: adds orders requirement Place an order, which orders already has"
-- two open changes touching one requirement collide; an archived one is not open
def other : Change := { name := "c2", deltas := [{ area := "orders", modified := main.take 1 }] }
#guard has (findings main [bad, other] none_) "changes c1 and c2 both touch orders requirement Place an order"
#guard !has (findings main [bad, { other with archived := true }] none_) "both touch"
#guard (findings main [{ bad with archived := true }] none_).all fun f => !has [f] "change c1"
-- a ticked task naming a requirement: sorry or failing is a finding, proved or tested is not,
-- and one no LeanFM requirement backs is a finding; an open task is never one
def ticked (n : String) : Change := { name := "c3", tasks := [{ text := s!"Done `{n}`", done := true }] }
#guard has (findings main [ticked "Place an order"] (fun n => if n == "Place an order" then some "sorry" else none)) "is ticked, but requirement Place an order stands sorry"
#guard has (findings main [ticked "Place an order"] (fun _ => some "failing")) "stands failing"
#guard !has (findings main [ticked "Place an order"] (fun _ => some "proved")) "ticked"
#guard !has (findings main [ticked "Place an order"] (fun _ => some "tested")) "ticked"
#guard has (findings main [ticked "Place an order"] none_) "no LeanFM requirement named Place an order backs it"
#guard !has (findings main [{ name := "c4", tasks := [{ text := "Do `Place an order`", done := false }] }] none_) "ticked"

-- a step wrapped over lines is read whole
#guard (requirementsOf "a" "### Requirement: R\nThe SHALL.\n\n#### Scenario: S\n- **WHEN** a client sends a `Call`\n  over the network\n- **THEN** the server sends\n  an `Answer`\n").map (·.scenarios) ==
  [[("S", ["**WHEN** a client sends a `Call` over the network", "**THEN** the server sends an `Answer`"])]]

-- RENAMED (selfhost.requirements.openspec): a rename's old name must exist and its new one must not; the
-- new name then exists for the same change's MODIFIED requirements
def renameMain := requirementsOf "orders" "### Requirement: Place an order\nThe shop SHALL quote.\n\n#### Scenario: S\n- WHEN x\n- THEN y\n"
def renameDelta := deltaOf "orders" "## RENAMED Requirements\n- FROM: `### Requirement: Place an order`\n- TO: `### Requirement: Submit an order`\n- FROM: `### Requirement: Ghost`\n- TO: `### Requirement: Place an order`\n\n## MODIFIED Requirements\n\n### Requirement: Submit an order\nThe shop SHALL quote.\n\n#### Scenario: S\n- WHEN x\n- THEN y\n"
#guard renameDelta.renamed == [("Place an order", "Submit an order"), ("Ghost", "Place an order")]
#guard findings renameMain [{ name := "rename", deltas := [renameDelta] }] (fun _ => none) ==
  ["change rename: renames orders requirement Ghost, which orders does not have",
   "change rename: renames orders requirement Ghost to Place an order, which orders already has"]

-- contradictions in words (selfhost.requirements.openspec.spectra): the same trigger, one forbidding what the other requires
def sync := "## Requirements\n\n### Requirement: Reconnection\nThe system SHALL reconnect.\n\n#### Scenario: Dropped\n- **WHEN** the connection drops unexpectedly\n- **THEN** the system SHALL attempt to reconnect with exponential backoff\n- **AND** the system SHALL merge any offline changes\n\n### Requirement: Presence\nThe system SHALL show who edits.\n\n#### Scenario: Leaves\n- **WHEN** the connection drops unexpectedly\n- **THEN** the system SHALL NOT show the editor as present\n"
def syncMain := requirementsOf "sync" sync
def noReconnect : Change := { name := "no-reconnect", deltas := [deltaOf "sync" "## ADDED Requirements\n\n### Requirement: No Reconnection\nThe system SHALL NOT reconnect.\n\n#### Scenario: Dropped\n- **WHEN** the connection drops, unexpectedly!\n- **THEN** the system SHALL NOT attempt to reconnect\n"] }
-- the main specs alone: a negation about something else is no contradiction
#guard contradictions syncMain [] == []
-- the change contradicts the main Reconnection: named, with the trigger and both clauses
#guard let fs := contradictions syncMain [noReconnect]
  fs.length == 1 && has fs "change no-reconnect: scenarios Reconnection / Dropped and No Reconnection / Dropped contradict" &&
  has fs "when the connection drops unexpectedly" && has fs "forbids \"the system attempt to reconnect\"" && has fs "decided from the words alone"
-- being able to send a message and being able to not send it hold together: no contradiction
def mayBoth : Change := { name := "may-both", deltas := [deltaOf "sync" "## ADDED Requirements\n\n### Requirement: Maybe\nThe system MAY reconnect.\n\n#### Scenario: Either\n- **WHEN** the connection drops unexpectedly\n- **THEN** the system SHALL be able to attempt to reconnect\n\n#### Scenario: Or not\n- **WHEN** the connection drops unexpectedly\n- **THEN** the system SHALL be able to not attempt to reconnect\n"] }
#guard contradictions [] [mayBoth] == []
-- and it is among openspec_check's findings
#guard has (findings syncMain [noReconnect] none_) "contradict: when the connection drops unexpectedly"
-- a change that modifies Reconnection away replaces it, so nothing is left to contradict
#guard contradictions syncMain [{ noReconnect with deltas := noReconnect.deltas ++ [{ area := "sync", removed := ["Reconnection"] }] }] == []
-- different triggers never contradict; an archived change is not compared
#guard contradictions syncMain [{ noReconnect with deltas := [deltaOf "sync" "## ADDED Requirements\n\n### Requirement: X\nThe system SHALL NOT.\n\n#### Scenario: S\n- WHEN the user logs out\n- THEN the system SHALL NOT attempt to reconnect\n"] }] == []
#guard contradictions syncMain [{ noReconnect with archived := true }] == []

end LeanFM.OpenSpecTests
