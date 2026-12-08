import LeanFM.Session.Handler

/-! # A counter's handler, for scripts/scenario_check_test.py

Clause `selfhost.requirements.openspec.handler-scenarios`. `onAdd` handles `Add`: an amount up to 5
is added and the watcher told the new count, anything more is refused, changes nothing and tells
no one. It is written with LeanFM's handler library (clause `selfhost.session.handler-library`). `scenarioState` and `scenarioShow` are the
two functions the scenario check finds in the handler's namespace: a state is written
`count N` after a colon. -/

namespace Counter
open LeanFM.Session

structure AddIn where
  amount : Nat

inductive Reply where
  | added
  | refused

/-- What the watcher is told: `Changed`. -/
inductive Note where
  | changed (count : Nat)

/-- Adding is enabled for an amount up to 5. -/
def add : Action Nat AddIn Reply := fun n m => do
  guard (m.amount ≤ 5)
  pure (n + m.amount, .added)

def onAdd : Nat → AddIn → Nat × Reply × List Note :=
  handler (add.sending fun _ _ n' => [.changed n']) (quietly fun _ _ => .refused)

def scenarioState (text : String) : Option Nat :=
  match ((":".intercalate ((text.splitOn ":").drop 1)).splitOn " ").filter (!·.isEmpty) with
  | ["count", v] => v.toNat?
  | _ => none

def scenarioShow (n : Nat) : List String := [s!"count {n}"]

end Counter
