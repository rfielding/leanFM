/-! # A counter's handler, for scripts/scenario_check_test.py

Clause `selfhost.requirements.openspec.handler-scenarios`. `onAdd` handles `Add`: an amount up to 5
is added, anything more is refused and changes nothing. `scenarioState` and `scenarioShow` are the
two functions the scenario check finds in the handler's namespace: a state is written
`count N` after a colon. -/

namespace Counter

structure AddIn where
  amount : Nat

inductive Reply where
  | added
  | refused

def onAdd (n : Nat) (m : AddIn) : Nat × Reply :=
  if m.amount ≤ 5 then (n + m.amount, .added) else (n, .refused)

def scenarioState (text : String) : Option Nat :=
  match ((":".intercalate ((text.splitOn ":").drop 1)).splitOn " ").filter (!·.isEmpty) with
  | ["count", v] => v.toNat?
  | _ => none

def scenarioShow (n : Nat) : List String := [s!"count {n}"]

end Counter
