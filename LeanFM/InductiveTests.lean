import LeanFM.Inductive

/-! Tests of LeanFM.Inductive (selfhost.logic.search-to-proof) on a counter that steps by one or
two, modulo 6. -/

namespace LeanFM.InductiveTests
open LeanFM.Inductive

def counter : Search Nat where
  init := [0]
  actions := [("Inc", fun s => [(s + 1) % 6]), ("Skip", fun s => if s % 2 == 0 then [(s + 2) % 6] else [])]
  key := toString

-- search lists each state once and counts every transition
#guard (explore counter []).states == 6
#guard (explore counter []).transitions == 9
#guard !(explore counter []).limited
-- the first state breaking a property comes with the shortest run to it: 0 -Skip-> 2 -Skip-> 4
#guard ((explore counter [("BelowFour", fun s => decide (s < 4))]).violation.map fun (n, run) =>
  (n, run.map (·.action), run.map (·.state))) == some ("BelowFour", ["Init", "Skip", "Skip"], [0, 2, 4])
-- the limit stops search and says so
#guard (explore counter [] (limit := 3)).limited

-- Houdini: a candidate false in a reached state is dropped as such; one true in every reached
-- state but broken by a step from an unreached state of the domain is dropped with its CTI
def evens : Search Nat where
  init := [0]
  actions := [("Add2", fun s => if s < 6 then [s + 2] else [])]
  key := toString

def verdicts := houdini evens (explore evens []).reached ((List.range 9).toArray)
  [("Even", fun s => s % 2 == 0), ("BelowSix", fun s => decide (s < 6)), ("AtMostEight", fun s => decide (s ≤ 8))]

#guard verdicts.1 == ["Even", "AtMostEight"]
#guard verdicts.2.map Dropped.name == ["BelowSix"]
#guard match verdicts.2 with | [.unreached _ 6] => true | _ => false

def withoutEven := houdini evens (explore evens []).reached ((List.range 9).toArray)
  [("AtMostSix", fun s => decide (s ≤ 6))]

-- 5 is unreached, AtMostSix holds there, and Add2 takes it to 7
#guard match withoutEven.2 with | [.cti "AtMostSix" 5 "Add2" 7 false] => true | _ => false

-- the theorem: an invariant kept by every action holds in every reachable state
example : ∀ s, evens.toSpec.Reachable s → s % 2 = 0 :=
  invariant evens _ (by simp [evens]) (by
    intro a ha s hs t ht
    simp [evens] at ha; subst ha
    simp only at ht
    split at ht <;> simp at ht; omega)

end LeanFM.InductiveTests
