import LeanFM.InductiveSynth

/-! Tests of houdini? (selfhost.logic.houdini-synthesis): the counter, the mutex and the bounded
buffer of LeanFM/InductiveTacticTests.lean, proved with no candidates given, a stage counter whose goal
needs a conditional bound, a traffic light read through a nested structure and an enumeration, and a commit protocol over
any number of resource managers, whose consistency is a fact about lists read by index. Each report and
suggestion is pinned, so a candidate found differently fails the build. -/

namespace LeanFM.InductiveSynthTests
open LeanFM.Inductive

def evens : Search Nat where
  init := [0]
  actions := [("Add2", fun s => if s < 6 then [s + 2] else [])]
  key := toString

-- s ≤ 6 is not inductive alone: from 5 a step reaches 7. The parity it needs is found.
/--
info: houdini?: 5 candidates generated, 4 decidable, 3 true in every state reached at 1 samples, 3 kept by Houdini over their mutations, 2 needed; the proof keeps 2
---
info: Try this:
  [apply] houdini [fun s => s ≤ 6, fun (s : Nat) => s % 2 = 0]
-/
#guard_msgs in
theorem evens_bounded : ∀ s, evens.toSpec.Reachable s → s ≤ 6 := by
  houdini?

structure Mx where
  pc0 : Nat
  pc1 : Nat
  lock : Bool

def mutex : Search Mx where
  init := [⟨0, 0, false⟩]
  actions := [("Acquire0", fun s => if s.pc0 = 0 ∧ s.lock = false then [{ s with pc0 := 2, lock := true }] else []),
              ("Acquire1", fun s => if s.pc1 = 0 ∧ s.lock = false then [{ s with pc1 := 2, lock := true }] else []),
              ("Release0", fun s => if s.pc0 = 2 then [{ s with pc0 := 0, lock := false }] else []),
              ("Release1", fun s => if s.pc1 = 2 then [{ s with pc1 := 0, lock := false }] else [])]
  key := fun s => s!"{s.pc0},{s.pc1},{s.lock}"

-- the candidates tying each critical section to the lock, written by hand in InductiveTacticTests, found
/--
info: houdini?: 37 candidates generated, 35 decidable, 12 true in every state reached at 1 samples, 12 kept by Houdini over their mutations, 3 needed; the proof keeps 3
---
info: Try this:
  [apply] houdini [fun s => ¬(s.pc0 = 2 ∧ s.pc1 = 2), fun (s : Mx) => s.pc0 = 2 → s.lock = true, fun (s : Mx) => s.pc1 = 2 → s.lock = true]
-/
#guard_msgs in
theorem mutex_exclusive : ∀ s, mutex.toSpec.Reachable s → ¬(s.pc0 = 2 ∧ s.pc1 = 2) := by
  houdini?

def buffer (cap : Nat) : Search Nat where
  init := [0]
  actions := [("Put", fun n => if n < cap then [n + 1] else []), ("Get", fun n => if 0 < n then [n - 1] else [])]
  key := toString

-- sampled at capacities 1, 2 and 3, proved for every capacity
/--
info: houdini?: 7 candidates generated, 6 decidable, 2 true in every state reached at 3 samples, 2 kept by Houdini over their mutations, 1 needed; the proof keeps 1
---
info: Try this:
  [apply] houdini [fun s => s ≤ cap]
-/
#guard_msgs in
theorem buffer_bounded (cap : Nat) : ∀ s, (buffer cap).toSpec.Reachable s → s ≤ cap := by
  houdini?

structure Stages where
  stage : Nat
  a : Nat
  b : Nat

/-- A stage counter; `a` grows from stage 2 on, and `b` grows from `a` (with no look at the stage). -/
def stages : Search Stages where
  init := [⟨0, 0, 0⟩]
  actions := [("Next", fun s => if s.stage < 3 then [{ s with stage := s.stage + 1 }] else []),
              ("A", fun s => if 2 ≤ s.stage ∧ s.a < 2 then [{ s with a := s.a + 1 }] else []),
              ("B", fun s => if 0 < s.a ∧ s.b < 2 then [{ s with b := s.b + 1 }] else [])]
  key := fun s => s!"{s.stage},{s.a},{s.b}"

-- The goal is split at ∧, and `0 < b → 2 ≤ stage` is not inductive alone: `b` grows from `a`. The
-- fact it needs, `0 < a → 2 ≤ stage`, is a conditional bound read from the states reached.
/--
info: houdini?: 92 candidates generated, 89 decidable, 15 true in every state reached at 1 samples, 15 kept by Houdini over their mutations, 3 needed; the proof keeps 3
---
info: Try this:
  [apply] houdini [fun s => s.stage ≤ 3, fun s => 0 < s.b → 2 ≤ s.stage, fun (s : Stages) => 0 < s.a → 2 ≤ s.stage]
-/
#guard_msgs in
theorem stages_ordered : ∀ s, stages.toSpec.Reachable s → s.stage ≤ 3 ∧ (0 < s.b → 2 ≤ s.stage) := by
  houdini?

inductive Light where
  | red | green | yellow
  deriving DecidableEq, Repr, Inhabited

structure Signal where
  light : Light
  waiting : Nat

structure Junction where
  signal : Signal
  passed : Nat

/-- A traffic light: cars wait while it is red and pass while it is green, at most two. -/
def junction : Search Junction where
  init := [⟨⟨.red, 0⟩, 0⟩]
  actions := [("Arrive", fun s => if s.signal.light = .red ∧ s.signal.waiting < 2 then
                [{ s with signal := { s.signal with waiting := s.signal.waiting + 1 } }] else []),
              ("Green", fun s => if s.signal.light = .red then [{ s with signal := { s.signal with light := .green } }] else []),
              ("Pass", fun s => if s.signal.light = .green ∧ 0 < s.signal.waiting then
                [{ s with signal := { s.signal with waiting := s.signal.waiting - 1 }, passed := s.passed + 1 }] else []),
              ("Yellow", fun s => if s.signal.light = .green ∧ s.signal.waiting = 0 then
                [{ s with signal := { s.signal with light := .yellow } }] else []),
              ("Red", fun s => if s.signal.light = .yellow then [{ signal := ⟨.red, 0⟩, passed := 0 }] else [])]
  key := fun s => s!"{repr s.signal.light},{s.signal.waiting},{s.passed}"

-- A field of a nested structure is read through its path, an enumeration's values are named: no car
-- waits at a yellow light, which needs the light's other values tied to the count.
/--
info: houdini?: 68 candidates generated, 65 decidable, 8 true in every state reached at 1 samples, 8 kept by Houdini over their mutations, 6 needed; the proof keeps 6
---
info: Try this:
  [apply] houdini [fun s => s.signal.light = Light.yellow → s.signal.waiting = 0, fun s => s.passed ≤ 2, fun (s : Junction) => s.signal.waiting ≤ 2, fun (s : Junction) => s.signal.light = LeanFM.InductiveSynthTests.Light.red → s.passed = 0, fun (s : Junction) => s.signal.waiting = 2 → s.passed = 0, fun (s : Junction) => s.passed = 2 → s.signal.waiting = 0]
-/
#guard_msgs in
theorem junction_yellow : ∀ s, junction.toSpec.Reachable s →
    (s.signal.light = .yellow → s.signal.waiting = 0) ∧ s.passed ≤ 2 := by
  houdini?

structure TC where
  rm : List String

/-- Resource managers prepare; one that is prepared commits once all are prepared or committed, and one
working or prepared aborts while none has committed. -/
def commit (n : Nat) : Search TC where
  init := [⟨List.replicate n "working"⟩]
  actions :=
    [("Prepare", fun s => (List.range n).filterMap fun r =>
        if s.rm[r]! = "working" then some ⟨s.rm.set r "prepared"⟩ else none),
     ("Decide", fun s => (List.range n).flatMap fun r =>
        (if s.rm[r]! = "prepared" ∧ s.rm.all (· ∈ ["prepared", "committed"]) then [⟨s.rm.set r "committed"⟩] else []) ++
        (if s.rm[r]! ∈ ["working", "prepared"] ∧ s.rm.all (· ≠ "committed") then [⟨s.rm.set r "aborted"⟩] else []))]
  key := fun s => s!"{s.rm}"

def consistent (s : TC) : Bool := !(s.rm.any (· = "aborted") && s.rm.any (· = "committed"))

-- consistency, for any number of resource managers, read through houdini_lists
#guard_msgs (drop info) in
theorem commit_consistent (n : Nat) : ∀ s, (commit n).toSpec.Reachable s → consistent s = true := by
  houdini [fun s => consistent s = true] unfolding [consistent]

-- and found: the goal alone is inductive once lists are read by index
#guard_msgs (drop info) in
theorem commit_consistent' (n : Nat) : ∀ s, (commit n).toSpec.Reachable s → consistent s = true := by
  houdini? unfolding [consistent]

/-- info: 'LeanFM.InductiveSynthTests.commit_consistent'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms commit_consistent'

end LeanFM.InductiveSynthTests
