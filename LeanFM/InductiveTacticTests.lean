import LeanFM.InductiveTactic

/-! Tests of the houdini tactic (selfhost.logic.houdini-tactic): a counter, a mutex and a bounded
buffer. Each report is pinned, so a candidate kept or dropped differently fails the build. -/

namespace LeanFM.InductiveTacticTests
open LeanFM.Inductive

def evens : Search Nat where
  init := [0]
  actions := [("Add2", fun s => if s < 6 then [s + 2] else [])]
  key := toString

-- s < 6 is false of no state before 6 is reached, and is not inductive (4 steps to 6): dropped
/--
info: houdini: kept [fun s => s % 2 = 0, fun s => s ≤ 6]
dropped fun s => s < 6: 1 of 2 goals proved; open:
  x✝ : Nat
  a✝¹ : x✝ % 2 = 0 ∧ x✝ ≤ 6 ∧ x✝ < 6
  y✝ : Nat
  a✝ : y✝ ∈ if x✝ < 6 then [x✝ + 2] else []
  ⊢ y✝ < 6
-/
#guard_msgs in
theorem evens_even : ∀ s, evens.toSpec.Reachable s → s % 2 = 0 := by
  houdini [fun s => s % 2 = 0, fun s => s ≤ 6, fun s => s < 6]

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

-- with the candidates tying each critical section to the lock, mutual exclusion is proved
#guard_msgs (drop info) in
theorem mutex_exclusive : ∀ s, mutex.toSpec.Reachable s → ¬(s.pc0 = 2 ∧ s.pc1 = 2) := by
  houdini [fun s => ¬(s.pc0 = 2 ∧ s.pc1 = 2), fun s => s.pc0 = 2 → s.lock = true,
    fun s => s.pc1 = 2 → s.lock = true, fun s => s.lock = false]

-- alone, mutual exclusion is not inductive: the tactic fails; with the lock candidates it succeeds
#guard_msgs (drop info) in
example : ∀ s, mutex.toSpec.Reachable s → ¬(s.pc0 = 2 ∧ s.pc1 = 2) := by
  fail_if_success houdini [fun s => ¬(s.pc0 = 2 ∧ s.pc1 = 2)]
  houdini [fun s => ¬(s.pc0 = 2 ∧ s.pc1 = 2), fun s => s.pc0 = 2 → s.lock = true,
    fun s => s.pc1 = 2 → s.lock = true]

def buffer (cap : Nat) : Search Nat where
  init := [0]
  actions := [("Put", fun n => if n < cap then [n + 1] else []), ("Get", fun n => if 0 < n then [n - 1] else [])]
  key := toString

-- a bounded buffer of any capacity never holds more than it
/-- info: houdini: kept [fun s => s ≤ cap] -/
#guard_msgs in
theorem buffer_bounded (cap : Nat) : ∀ s, (buffer cap).toSpec.Reachable s → s ≤ cap := by
  houdini [fun s => s ≤ cap]

-- one named candidate kept: its invariant is already in the goal's form, with nothing to beta-reduce
def withinCap (cap s : Nat) : Prop := s ≤ cap

/-- info: houdini: kept [withinCap cap] -/
#guard_msgs in
theorem buffer_within (cap : Nat) : ∀ s, (buffer cap).toSpec.Reachable s → withinCap cap s := by
  houdini [withinCap cap] unfolding [withinCap]

-- no sorry and no axiom of the tactic's own: only Lean's standard ones
/-- info: 'LeanFM.InductiveTacticTests.evens_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evens_even
/-- info: 'LeanFM.InductiveTacticTests.mutex_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex_exclusive

end LeanFM.InductiveTacticTests
