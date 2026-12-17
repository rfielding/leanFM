import TlaExamples.SingleLaneBridge

/-! # Single-lane bridge: Invariants, proved

What is proved: in every reachable state of `SingleLaneBridge.spec mc` (MC.cfg: cars r1, r2 going
right, l1, l2 going left, the bridge at positions 4 and 5 of 1..8) the config's INVARIANT `Invariants`
holds: no two cars share a bridge position, at most two cars are on the bridge, and they all go the same
way. The theorem is for the config's constants.

The strengthening is small: the waiting queue need not be described at all. `P` says only that a car on
the bridge shares its position with no other car, and that right-going and left-going cars are never
on it together. A car gets onto the bridge only by `EnterBridge`, which checks the bridge is empty or
that the car goes the same way into a free position; `MoveInsideBridge` checks the position is free;
`MoveOutsideBridge` never lands on the bridge. "At most two" then follows from two positions.

The how-to: with the constants fixed, the four locations are named (`s.location = [a, b, c, d]`), each
action's successor list is evaluated by `simp` to a literal location list, and what is left is linear
arithmetic for `omega` or `grind`. The waiting car's index is split into the four cars and "no such car"
(an index past the list, where `List.set` changes nothing). -/

namespace TlaExamples.Proofs.SingleLaneBridge
open LeanFM.Inductive TlaExamples.SingleLaneBridge

/-- On the bridge. -/
def onB (x : Nat) : Prop := x = 4 ∨ x = 5

/-- Cars 0 and 1 go right, 2 and 3 left; the bridge is positions 4 and 5. -/
def P (a b c d : Nat) : Prop :=
  (onB a → a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (onB b → b ≠ c ∧ b ≠ d) ∧ (onB c → c ≠ d) ∧
  ¬((onB a ∨ onB b) ∧ (onB c ∨ onB d))

def Inv (s : St) : Prop := ∃ a b c d, s.location = [a, b, c, d] ∧ P a b c d

theorem inv_reachable : ∀ s, (spec mc).toSpec.Reachable s → Inv s := by
  apply invariant
  · simp only [spec, List.mem_singleton, forall_eq]
    exact ⟨8, 8, 1, 1, rfl, by simp [P, onB]⟩
  · simp only [spec, mc, Consts.cars, Consts.isRight, Consts.endBridge, Consts.startBridge, List.mem_cons, List.flatMap,
      List.range, List.range.loop, List.map, List.flatten, List.append, forall_eq_or_imp, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rintro ⟨l, w⟩ ⟨a, b, c, d, hl, hP⟩ t ht
      simp only at hl; subst hl
      simp only [P, onB] at hP
    · cases w with
      | nil => simp at ht
      | cons h rest =>
        rcases (by omega : 4 ≤ h ∨ h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with hh | rfl | rfl | rfl | rfl
        · have hs : ∀ v, [a, b, c, d].set h v = [a, b, c, d] := fun v => List.set_eq_of_length_le (by simp; omega)
          simp only [hs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ht
          rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨a, b, c, d, rfl, hP⟩
        all_goals
          simp [loc] at ht
          rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> refine ⟨_, _, _, _, rfl, ?_⟩ <;> simp only [P, onB] <;>
            grind
    all_goals
      simp [loc] at ht
      split at ht <;> simp at ht <;> obtain ⟨hg, rfl⟩ := ht <;> simp [Inv, P, onB] <;>
        exact ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, by omega⟩

/-- MC.cfg: the INVARIANT Invariants in every reachable state (the config's constants). -/
theorem MC_invariants : ∀ s, (spec mc).toSpec.Reachable s → ∀ q ∈ invariants mc, q.2 s = true := by
  intro s hs
  obtain ⟨a, b, c, d, hl, hP⟩ := inv_reachable s hs
  simp only [invariants, mc, Consts.cars, Consts.isRight, loc, hl, List.mem_singleton, forall_eq]
  simp only [P, onB] at hP
  simp only [show List.range (2 + 2) = [0, 1, 2, 3] from rfl, List.all_cons, List.all_nil,
    List.filter_cons, List.filter_nil, List.getD_eq_getElem?_getD]
  by_cases ha : a = 4 ∨ a = 5 <;> by_cases hb : b = 4 ∨ b = 5 <;> by_cases hc : c = 4 ∨ c = 5 <;>
    by_cases hd : d = 4 ∨ d = 5 <;> simp [ha, hb, hc, hd, Consts.isRight] at hP ⊢ <;> omega

/-- info: 'TlaExamples.Proofs.SingleLaneBridge.MC_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MC_invariants

end TlaExamples.Proofs.SingleLaneBridge
