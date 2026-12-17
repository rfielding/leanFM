import TlaExamples.MovingCatPuzzle

/-! # Moving cat puzzle: TypeOK, proved for every number of boxes

What is proved: for every number of boxes `n`, every reachable state of `MovingCatPuzzle.spec n` has
TypeOK: the cat in a box 1..n and the observed box in 2..n-1. TLC checks this for n = 6
(CatEvenBoxes.cfg) and n = 5 (CatOddBoxes.cfg); the theorem covers both and every other `n`.

No strengthening is needed: TypeOK is already inductive. The cat moves only to a neighbouring box that
exists (the action filters by `boxes`), and the observer either moves to a box inside 2..n-1 or stays
and turns round. The proof takes the action's list comprehension apart (`List.mem_flatMap`,
`List.mem_filter`), splits the two ifs (direction, and whether the next box is in range), and leaves
the arithmetic to `grind`. -/

namespace TlaExamples.Proofs.MovingCatPuzzle
open LeanFM.Inductive TlaExamples.MovingCatPuzzle

/-- CatEvenBoxes.cfg and CatOddBoxes.cfg, for every number of boxes: TypeOK in every reachable state. -/
theorem Cat_invariants (n : Nat) : ∀ s, (spec n).toSpec.Reachable s → typeOK n s = true := by
  apply invariant
  · simp only [spec, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil]
    rintro s ⟨c, ⟨c', hc, rfl⟩, o, ⟨o', ho, rfl⟩, d, hd, rfl⟩
    simp [typeOK]; omega
  · simp only [spec, List.mem_singleton, forall_eq]
    intro s h t ht
    simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
    obtain ⟨c, ⟨-, c', hc, rfl⟩, ⟨o, d⟩, ho, rfl⟩ := ht
    dsimp only
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩ <;>
      split at ho <;> split at ho <;> simp only [List.mem_singleton, Prod.mk.injEq] at ho <;> grind

/-- info: 'TlaExamples.Proofs.MovingCatPuzzle.Cat_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cat_invariants

end TlaExamples.Proofs.MovingCatPuzzle
