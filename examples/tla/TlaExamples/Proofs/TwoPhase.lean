import TlaExamples.TwoPhase
import LeanFM.InductiveTactic

/-! # TwoPhase: the invariant proved

`Inv` (producer and consumer counters are each 0 or 1) holds in every reachable state of `spec`,
the search of MCTwoPhase.cfg. The constants are fixed by MCTwoPhase.tla (XInit and XAct), so the
theorem is for that model. No strengthening is needed: each step sets a counter to a value mod 2,
which is at most 1, so `Inv` is inductive by itself. -/

namespace TlaExamples.Proofs.TwoPhase
open LeanFM.Inductive TlaExamples.TwoPhase

#guard_msgs (drop info) in
/-- MCTwoPhase.cfg: `Inv` in every reachable state. -/
theorem MCTwoPhase_invariants : ∀ s, spec.toSpec.Reachable s → decide (s.p ≤ 1 ∧ s.c ≤ 1) = true := by
  houdini [fun s => s.p ≤ 1 ∧ s.c ≤ 1]

/-- info: 'TlaExamples.Proofs.TwoPhase.MCTwoPhase_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCTwoPhase_invariants

end TlaExamples.Proofs.TwoPhase
