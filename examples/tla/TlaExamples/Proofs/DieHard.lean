import TlaExamples.DieHard
import LeanFM.InductiveTactic

/-! # DieHard: the jugs never overflow

The one TLC model (`DieHard.cfg`) is a counterexample by design: TLC breaks `NotSolved` (the big jug
holding 4 gallons) to print the puzzle's solution, so it has no theorem. Its other INVARIANT,
`TypeOK`, does hold, and is proved here for every reachable state: the small jug holds at most 3
gallons and the big one at most 5.

`TypeOK` is inductive on its own: filling sets a jug to its capacity, emptying to 0, and pouring
moves `min (big + small) cap` into the receiving jug, which is at most its capacity, while the
giving jug only loses water (natural subtraction never goes below 0). No strengthening is needed;
`houdini` closes each action with `omega`. The constants are TLA+ literals (3 and 5), so the
statement is the config's. -/

namespace TlaExamples.Proofs.DieHard
open LeanFM.Inductive TlaExamples.DieHard

/-- info: houdini: kept [fun s => s.small ≤ 3 ∧ s.big ≤ 5] -/
#guard_msgs in
/-- `TypeOK` of `DieHard.cfg` in every reachable state (the config's `NotSolved` is broken, by design). -/
theorem DieHard_TypeOK : ∀ s, spec.toSpec.Reachable s → decide (s.small ≤ 3 ∧ s.big ≤ 5) = true := by
  houdini [fun s => s.small ≤ 3 ∧ s.big ≤ 5] unfolding [spec]

/-- info: 'TlaExamples.Proofs.DieHard.DieHard_TypeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DieHard_TypeOK

end TlaExamples.Proofs.DieHard
