import TlaExamples.Barriers
import LeanFM.InductiveTactic

/-! # barriers: Barrier's type invariant proved

Barrier.cfg (`N = 6`): `TypeOK` (one location per process) holds in every reachable state of
`barrier`. It is inductive as it stands: `b0` sets one entry of the list, which keeps its length,
and `b1` resets it to `N` entries. The proof reads `N` only through `procs`, so it is the same for
any `N`. -/

namespace TlaExamples.Proofs.Barriers
open LeanFM.Inductive TlaExamples.Barriers

#guard_msgs (drop info) in
/-- Barrier.cfg: `TypeOK` in every reachable state. -/
theorem Barrier_invariants : ∀ pc, barrier.toSpec.Reachable pc → (pc.length == n) = true := by
  houdini [fun pc => pc.length = n]
    unfolding [procs, List.mem_filterMap, List.mem_range, List.mem_ite_nil_right,
      Option.ite_none_right_eq_some, List.length_set, List.length_map, List.length_range]

/-- info: 'TlaExamples.Proofs.Barriers.Barrier_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Barrier_invariants

end TlaExamples.Proofs.Barriers
