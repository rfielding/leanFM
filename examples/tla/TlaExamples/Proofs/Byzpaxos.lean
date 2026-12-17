import TlaExamples.Byzpaxos
import LeanFM.InductiveTactic

/-! # byzpaxos: Consensus's invariants proved for any number of values

Consensus.cfg (three values): `TypeOK` (every chosen value is a value) and `Inv` (`TypeOK` and at
most one value chosen) hold in every reachable state of `consensus values`, for every `values`.
`Inv` is inductive as it stands: the one step chooses a single value, and only when none is chosen.

VoteProof.cfg is not proved here (see the report of this corpus): its `VInv2` speaks of `SafeAt`,
which the transliteration computes by a loop over ballots, and its proof needs the voting
algorithm's own argument (VoteProof.tla's TLAPS proof), not a strengthening houdini can find. -/

namespace TlaExamples.Proofs.Byzpaxos
open LeanFM.Inductive TlaExamples.Byzpaxos

#guard_msgs (drop info) in
/-- Consensus.cfg, for every number of values: `TypeOK` and `Inv` in every reachable state. -/
theorem Consensus_invariants (values : Nat) : ∀ s, (consensus values).toSpec.Reachable s →
    ∀ i ∈ consensusInvariants values, i.2 s = true := by
  have h : ∀ s, (consensus values).toSpec.Reachable s → (∀ v ∈ s.chosen, v < values) ∧ s.chosen.length ≤ 1 := by
    houdini [fun s => (∀ v ∈ s.chosen, v < values) ∧ s.chosen.length ≤ 1]
      unfolding [List.mem_map, List.mem_range, List.mem_ite_nil_right]
  intro s hs i hi
  have := h s hs
  simp only [consensusInvariants, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp_all

/-- info: 'TlaExamples.Proofs.Byzpaxos.Consensus_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Consensus_invariants

end TlaExamples.Proofs.Byzpaxos
