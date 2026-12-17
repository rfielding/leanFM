import TlaExamples.PaxosHowToWinATuringAward

namespace TlaExamples.Proofs.PaxosHowToWinATuringAward
open LeanFM.Inductive TlaExamples.PaxosHowToWinATuringAward

/-- `Inv` of `MCConsensus.cfg` (there 3 values) in every reachable state of `consensus n`, for every
number of values `n`: at most one value is chosen, and it is a value. -/
theorem MCConsensus_invariants (n : Nat) : ∀ s, (consensus n).toSpec.Reachable s → consensusInv n s = true := by
  intro s hs
  have := invariant (consensus n) (fun c => (∀ v ∈ c, v < n) ∧ c.length ≤ 1)
    (fun s hs => by simp [consensus] at hs; simp [hs])
    (fun a ha s _ t ht => by
      simp only [consensus, List.mem_singleton] at ha; subst ha
      simp only at ht; split at ht
      · simp only [List.mem_map, List.mem_range] at ht
        obtain ⟨v, hv, rfl⟩ := ht; simp [hv]
      · simp at ht) s hs
  simp only [consensusInv, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact this

/-- info: 'TlaExamples.Proofs.PaxosHowToWinATuringAward.MCConsensus_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MCConsensus_invariants

end TlaExamples.Proofs.PaxosHowToWinATuringAward
