import TlaExamples.Paxos

/-! # Paxos: Consensus's invariant, proved

What is proved: MCConsensus.cfg's Inv (at most one value chosen, and it is one of the three values) in
every reachable state of `Paxos.consensus` (`MCConsensus_invariants`), for the config's three values.
Inv is inductive as it stands: the only action chooses a value when none is chosen yet, so no
strengthening is needed.

Not proved here: MCVoting.cfg (`votingInv`, whose VotesSafe is the heart of Paxos's safety: an
inductive proof needs Lamport's argument that a value shown safe at a ballot stays safe) and
MCPaxos.cfg (Inv1–Inv4, of which Inv4 is Voting's invariant again, through the refinement mapping). -/

namespace TlaExamples.Proofs.Paxos
open LeanFM.Inductive TlaExamples.Paxos

/-- Consensus's Inv, as the model states it. -/
def consensusInv (s : List Nat) : Bool := s.length ≤ 1 && s.all values3.contains

/-- MCConsensus.cfg: Inv in every reachable state (ISpec: every state satisfying Inv is initial). -/
theorem MCConsensus_invariants : ∀ s, consensus.toSpec.Reachable s → consensusInv s = true := by
  apply invariant
  · simp [consensus, values3, consensusInv]
  · simp only [consensus, List.mem_singleton, forall_eq]
    intro s _ t ht
    split at ht
    · simp only [values3, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨v, hv, rfl⟩ := ht
      rcases hv with rfl | rfl | rfl <;> decide
    · simp at ht

/-- info: 'TlaExamples.Proofs.Paxos.MCConsensus_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCConsensus_invariants

end TlaExamples.Proofs.Paxos
