import spec.Voting
import LeanFM.InductiveTactic

/-! The houdini tactic on Paxos's voting, for any number of acceptors, ballots and values
(selfhost.logic.houdini-tactic). It proves one value per ballot on its own, and stops at the two
goals where every vote stays safe, which need two majorities to share an acceptor: the hand-off
spec/Voting.lean proves by hand. -/

namespace PaxosKV.VotingHoudini
open LeanFM.Inductive PaxosKV.Voting

-- one value per ballot is kept and proved; votes-stay-safe is dropped with 2 of its 3 goals open
#guard_msgs (drop info) in
theorem oneValuePerBallot (n B V : Nat) : ∀ s, (search n B V).toSpec.Reachable s →
    ∀ a1 a2 b v w, s.votes a1 b = some v → s.votes a2 b = some w → v = w := by
  houdini [fun s => ∀ a1 a2 b v w, s.votes a1 b = some v → s.votes a2 b = some w → v = w,
           fun s => ∀ a b v, s.votes a b = some v → safeAt s b v = true]
    unfolding [init, promises, votesOf, promise, vote, List.mem_flatMap, List.mem_filterMap,
      Option.ite_none_right_eq_some, canVote, oneValue_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

-- agreement is not reached by the tactic alone: the majority argument is the hand-off
#guard_msgs (drop info) in
example (n B V : Nat) : ∀ s, (search n B V).toSpec.Reachable s →
    ∀ b b' v w, chosenAt s b v = true → chosenAt s b' w = true → v = w := by
  fail_if_success houdini [fun s => ∀ a1 a2 b v w, s.votes a1 b = some v → s.votes a2 b = some w → v = w,
           fun s => ∀ a b v, s.votes a b = some v → safeAt s b v = true,
           fun s => ∀ b b' v w, chosenAt s b v = true → chosenAt s b' w = true → v = w]
    unfolding [init, promises, votesOf, promise, vote, List.mem_flatMap, List.mem_filterMap,
      Option.ite_none_right_eq_some, canVote, oneValue_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun s hs _ _ _ _ h1 h2 => agreement (search_reachable B V hs) h1 h2

end PaxosKV.VotingHoudini
