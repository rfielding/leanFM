import spec.Voting

/-! The Paxos proof rests on Lean's standard axioms only: no sorry, no axiom of its own
(selfhost.logic.search-to-proof). Building this module fails if that changes. -/

/-- info: 'PaxosKV.Voting.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PaxosKV.Voting.agreement

/-- info: 'PaxosKV.Voting.search_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PaxosKV.Voting.search_reachable

/-- info: 'LeanFM.Inductive.invariant' does not depend on any axioms -/
#guard_msgs in #print axioms LeanFM.Inductive.invariant
