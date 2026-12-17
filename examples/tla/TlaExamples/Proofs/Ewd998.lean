import TlaExamples.Ewd998

/-! # EWD 998: the asynchronous termination detection spec, for every number of nodes

`AsyncTerminationDetection.cfg` checks `TypeOK` and `Safe` (termination is detected only when every
node is passive and no message is in flight) with `N = 4` and at most 3 messages pending at a node.
Here `Safe` holds for every `N` and any number of pending messages (the search without its
CONSTRAINT reaches more states). `TypeOK` is `TRUE` as transliterated (the list types carry it).

`Safe` is inductive by itself: termination is detected, or kept detected, only when every node is
passive and nothing is pending, and an action that needs an active node or a pending message
proves it was not yet detected (`not_detected`). This is the same argument as the synchronous
spec of EWD 840.

`EWD998ChanID.cfg` is not proved here: its `EWD998Safe` needs Safra's invariant over the token's
position, sum and color against the counters and the messages in flight, and its `Max3TokenRounds`
holds only within the config's CONSTRAINT. `EWD998PCal.cfg` checks no invariant. -/

namespace TlaExamples.Proofs.Ewd998
open LeanFM.Inductive TlaExamples.Ewd998

/-- The invariant `Safe`, as a Prop. -/
def Safe (s : Async) : Prop := s.terminationDetected = true → s.terminated = true

theorem getElem!_mem_bool {l : List Bool} {i : Nat} (h : l[i]! = true) : true ∈ l := by
  by_cases hi : i < l.length
  · have e : l[i]! = l[i] := by simp [hi]
    rw [e] at h; rw [← h]; exact List.getElem_mem hi
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

theorem getElem!_mem_nat {l : List Nat} {i : Nat} (h : l[i]! > 0) : l[i]! ∈ l := by
  by_cases hi : i < l.length
  · have e : l[i]! = l[i] := by simp [hi]
    rw [e]; exact List.getElem_mem hi
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

/-- An active node, or a message pending at a node, means not terminated, so not yet detected. -/
theorem not_detected (s : Async) (h : Safe s) (hnt : s.terminated = false) : s.terminationDetected = false := by
  cases hd : s.terminationDetected
  · rfl
  · simp [h hd] at hnt

theorem not_terminated_active (s : Async) {i : Nat} (h : s.active[i]! = true) : s.terminated = false := by
  have := getElem!_mem_bool h
  simp only [Async.terminated, Bool.and_eq_false_iff, List.all_eq_false]
  left; exact ⟨true, this, by decide⟩

theorem not_terminated_pending (s : Async) {i : Nat} (h : s.pending[i]! > 0) : s.terminated = false := by
  have := getElem!_mem_nat h
  simp only [Async.terminated, Bool.and_eq_false_iff, List.all_eq_false]
  right; exact ⟨_, this, by simp only [decide_eq_true_eq]; omega⟩

theorem safe_step (N : Nat) : ∀ a ∈ (async N).actions, ∀ s, Safe s → ∀ t ∈ a.2 s, Safe t := by
  simp only [async, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro a (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | rfl) s hs t ht <;>
    simp only at ht <;> split at ht <;> (try simp only [List.not_mem_nil] at ht) <;> rename_i hg
  · rw [List.mem_singleton] at ht; subst ht
    intro hd; simp [not_detected s hs (not_terminated_pending s hg)] at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · intro hd; simp [not_detected s hs (not_terminated_active s hg)] at hd
    · intro hd; exact hd
  · rw [List.mem_singleton] at ht; subst ht
    intro hd; simp [not_detected s hs (not_terminated_active s hg)] at hd
  · rw [List.mem_singleton] at ht; subst ht
    intro _; exact hg

/-- `Safe` (and the trivial `TypeOK`) of `AsyncTerminationDetection.cfg` (there `N = 4`) in every
reachable state of `async N`, for every `N`, its CONSTRAINT left out. -/
theorem AsyncTerminationDetection_invariants (N : Nat) : ∀ s, (async N).toSpec.Reachable s →
    (!s.terminationDetected || s.terminated) = true := by
  intro s hs
  have := invariant (async N) Safe
    (fun s hs => by
      simp only [async, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨a, -, rfl | rfl⟩ := hs
      · intro hd; simp at hd
      · intro hd; exact hd)
    (safe_step N) s hs
  cases h : s.terminationDetected <;> simp_all [Safe]

/--
info: 'TlaExamples.Proofs.Ewd998.AsyncTerminationDetection_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms AsyncTerminationDetection_invariants

end TlaExamples.Proofs.Ewd998
