import TlaExamples.Prisoners

/-! # Prisoners: the counter's count, for every number of prisoners

`Prisoners.cfg` checks `TypeOK` and `CountInvariant` with four prisoners. Here both hold for every
number `n ≥ 1` of prisoners (`Prisoners.tla` ASSUMEs the counter is a prisoner, so there is at least
one; with none, the counter alone could count 1 and break `TypeOK`'s `count ∈ 0..2n-1`). The model
file takes `n` as a parameter for this (`spec n`, `typeOK n`); the config's model is `spec 4`.

`CountInvariant` is inductive with `TypeOK`'s shape: the count plus switch A's position is the total
of the non-counters' switchings, or one more (switch A may start up). A non-counter raising A adds
one to its own tally and one to A; the counter lowering A moves that one from A to the count. The
bound `count ≤ 2n - 1` then follows from the invariant, since each of the `n - 1` tallies is at most
2. The one lemma the proof needs is that raising one tally raises the total by one. -/

namespace TlaExamples.Proofs.Prisoners
open LeanFM.Inductive TlaExamples.Prisoners

/-- Raising entry `i` by one raises the sum by one. -/
theorem sum_set_succ : ∀ (l : List Nat) (i : Nat), i < l.length → (l.set i (l[i]! + 1)).sum = l.sum + 1
  | [], _, h => by simp at h
  | a :: l, 0, _ => by simp; omega
  | a :: l, i + 1, h => by
    have := sum_set_succ l i (by simpa using h)
    simp_all; omega

/-- A list of tallies each at most 2 sums to at most twice its length. -/
theorem sum_le_two : ∀ (l : List Nat), (∀ v ∈ l, v ≤ 2) → l.sum ≤ 2 * l.length
  | [], _ => by simp
  | a :: l, h => by
    have := sum_le_two l (fun v hv => h v (by simp [hv]))
    have := h a (by simp)
    simp; omega

/-- The inductive invariant: `CountInvariant`, with the tallies' number and bound from `TypeOK`. -/
structure Inv (n : Nat) (s : St) : Prop where
  length : s.timesSwitched.length = n - 1
  tally : ∀ v ∈ s.timesSwitched, v ≤ 2
  count : s.count + (if s.switchAUp then 1 else 0) = s.timesSwitched.sum ∨
    s.count + (if s.switchAUp then 1 else 0) = s.timesSwitched.sum + 1

theorem inv_init (n : Nat) : ∀ s ∈ (spec n).init, Inv n s := by
  simp only [spec, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  rintro s ⟨a, -, b, -, rfl⟩
  refine ⟨by simp, fun v hv => by simp [List.mem_replicate] at hv; omega, ?_⟩
  cases a <;> simp [List.sum_replicate_nat]

theorem inv_step (n : Nat) : ∀ a ∈ (spec n).actions, ∀ s, Inv n s → ∀ t ∈ a.2 s, Inv n t := by
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl) s ⟨hl, hv, hc⟩ t ht
  · dsimp only at ht
    split at ht <;> simp only [List.mem_singleton] at ht <;> subst ht
    · exact ⟨hl, hv, by simp_all⟩
    · exact ⟨hl, hv, by simp_all⟩
  · simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    split
    · rename_i hg
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
      have hi' : i < s.timesSwitched.length := by omega
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro v hv'
        rcases List.mem_or_eq_of_mem_set hv' with h | rfl
        · exact hv v h
        · omega
      · simp only [sum_set_succ _ _ hi', ite_true]
        simp [hg.1] at hc; omega
    · exact ⟨hl, hv, by simp_all⟩

/-- `TypeOK` and `CountInvariant` of `Prisoners.cfg` (there `n = 4`) in every reachable state of
`spec n`, for every number of prisoners `n ≥ 1`. -/
theorem Prisoners_invariants (n : Nat) (hn : 1 ≤ n) : ∀ s, (spec n).toSpec.Reachable s →
    typeOK n s = true ∧ countInvariant s = true := by
  intro s hs
  obtain ⟨hl, hv, hc⟩ := invariant (spec n) (Inv n) (inv_init n) (inv_step n) s hs
  have hsum := sum_le_two _ hv
  rw [hl] at hsum
  simp only [typeOK, countInvariant, ← List.sum_eq_foldl, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨hl, hv⟩, ?_⟩, ?_⟩ <;> cases h : s.switchAUp <;> simp [h] at hc ⊢ <;> omega

/-- info: 'TlaExamples.Proofs.Prisoners.Prisoners_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Prisoners_invariants

end TlaExamples.Proofs.Prisoners
