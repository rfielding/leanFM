import TlaExamples.BcastFolklore

/-! # Reliable broadcast (folklore): `TypeOK` for every number of processes

`bcastFolklore.cfg` checks one INVARIANT, `TypeOK`, with `N = 4` processes and `F = 1` crash (501,552
states). Here it holds for every `n` and every `f ≤ n` (the TLA+ ASSUME, `N > 3T ∧ T ≥ F`, gives it).
Sets of processes and of messages are bit masks below `2 ^ n`, so `TypeOK` says each mask stays below
`2 ^ n`, `pc` keeps one entry per process, and no more than `n` processes crash.

`TypeOK` is inductive almost as it stands: the only change is to strengthen `nCrashed ≤ n` to
`nCrashed ≤ f` (a crash happens only while fewer than `f` have crashed), and `f ≤ n` gives back the
TLA+ bound. A mask stays below `2 ^ n` because sending ORs in the bit of a process `p < n`
(`Nat.or_lt_two_pow`), a receive picks a mask from `0 .. 2^n - 1`, and a crash only subtracts from
`corr`. The proof is by hand through `LeanFM.Inductive.invariant`: the step is a `let` over the
process and a `flatMap` over every message set, which reads more plainly taken apart case by case
than through `houdini`'s automation. Liveness PROPERTIES are temporal and not stated here.
-/

namespace TlaExamples.Proofs.BcastFolklore
open LeanFM.Inductive TlaExamples.BcastFolklore

/-- Every initial `pc` has one entry per process. -/
theorem pcs_length : ∀ n, ∀ pc ∈ pcs n, pc.length = n
  | 0, pc, h => by simp [pcs] at h; simp [h]
  | m + 1, pc, h => by
    simp only [pcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨t, ht, rfl | rfl⟩ := h <;> simp [pcs_length m t ht]

/-- `TypeOK`, with `nCrashed ≤ f` in place of `nCrashed ≤ n`. -/
structure Inv (n f : Nat) (s : St) : Prop where
  sent : s.sent < 2 ^ n
  pc : s.pc.length = n
  rcvd : ∀ r ∈ s.rcvd, r < 2 ^ n
  crashed : s.nCrashed ≤ f
  corr : s.corr < 2 ^ n

theorem inv_init (n f : Nat) : ∀ s ∈ (spec n f).init, Inv n f s := by
  simp only [spec, List.mem_map]
  rintro s ⟨pc, hpc, rfl⟩
  exact ⟨Nat.two_pow_pos n, pcs_length n pc hpc, fun r hr => by
    simp [List.mem_replicate] at hr; rw [hr.2]; exact Nat.two_pow_pos n, Nat.zero_le _,
    by have := Nat.two_pow_pos n; dsimp only; omega⟩

theorem inv_step (n f : Nat) : ∀ a ∈ (spec n f).actions, ∀ s, Inv n f s → ∀ t ∈ a.2 s, Inv n f t := by
  simp only [spec, List.mem_map, List.mem_range]
  rintro _ ⟨p, hp, rfl⟩ s ⟨hs, hpc, hr, hc, hco⟩ t ht
  simp only at ht
  split at ht
  · simp at ht
  · simp only [List.mem_flatMap, List.mem_range] at ht
    obtain ⟨msgs, hm, ht⟩ := ht
    split at ht
    · have hbit : bit p < 2 ^ n := Nat.pow_lt_pow_right (by decide) hp
      have hr' : ∀ r ∈ s.rcvd.set p msgs, r < 2 ^ n := fun r h => by
        rcases List.mem_or_eq_of_mem_set h with h | rfl
        · exact hr r h
        · exact hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ((ht | ht) | ht) | ht
      · split at ht <;> simp at ht
        subst ht
        exact ⟨Nat.or_lt_two_pow hs hbit, by simp [hpc], hr', hc, hco⟩
      · split at ht <;> simp at ht
        subst ht
        exact ⟨Nat.or_lt_two_pow hs hbit, by simp [hpc], hr', hc, hco⟩
      · split at ht <;> simp at ht
        subst ht
        exact ⟨hs, by simp [hpc], hr', by dsimp only; omega, by simp; omega⟩
      · subst ht
        exact ⟨hs, hpc, hr', hc, hco⟩
    · simp at ht

/-- `TypeOK`, the one INVARIANT of `bcastFolklore.cfg` (there `N = 4`, `F = 1`), in every reachable
state of `spec n f`, for every `n` and every `f ≤ n` (the TLA+ ASSUME gives `F ≤ T < N / 3`). -/
theorem bcastFolklore_invariants (n f : Nat) (hf : f ≤ n) :
    ∀ s, (spec n f).toSpec.Reachable s → ∀ p ∈ invariants n, p.2 s = true := by
  intro s hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := invariant (spec n f) (Inv n f) (inv_init n f) (inv_step n f) s hs
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩, h5⟩

/-- info: 'TlaExamples.Proofs.BcastFolklore.bcastFolklore_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bcastFolklore_invariants

end TlaExamples.Proofs.BcastFolklore
