import TlaExamples.LoopInvariance

/-! # LoopInvariance: binary search finds the value, for every value set and every length

`MCBinarySearch.cfg` (values 1..5, sequences of length 1 to 8; TLC lists 27,953 states) checks
`resultCorrect`, `TypeOK` and `Inv`. All three are proved here for every list of values and every
maximum length (`binarySearch_invariants`), and the config's instance follows
(`MCBinarySearch_invariants`).

`Inv` is the loop invariant BinarySearch.tla states, and it is inductive given `TypeOK`; the proof
restates it as a structure (`Inv` here) with one change: the clause "not found implies result 0"
is derived instead of kept, from "a nonzero result is a position of val". The one fact the loop
needs is that a sorted sequence is monotone (`sorted_le`, by induction from the neighbour
comparisons `sorted` makes): when `val < seq[mid]` no occurrence lies at or above `mid`, and when
`val > seq[mid]` none lies at or below it.

`MCQuicksort.cfg` is not proved: its `Inv` speaks of the partition of the indices into the
intervals still to sort and the singletons sorted, and of multiset equality with the original
sequence through `perms`; that needs a theory of permutations not written here. -/

namespace TlaExamples.Proofs.LoopInvariance
open LeanFM.Inductive TlaExamples.LoopInvariance

theorem mem_seqsOfLen {values : List Nat} {l : List Nat} :
    ∀ {n}, l ∈ seqsOfLen values n → l.length = n ∧ ∀ x ∈ l, x ∈ values := by
  intro n
  induction n generalizing l with
  | zero => intro h; simp [seqsOfLen] at h; subst h; simp
  | succ n ih =>
    intro h
    simp only [seqsOfLen, List.mem_flatMap, List.mem_map] at h
    obtain ⟨t, ht, x, hx, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih ht
    refine ⟨by simp [h1], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact h2 y hy

theorem mem_limitedSeqs {values : List Nat} {maxLen : Nat} {l : List Nat} (h : l ∈ limitedSeqs values maxLen) :
    1 ≤ l.length ∧ l.length ≤ maxLen ∧ ∀ x ∈ l, x ∈ values := by
  simp only [limitedSeqs, List.mem_flatMap, List.mem_range] at h
  obtain ⟨n, hn, hl⟩ := h
  obtain ⟨h1, h2⟩ := mem_seqsOfLen hl
  exact ⟨by omega, by omega, h2⟩

/-- A sorted sequence is monotone: `sorted` compares neighbours only. -/
theorem sorted_le {s : List Nat} (h : sorted s = true) {i j : Nat} (hij : i ≤ j) (hj : j < s.length) :
    s[i]! ≤ s[j]! := by
  simp only [sorted, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · have h1 := ih (by omega) (by omega)
      rcases h j (by omega) with h2 | h2
      · omega
      · omega
    · have : i = j + 1 := by omega
      subst this; exact Nat.le_refl _

theorem found_iff (s : BS) : bsFound s = true ↔ ∃ k, 1 ≤ k ∧ k ≤ s.seq.length ∧ at1 s.seq k = s.val := by
  simp only [bsFound, List.any_eq_true, List.mem_range, decide_eq_true_eq, at1]
  constructor
  · rintro ⟨i, hi, he⟩; exact ⟨i + 1, by omega, by omega, by simpa using he⟩
  · rintro ⟨k, h1, h2, he⟩; exact ⟨k - 1, by omega, he⟩

/-- The strengthening: `TypeOK` taken apart, and the loop invariant of BinarySearch.tla: a result
found is right, and while the loop runs every occurrence of `val` lies within `low .. high`. -/
structure Inv (values : List Nat) (maxLen : Nat) (s : BS) : Prop where
  len1 : 1 ≤ s.seq.length
  lenM : s.seq.length ≤ maxLen
  allv : ∀ x ∈ s.seq, x ∈ values
  srt : sorted s.seq = true
  valv : s.val ∈ values
  low1 : 1 ≤ s.low
  lowL : s.low ≤ s.seq.length + 1
  highL : s.high ≤ s.seq.length
  resL : s.result ≤ s.seq.length
  res : s.result ≠ 0 → at1 s.seq s.result = s.val
  rng : s.done = false → bsFound s = true → ∃ k, s.low ≤ k ∧ k ≤ s.high ∧ at1 s.seq k = s.val
  fin : s.done = true → s.result ≠ 0 ∨ bsFound s = false

theorem inv_init (values : List Nat) (maxLen : Nat) :
    ∀ s ∈ (binarySearch values maxLen).init, Inv values maxLen s := by
  intro s hs
  simp only [binarySearch, List.mem_flatMap, List.mem_filter, List.mem_map] at hs
  obtain ⟨sq, ⟨hsq, hso⟩, v, hv, rfl⟩ := hs
  obtain ⟨h1, h2, h3⟩ := mem_limitedSeqs hsq
  refine ⟨h1, h2, h3, hso, hv, Nat.le_refl _, by simp, Nat.le_refl _, Nat.zero_le _, fun h => absurd rfl h, ?_, ?_⟩
  · intro _ hf
    obtain ⟨k, hk1, hk2, hk⟩ := (found_iff _).1 hf
    exact ⟨k, hk1, hk2, hk⟩
  · intro h; simp at h

theorem inv_step (values : List Nat) (maxLen : Nat) :
    ∀ a ∈ (binarySearch values maxLen).actions, ∀ s, Inv values maxLen s → ∀ t ∈ a.2 s, Inv values maxLen t := by
  intro a ha s hs t ht
  obtain ⟨len1, lenM, allv, srt, valv, low1, lowL, highL, resL, res, rng, fin⟩ := hs
  simp only [binarySearch, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp only at ht
    cases hd : s.done
    · simp only [hd, Bool.false_eq_true, ite_false] at ht
      have hr := rng hd
      split at ht
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hlh, hr0⟩ := hc
        have hm1 : s.low ≤ (s.low + s.high) / 2 := by omega
        have hm2 : (s.low + s.high) / 2 ≤ s.high := by omega
        -- the sorted sequence, read 1-indexed
        have mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ s.seq.length → at1 s.seq i ≤ at1 s.seq j := by
          intro i j hi hij hj; exact sorted_le srt (by omega) (by omega)
        split at ht
        · rename_i he
          simp only [List.mem_singleton] at ht; subst ht
          exact ⟨len1, lenM, allv, srt, valv, low1, lowL, highL, by simp; omega, fun _ => he,
            fun _ hf => hr hf, fun h => by simp at h⟩
        · rename_i hne
          split at ht
          · rename_i hlt
            simp only [List.mem_singleton] at ht; subst ht
            refine ⟨len1, lenM, allv, srt, valv, low1, lowL, by simp; omega, resL, res, ?_, fun h => by simp at h⟩
            intro _ hf
            obtain ⟨k, hk1, hk2, hk⟩ := hr hf
            refine ⟨k, hk1, ?_, hk⟩
            show k ≤ (s.low + s.high) / 2 - 1
            refine Classical.byContradiction fun hk3 => ?_
            have := mono ((s.low + s.high) / 2) k (by omega) (by omega) (by omega)
            omega
          · rename_i hge
            simp only [List.mem_singleton] at ht; subst ht
            refine ⟨len1, lenM, allv, srt, valv, by simp only; omega, by simp only; omega, highL, resL, res, ?_,
              fun h => by simp at h⟩
            intro _ hf
            obtain ⟨k, hk1, hk2, hk⟩ := hr hf
            refine ⟨k, ?_, hk2, hk⟩
            show (s.low + s.high) / 2 + 1 ≤ k
            refine Classical.byContradiction fun hk3 => ?_
            have := mono k ((s.low + s.high) / 2) (by omega) (by omega) (by omega)
            omega
      · rename_i hc
        simp only [List.mem_singleton] at ht; subst ht
        refine ⟨len1, lenM, allv, srt, valv, low1, lowL, highL, resL, res, fun h => by simp at h, ?_⟩
        intro _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        simp only [ne_eq]
        by_cases h0 : s.result = 0
        · right
          cases hf : bsFound { s with done := true }
          · rfl
          · exfalso
            obtain ⟨k, hk1, hk2, _⟩ := hr (by simpa [bsFound] using hf)
            exact hc (by omega) h0 |>.elim
        · exact Or.inl h0
    · simp [hd] at ht
  · simp only at ht
    split at ht
    · simp only [List.mem_singleton] at ht; subst ht
      exact ⟨len1, lenM, allv, srt, valv, low1, lowL, highL, resL, res, rng, fin⟩
    · simp at ht

theorem inv_props (values : List Nat) (maxLen : Nat) (s : BS) (h : Inv values maxLen s) :
    resultCorrect s = true ∧ bsTypeOK values maxLen s = true ∧ bsInv values maxLen s = true := by
  obtain ⟨len1, lenM, allv, srt, valv, low1, lowL, highL, resL, res, rng, fin⟩ := h
  -- a nonzero result is a position of `val`, so `val` is found
  have nf : bsFound s = false → s.result = 0 := by
    intro hf; refine Classical.byContradiction fun h0 => ?_
    have := (found_iff s).2 ⟨s.result, by omega, resL, res h0⟩
    simp_all
  have ty : bsTypeOK values maxLen s = true := by
    simp only [bsTypeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨len1, lenM⟩, allv⟩, srt⟩, valv⟩, low1⟩, lowL⟩, highL⟩, resL⟩
  refine ⟨?_, ty, ?_⟩
  · simp only [resultCorrect, Bool.or_eq_true, Bool.not_eq_true']
    cases hd : s.done
    · exact Or.inl rfl
    · right
      cases hf : bsFound s
      · simp [nf hf]
      · rcases fin hd with h0 | h0
        · simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, res h0⟩
        · simp [hf] at h0
  · simp only [bsInv, ty, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h0 : s.result = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, res h0⟩
    · cases hd : s.done
      · right
        cases hf : bsFound s
        · simp [nf hf]
        · obtain ⟨k, hk1, hk2, hk⟩ := rng hd hf
          simp only [ite_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
          exact ⟨k - s.low, by omega, by rw [show s.low + (k - s.low) = k by omega]; exact hk⟩
      · exact Or.inl rfl
    · cases hd : s.done
      · simp
      · rcases fin hd with h0 | h0
        · simp [h0]
        · simp [h0]

/-- `MCBinarySearch.cfg`, for every set of values and every maximum length. -/
theorem binarySearch_invariants (values : List Nat) (maxLen : Nat) :
    ∀ s, (binarySearch values maxLen).toSpec.Reachable s →
      resultCorrect s = true ∧ bsTypeOK values maxLen s = true ∧ bsInv values maxLen s = true :=
  fun s hs => inv_props values maxLen s (invariant _ _ (inv_init values maxLen) (inv_step values maxLen) s hs)

/-- `MCBinarySearch.cfg`: values 1..5, lengths 1 to 8. -/
theorem MCBinarySearch_invariants :
    ∀ s, (binarySearch [1, 2, 3, 4, 5] 8).toSpec.Reachable s →
      resultCorrect s = true ∧ bsTypeOK [1, 2, 3, 4, 5] 8 s = true ∧ bsInv [1, 2, 3, 4, 5] 8 s = true :=
  binarySearch_invariants _ _

/--
info: 'TlaExamples.Proofs.LoopInvariance.binarySearch_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms binarySearch_invariants

end TlaExamples.Proofs.LoopInvariance
