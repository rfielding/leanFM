import TlaExamples.Majority

/-! # Majority: Boyer and Moore's majority vote proved for every sequence length

`TypeOK`, `Correct` and `Inv` hold in every reachable state of `spec bound`, for every `bound`
(MCMajority.cfg checks `bound = 5`, 2733 states; the proof covers sequences of any length).

`Inv` is Majority.tla's own inductive invariant (the one its TLAPS proof uses): before position
`i`, the candidate occurs at least `cnt` times, its other occurrences are at most half of the
`i - 1 - cnt` positions not counted for it, and every other value occurs at most that often. It is
inductive together with `TypeOK`, which keeps `i` inside the sequence and every element a value
(so a newly chosen candidate is covered by the third clause). The one fact about counting it needs
is `occBefore_succ`: reading position `i` adds one occurrence of the value there and none of any
other. `Correct` then follows from `Inv` once `i` is past the end. -/

namespace TlaExamples.Proofs.Majority
open LeanFM.Inductive TlaExamples.Majority

/-- Counting one more position adds one occurrence of the value there, none of any other. -/
theorem occBefore_succ (s : St) (v j : Nat) (hj : 1 ≤ j) :
    occBefore s v (j + 1) = occBefore s v j + if s.seq[j - 1]? = some v then 1 else 0 := by
  unfold occBefore
  have : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [this, List.range_succ, List.filter_append]
  simp only [List.length_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- occBefore reads only the sequence. -/
theorem occBefore_seq (s t : St) (h : s.seq = t.seq) (v j : Nat) : occBefore s v j = occBefore t v j := by
  simp [occBefore, h]

/-- `Inv` as a proposition over the values `0, 1, 2`. -/
structure I (bound : Nat) (s : St) : Prop where
  len : s.seq.length ≤ bound
  vals : ∀ x ∈ s.seq, x ∈ values
  i1 : 1 ≤ s.i
  i2 : s.i ≤ s.seq.length + 1
  cand : s.cand ∈ values
  c1 : (s.cnt : Int) ≤ occBefore s s.cand s.i
  c2 : 2 * (occBefore s s.cand s.i - s.cnt) ≤ (s.i : Int) - 1 - s.cnt
  c3 : ∀ v ∈ values, v ≠ s.cand → 2 * occBefore s v s.i ≤ (s.i : Int) - 1 - s.cnt

theorem mem_seqsOfLen : ∀ n sq, sq ∈ seqsOfLen n → sq.length = n ∧ ∀ x ∈ sq, x ∈ values
  | 0, sq, h => by simp [seqsOfLen] at h; simp [h]
  | n + 1, sq, h => by
    simp only [seqsOfLen, List.mem_flatMap, List.mem_map] at h
    obtain ⟨sq', h', x, hx, rfl⟩ := h
    have := mem_seqsOfLen n sq' h'
    refine ⟨by simp [this.1], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact this.2 y hy

theorem occBefore_one (s : St) (v : Nat) : occBefore s v 1 = 0 := by simp [occBefore]

theorem I_init (bound : Nat) : ∀ s ∈ (spec bound).init, I bound s := by
  intro s hs
  simp only [spec, boundedSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hs
  obtain ⟨sq, ⟨n, hn, hsq⟩, c, hc, rfl⟩ := hs
  have := mem_seqsOfLen n sq hsq
  refine ⟨show sq.length ≤ bound by omega, this.2, Nat.le_refl _, show 1 ≤ sq.length + 1 by omega,
    hc, ?_, ?_, ?_⟩ <;> simp [occBefore_one]

theorem I_step (bound : Nat) (s : St) (hs : I bound s) (t : St)
    (ht : t ∈ (spec bound).actions.flatMap (fun a => a.2 s)) : I bound t := by
  simp only [spec, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht
  split at ht
  case isFalse => simp at ht
  rename_i hi
  have hx : s.seq[s.i - 1]! = s.seq[s.i - 1]'(by have := hs.i1; omega) := by
    simp [getElem!_def, List.getElem?_eq_getElem (show s.i - 1 < s.seq.length by have := hs.i1; omega)]
  have hxs : s.seq[s.i - 1]? = some (s.seq[s.i - 1]'(by have := hs.i1; omega)) :=
    List.getElem?_eq_getElem _
  have hxv : s.seq[s.i - 1]'(by have := hs.i1; omega) ∈ values := hs.vals _ (List.getElem_mem _)
  generalize hxe : s.seq[s.i - 1]'(by have := hs.i1; omega) = x at hx hxs hxv
  rw [hx] at ht
  -- every value's count after reading position i
  have occ : ∀ c n v, occBefore ⟨s.seq, s.i + 1, c, n⟩ v (s.i + 1) =
      occBefore s v s.i + if x = v then 1 else 0 := by
    intro c n v
    rw [occBefore_seq ⟨s.seq, s.i + 1, c, n⟩ s rfl, occBefore_succ s v s.i hs.i1, hxs]
    simp
  have c1 := hs.c1; have c2 := hs.c2; have c3 := hs.c3; have i1 := hs.i1
  have hv : ∀ v, v ∈ values ↔ v = 0 ∨ v = 1 ∨ v = 2 := by simp [values]
  split at ht
  · simp only [List.mem_singleton] at ht; subst ht
    refine ⟨hs.len, hs.vals, by simp, by simp; omega, hxv, ?_, ?_, ?_⟩
    · dsimp only; rw [occ]; simp; have : (0 : Int) ≤ occBefore s x s.i := by simp [occBefore]
      omega
    · dsimp only; rw [occ]; simp only [ite_true]
      by_cases hc : x = s.cand
      · subst hc; simp_all
      · have := c3 x hxv hc; (simp_all <;> omega)
    · intro v hvv hne
      simp only at hne
      dsimp only; rw [occ]; simp only [show (x = v) = False from propext ⟨fun h => hne h.symm, False.elim⟩, ite_false]
      by_cases hc : v = s.cand
      · subst hc; (simp_all <;> omega)
      · have := c3 v hvv hc; (simp_all <;> omega)
  · split at ht <;> simp only [List.mem_singleton] at ht <;> subst ht
    · rename_i hcnt hcx
      refine ⟨hs.len, hs.vals, by simp, by simp; omega, hs.cand, ?_, ?_, ?_⟩
      · dsimp only; rw [occ]; simp only [hcx, ite_true]; (simp_all <;> omega)
      · dsimp only; rw [occ]; simp only [hcx, ite_true]; (simp_all <;> omega)
      · intro v hvv hne
        simp only at hne
        dsimp only; rw [occ]; simp only [← hcx, show (s.cand = v) = False from propext ⟨fun h => hne h.symm, False.elim⟩, ite_false]
        have := c3 v hvv hne; (simp_all <;> omega)
    · rename_i hcnt hcx
      refine ⟨hs.len, hs.vals, by simp, by simp; omega, hs.cand, ?_, ?_, ?_⟩
      · dsimp only; rw [occ]; simp only [show (x = s.cand) = False from propext ⟨fun h => hcx h.symm, False.elim⟩, ite_false]
        (simp_all <;> omega)
      · dsimp only; rw [occ]; simp only [show (x = s.cand) = False from propext ⟨fun h => hcx h.symm, False.elim⟩, ite_false]
        (simp_all <;> omega)
      · intro v hvv hne
        simp only at hne
        dsimp only; rw [occ]
        have := c3 v hvv hne
        split <;> (simp_all <;> omega)

theorem I_reachable (bound : Nat) : ∀ s, (spec bound).toSpec.Reachable s → I bound s :=
  invariant _ _ (I_init bound) fun a ha s hs t ht =>
    I_step bound s hs t (List.mem_flatMap.2 ⟨a, ha, ht⟩)

/-- MCMajority.cfg (`bound = 5`), for every `bound`: `TypeOK`, `Correct` and `Inv` in every
reachable state. -/
theorem MCMajority_invariants (bound : Nat) : ∀ s, (spec bound).toSpec.Reachable s →
    typeOK bound s = true ∧ correct s = true ∧ inv s = true := by
  intro s h
  have hs := I_reachable bound s h
  have hv : ∀ v, v ∈ values ↔ v = 0 ∨ v = 1 ∨ v = 2 := by simp [values]
  have hall : ∀ p : Nat → Bool, values.all p = true ↔ ∀ v ∈ values, p v = true := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨hs.len, fun x hx => hs.vals x hx⟩, hs.i1⟩, hs.i2⟩, hs.cand⟩
  · simp only [correct, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hall,
      decide_eq_true_eq]
    by_cases hend : s.i > s.seq.length
    · right
      have hi : s.i = s.seq.length + 1 := by have := hs.i2; omega
      intro v hvv
      by_cases hc : v = s.cand
      · simp [hc]
      · have := hs.c3 v hvv hc
        rw [hi] at this
        left; omega
    · left; exact hend
  · simp only [inv, Bool.and_eq_true, decide_eq_true_eq, hall, Bool.or_eq_true]
    refine ⟨⟨hs.c1, hs.c2⟩, fun v hvv => ?_⟩
    by_cases hc : v = s.cand
    · simp [hc]
    · have := hs.c3 v hvv hc; simp_all

/-- info: 'TlaExamples.Proofs.Majority.MCMajority_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCMajority_invariants

end TlaExamples.Proofs.Majority
