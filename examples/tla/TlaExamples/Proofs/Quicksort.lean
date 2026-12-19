import TlaExamples.LoopInvariance
import TlaExamples.Proofs.LoopInvariance

/-! # Quicksort: the loop invariant and the result, for every value set and every length

`MCQuicksort.cfg` (values 1..3, sequences of length 1 to 4; TLC lists 4,548 states) checks `PCorrect` (when
done, the sequence is a sorted permutation of the original), `TypeOK` and `Inv`, the loop invariant
Quicksort.tla states. All three are proved here for every list of values and every maximum length
(`quicksort_invariants`), and the config's instance follows (`MCQuicksort_invariants`).

The spec's `Inv` is stated through `UV`, the intervals still to sort together with the singletons outside
them, and multiset equality through `perms`. The proof keeps an equivalent invariant in plain terms (`Inv`):
the sequence is a permutation of the original (`List.Perm`), the intervals still to sort lie in the index
range and are pairwise disjoint, and any two positions `i < j` that no such interval holds both of are in
order. Only the partition step needs an argument. Its new segment `t` is a permutation of the old one
(`perm_of_mem_permsN`), so every value it puts at a position comes from a position of the same interval;
a position outside the interval compares with that one by the old invariant, since disjointness keeps it
out of the interval's company; two positions inside compare by the partition when they straddle the pivot,
and otherwise share one of the two new intervals. The spec's `Inv` then follows from this one. -/

namespace TlaExamples.Proofs.Quicksort
open LeanFM.Inductive TlaExamples.LoopInvariance TlaExamples.Proofs.LoopInvariance

/-! ## Lists -/

theorem perm_of_mem_permsN : ∀ (f : Nat) (l t : List Nat), t ∈ permsN f l → f = l.length → t.Perm l
  | 0, l, t, h, hf => by
    simp [permsN] at h; subst h
    cases l with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hf
  | f + 1, l, t, h, hf => by
    simp only [permsN, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, hx, t', ht', rfl⟩ := h
    have hx' : x ∈ l := List.mem_eraseDups.mp hx
    have hlen : f = (l.erase x).length := by rw [List.length_erase_of_mem hx']; omega
    exact ((perm_of_mem_permsN f _ _ ht' hlen).cons x).trans (List.perm_cons_erase hx').symm

theorem perm_of_mem_perms {l t : List Nat} (h : t ∈ perms l) : t.Perm l :=
  perm_of_mem_permsN _ _ _ h rfl

theorem mem_insertSorted {x z : Nat × Nat} : ∀ {l : List (Nat × Nat)}, z ∈ insertSorted x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    by_cases h1 : x = y
    · subst h1; simp
    · by_cases h2 : (x.1 < y.1 || (x.1 = y.1 && x.2 < y.2)) = true
      · simp [h1, h2]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [mem_insertSorted]
        exact or_left_comm

theorem insertSorted_perm {x : Nat × Nat} : ∀ {l : List (Nat × Nat)}, x ∉ l → (insertSorted x l).Perm (x :: l)
  | [] => by simp [insertSorted]
  | y :: ys => by
    intro hx
    simp only [List.mem_cons, not_or] at hx
    unfold insertSorted
    simp only [hx.1, ite_false]
    split
    · exact List.Perm.refl _
    · exact ((insertSorted_perm hx.2).cons y).trans (List.Perm.swap x y ys)

/-- Two members of a pairwise list, at different positions, are related one way or the other: here,
any member and each member of what is left after erasing it. -/
theorem pairwise_erase {R : α → α → Prop} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, l.Pairwise R → a ∈ l → ∀ y ∈ l.erase a, R a y ∨ R y a
  | [], _, h => by simp at h
  | x :: xs, hp, ha => by
    intro y hy
    rw [List.pairwise_cons] at hp
    by_cases hxa : x = a
    · subst hxa
      rw [List.erase_cons_head] at hy
      exact Or.inl (hp.1 y hy)
    · rw [List.erase_cons_tail (by simpa using hxa)] at hy
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hxa
        · exact h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (hp.1 a ha')
      · exact pairwise_erase hp.2 ha' y hy

/-- Two members of a pairwise list are equal or related one way or the other. -/
theorem pairwise_mem {R : α → α → Prop} {a b : α} :
    ∀ {l : List α}, l.Pairwise R → a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, h, _ => by simp at h
  | x :: xs, hp, ha, hb => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
    · exact Or.inl (ea.trans eb.symm)
    · subst ea; exact Or.inr (Or.inl (hp.1 _ hb'))
    · subst eb; exact Or.inr (Or.inr (hp.1 _ ha'))
    · exact pairwise_mem hp.2 ha' hb'

/-! ## Intervals -/

/-- Position `i` lies in the interval `I`. -/
def In (I : Nat × Nat) (i : Nat) : Prop := I.1 ≤ i ∧ i ≤ I.2

/-- Two intervals share no position. -/
def Disj (I J : Nat × Nat) : Prop := ∀ i, In I i → In J i → False

theorem Disj.symm {I J : Nat × Nat} (h : Disj I J) : Disj J I := fun i a b => h i b a

theorem disj_of_or {I J : Nat × Nat} (h : Disj I J ∨ Disj J I) : Disj I J := h.elim id Disj.symm

/-- The invariant, in plain terms. -/
structure Inv (values : List Nat) (maxLen : Nat) (s : QS) : Prop where
  len : s.seq.length = s.seq0.length
  len1 : 1 ≤ s.seq0.length
  lenm : s.seq0.length ≤ maxLen
  vals : ∀ x ∈ s.seq0, x ∈ values
  perm : s.seq.Perm s.seq0
  ivl : ∀ I ∈ s.U, 1 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ s.seq0.length
  disj : s.U.Pairwise Disj
  done : s.done = true → s.U = []
  seg : ∀ i j, 1 ≤ i → i < j → j ≤ s.seq0.length → (∀ I ∈ s.U, ¬ (In I i ∧ In I j)) →
    at1 s.seq i ≤ at1 s.seq j

/-! ## The partition step -/

theorem inner_eq (seq : List Nat) (lo hi : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ seq.length) (hle : lo ≤ hi) :
    ((List.range (hi + 1 - lo)).map fun j => at1 seq (lo + j)) = (seq.drop (lo - 1)).take (hi + 1 - lo) := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, at1]
    simp at h1
    rw [getElem!_pos seq (lo + n - 1) (by omega)]
    congr 1; omega

theorem splice_perm (seq t : List Nat) (lo hi : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ seq.length) (hle : lo ≤ hi)
    (ht : t.Perm ((List.range (hi + 1 - lo)).map fun j => at1 seq (lo + j))) :
    (seq.take (lo - 1) ++ t ++ seq.drop hi).Perm seq := by
  rw [inner_eq seq lo hi hlo hhi hle] at ht
  have e2 : List.drop (hi + 1 - lo) (List.drop (lo - 1) seq) = List.drop hi seq := by
    rw [List.drop_drop]; congr 1; omega
  have e : seq = seq.take (lo - 1) ++ (seq.drop (lo - 1)).take (hi + 1 - lo) ++ seq.drop hi := by
    rw [List.append_assoc, ← e2, List.take_append_drop, List.take_append_drop]
  conv => rhs; rw [e]
  exact (ht.append_left _).append_right _

/-- Reading the spliced sequence: before the interval, inside it, after it. -/
theorem at1_splice (seq t : List Nat) (lo hi i : Nat) (hlo : 1 ≤ lo) (hhi : hi ≤ seq.length)
    (ht : t.length = hi + 1 - lo) (hle : lo ≤ hi) (hi1 : 1 ≤ i) (hin : i ≤ seq.length) :
    at1 (seq.take (lo - 1) ++ t ++ seq.drop hi) i =
      if i < lo then at1 seq i else if i ≤ hi then t[i - lo]! else at1 seq i := by
  unfold at1
  have hl1 : (seq.take (lo - 1)).length = lo - 1 := by simp; omega
  split
  · rw [List.append_assoc, getElem!_pos _ (i - 1) (by simp; omega), getElem!_pos seq (i - 1) (by omega),
      List.getElem_append_left (by omega)]
    simp
  · split
    · rw [getElem!_pos _ (i - 1) (by simp; omega), getElem!_pos t (i - lo) (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      congr 1; omega
    · rw [getElem!_pos _ (i - 1) (by simp; omega), getElem!_pos seq (i - 1) (by omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, hl1, ht, List.getElem_drop]
      congr 1; omega

/-- A value of the new segment is the value of some position of the interval. -/
theorem seg_value (seq t : List Nat) (lo hi a : Nat)
    (ht : t.Perm ((List.range (hi + 1 - lo)).map fun j => at1 seq (lo + j))) (ha : a < t.length) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ t[a]! = at1 seq k := by
  have hm : t[a]! ∈ (List.range (hi + 1 - lo)).map fun j => at1 seq (lo + j) := by
    rw [getElem!_pos t a ha]; exact ht.mem_iff.mp (List.getElem_mem ha)
  simp only [List.mem_map, List.mem_range] at hm
  obtain ⟨j, hj, e⟩ := hm
  exact ⟨lo + j, by omega, by omega, e.symm⟩

theorem inv_init (values : List Nat) (maxLen : Nat) : ∀ s ∈ (quicksort values maxLen).init, Inv values maxLen s := by
  intro s hs
  simp only [quicksort, List.mem_map] at hs
  obtain ⟨sq, hsq, rfl⟩ := hs
  obtain ⟨h1, h2, h3⟩ := mem_limitedSeqs hsq
  refine ⟨rfl, h1, h2, h3, List.Perm.refl _, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp
  · simp
  · intro i j hi hij hj hU
    simp only at hj
    exact absurd ⟨⟨hi, by omega⟩, ⟨by omega, hj⟩⟩ (hU (1, sq.length) (by simp))

/-- The partition step keeps the invariant. -/
theorem inv_partition (values : List Nat) (maxLen : Nat) (s : QS) (h : Inv values maxLen s) (hd : s.done = false)
    (lo hi : Nat) (hmem : (lo, hi) ∈ s.U) (k : Nat) (hk : k < hi - lo) (t : List Nat)
    (ht : t ∈ perms ((List.range (hi + 1 - (lo))).map fun j => at1 s.seq (lo + j)))
    (hok : ((List.range (lo + k + 1 - lo)).all fun a => (List.range (hi - (lo + k))).all fun b =>
      decide (t[a]! ≤ t[lo + k - lo + 1 + b]!)) = true) :
    Inv values maxLen (QS.mk s.done (s.seq.take (lo - 1) ++ t ++ s.seq.drop hi) s.seq0
      (insertSorted (lo + k + 1, hi) (insertSorted (lo, lo + k) (s.U.erase (lo, hi))))) := by
  obtain ⟨hlen, hlen1, hlenm, hvals, hperm, hivl, hdisj, _, hseg⟩ := h
  obtain ⟨hlo, hle, hhi⟩ := hivl _ hmem
  have hhi' : hi ≤ s.seq.length := by omega
  have htp := perm_of_mem_perms ht
  have htl : t.length = hi + 1 - lo := by rw [htp.length_eq]; simp
  have hsp := splice_perm s.seq t lo hi hlo hhi' hle htp
  -- the members of the old intervals other than (lo, hi) are disjoint from it
  have hrest : ∀ y ∈ s.U.erase (lo, hi), Disj (lo, hi) y := fun y hy =>
    (pairwise_erase hdisj hmem y hy).elim id Disj.symm
  have hold : ∀ I ∈ s.U, I = (lo, hi) ∨ I ∈ s.U.erase (lo, hi) := fun I hI => by
    by_cases e : I = (lo, hi)
    · exact Or.inl e
    · exact Or.inr (List.mem_erase_of_ne e |>.mpr hI)
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  refine ⟨?_, hlen1, hlenm, hvals, hsp.trans hperm, ?_, ?_, fun h => ?_, ?_⟩
  · rw [hsp.length_eq, hlen]
  · intro I hI
    rcases mem_insertSorted.mp hI with rfl | hI
    · simp; omega
    rcases mem_insertSorted.mp hI with rfl | hI
    · simp; omega
    exact hivl I (List.mem_of_mem_erase hI)
  · -- pairwise disjoint: the two new intervals lie in (lo, hi), disjoint from the rest
    have hsub1 : ∀ y ∈ s.U.erase (lo, hi), Disj (lo, lo + k) y := fun y hy i hi1 hi2 =>
      hrest y hy i ⟨hi1.1, by simp [In] at hi1 ⊢; omega⟩ hi2
    have hsub2 : ∀ y ∈ insertSorted (lo, lo + k) (s.U.erase (lo, hi)), Disj (lo + k + 1, hi) y := by
      intro y hy
      rcases mem_insertSorted.mp hy with rfl | hy
      · intro i h1 h2; simp [In] at h1 h2; omega
      · intro i h1 h2; exact hrest y hy i ⟨by simp [In] at h1 ⊢; omega, h1.2⟩ h2
    have hp1 : (insertSorted (lo, lo + k) (s.U.erase (lo, hi))).Pairwise Disj := by
      have hn : (lo, lo + k) ∉ s.U.erase (lo, hi) := fun hm =>
        hsub1 _ hm lo ⟨Nat.le_refl _, by simp⟩ ⟨Nat.le_refl _, by simp⟩
      exact (List.Pairwise.cons hsub1 (hdisj.sublist List.erase_sublist)).perm (insertSorted_perm hn).symm
        (fun h => Disj.symm h)
    have hn2 : (lo + k + 1, hi) ∉ insertSorted (lo, lo + k) (s.U.erase (lo, hi)) := fun hm =>
      hsub2 _ hm (lo + k + 1) ⟨Nat.le_refl _, by simp; omega⟩ ⟨Nat.le_refl _, by simp; omega⟩
    exact (List.Pairwise.cons hsub2 hp1).perm (insertSorted_perm hn2).symm (fun h => Disj.symm h)
  · simp [hd] at h
  · intro i j hi1 hij hj hU
    simp only at hj hU
    have hjs : j ≤ s.seq.length := by omega
    -- not both in an old interval other than (lo, hi)
    have hU' : ∀ I ∈ s.U.erase (lo, hi), ¬ (In I i ∧ In I j) := fun I hI =>
      hU I (mem_insertSorted.mpr (Or.inr (mem_insertSorted.mpr (Or.inr hI))))
    have hn1 := hU (lo, lo + k) (mem_insertSorted.mpr (Or.inr (mem_insertSorted.mpr (Or.inl rfl))))
    have hn2 := hU (lo + k + 1, hi) (mem_insertSorted.mpr (Or.inl rfl))
    simp only [In] at hn1 hn2
    rw [at1_splice s.seq t lo hi i hlo hhi' htl hle hi1 (by omega),
      at1_splice s.seq t lo hi j hlo hhi' htl hle (by omega) hjs]
    -- the old invariant for two positions not both in (lo, hi)
    have old : ∀ a b, 1 ≤ a → a < b → b ≤ s.seq0.length → ¬ (In (lo, hi) a ∧ In (lo, hi) b) →
        (∀ I ∈ s.U.erase (lo, hi), ¬ (In I a ∧ In I b)) → at1 s.seq a ≤ at1 s.seq b := by
      intro a b ha hab hb hab' hrest'
      apply hseg a b ha hab hb
      intro I hI
      rcases hold I hI with rfl | hI
      · exact hab'
      · exact hrest' I hI
    -- an interval of the rest holding a position of (lo, hi) is impossible
    have away : ∀ I ∈ s.U.erase (lo, hi), ∀ m, lo ≤ m → m ≤ hi → ¬ In I m := fun I hI m h1 h2 hm =>
      hrest I hI m ⟨h1, h2⟩ hm
    by_cases ci : i < lo
    · by_cases cj : j ≤ hi
      · by_cases cj' : j < lo
        · simp only [ci, cj', ite_true]
          exact old i j hi1 hij hj (fun h => by simp [In] at h; omega) hU'
        · simp only [ci, cj', cj, ite_true, ite_false]
          obtain ⟨m, hm1, hm2, e⟩ := seg_value s.seq t lo hi (j - lo) htp (by omega)
          rw [e]
          exact old i m hi1 (by omega) (by omega) (fun h => by simp [In] at h; omega)
            (fun I hI h => away I hI m hm1 hm2 h.2)
      · simp only [ci, cj, ite_true, ite_false, show ¬ j < lo by omega]
        exact old i j hi1 hij hj (fun h => by simp [In] at h; omega) hU'
    · by_cases ci' : i ≤ hi
      · by_cases cj : j ≤ hi
        · simp only [ci, ci', cj, ite_true, ite_false, show ¬ j < lo by omega]
          -- both inside: they straddle the pivot, or share a new interval
          by_cases cp : i ≤ lo + k
          · by_cases cp' : lo + k < j
            · have := hok (i - lo) (by omega) (j - (lo + k + 1)) (by omega)
              have e : lo + k - lo + 1 + (j - (lo + k + 1)) = j - lo := by omega
              rwa [e] at this
            · exact absurd ⟨⟨by omega, cp⟩, ⟨by omega, by omega⟩⟩ hn1
          · exact absurd ⟨⟨by omega, ci'⟩, ⟨by omega, cj⟩⟩ hn2
        · simp only [ci, ci', cj, ite_true, ite_false, show ¬ j < lo by omega]
          obtain ⟨m, hm1, hm2, e⟩ := seg_value s.seq t lo hi (i - lo) htp (by omega)
          rw [e]
          exact old m j (by omega) (by omega) hj (fun h => by simp [In] at h; omega)
            (fun I hI h => away I hI m hm1 hm2 h.1)
      · simp only [ci, ci', ite_false, show ¬ j < lo by omega, show ¬ j ≤ hi by omega]
        exact old i j hi1 hij hj (fun h => by simp [In] at h; omega) hU'

theorem inv_step (values : List Nat) (maxLen : Nat) :
    ∀ a ∈ (quicksort values maxLen).actions, ∀ s, Inv values maxLen s → ∀ t ∈ a.2 s, Inv values maxLen t := by
  intro a ha s h t ht
  simp only [quicksort, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · simp only at ht
    by_cases hd : s.done = true
    · simp only [hd, ite_true, List.not_mem_nil] at ht
    · simp only [hd, Bool.false_eq_true, ite_false] at ht
      by_cases he : s.U.isEmpty = true
      · simp only [he, ite_true, List.mem_singleton] at ht
        subst ht
        have hU : s.U = [] := List.isEmpty_iff.mp he
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩ := h
        exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ => hU, h9⟩
      · simp only [he, Bool.false_eq_true, ite_false, List.mem_flatMap] at ht
        obtain ⟨⟨lo, hi⟩, hmem, ht⟩ := ht
        by_cases hlh : lo = hi
        · subst hlh
          simp only [ite_true, List.mem_singleton] at ht
          subst ht
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
          refine ⟨h1, h2, h3, h4, h5, fun I hI => h6 I (List.mem_of_mem_erase hI),
            h7.sublist List.erase_sublist, fun h => by simp at h, ?_⟩
          intro i j hi hij hj hU
          apply h9 i j hi hij hj
          intro I hI hb
          by_cases e : I = (lo, lo)
          · subst e; simp [In] at hb; omega
          · exact hU I (List.mem_erase_of_ne e |>.mpr hI) hb
        · simp only [hlh, ite_false, List.mem_flatMap, List.mem_range, List.mem_filterMap] at ht
          obtain ⟨k, hk, t', ht', ht⟩ := ht
          split at ht
          · rename_i hok
            simp only [Option.some.injEq] at ht
            subst ht
            have hd' : s.done = false := by simpa using hd
            have := inv_partition values maxLen s h hd' lo hi hmem k hk t' ht' hok
            rwa [hd'] at this
          · simp at ht
  · simp only at ht
    split at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact h
    · simp at ht

/-! ## The spec's `Inv` -/

/-- A member of the spec's `UV`: an interval still to sort, or the singleton of a position none covers. -/
def UV (s : QS) (I : Nat × Nat) : Prop :=
  I ∈ s.U ∨ ∃ c, 1 ≤ c ∧ c ≤ s.seq.length ∧ (∀ K ∈ s.U, ¬ In K c) ∧ I = (c, c)

theorem toUV {s : QS} {a b : Nat} (h : (a, b) ∈ s.U ∨ ∃ a_1, ((∃ a, a < s.seq.length ∧ a + 1 = a_1) ∧
    (s.U.any fun x => decide (x.fst ≤ a_1) && decide (a_1 ≤ x.snd)) = false) ∧ a_1 = a ∧ a_1 = b) :
    UV s (a, b) := by
  rcases h with h | ⟨c, ⟨⟨d, hd, rfl⟩, hc⟩, rfl, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨d + 1, by omega, by omega, fun K hK hin => ?_, rfl⟩
    have := List.any_eq_false.mp hc K hK
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this hin

/-- Two members of `UV` sharing a position are the same. -/
theorem uv_same {s : QS} (hdisj : s.U.Pairwise Disj) {I J : Nat × Nat} {x : Nat} (hI : UV s I) (hJ : UV s J)
    (hx : In I x) (hy : In J x) : I = J := by
  rcases hI with hI | ⟨c, _, _, hc, rfl⟩ <;> rcases hJ with hJ | ⟨d, _, _, hd, rfl⟩
  · rcases pairwise_mem hdisj hI hJ with e | e | e
    · exact e
    · exact (e x hx hy).elim
    · exact (e x hy hx).elim
  · simp [In] at hy; exact absurd (show In I d by simp [In] at hx ⊢; omega) (hd I hI)
  · simp [In] at hx; exact absurd (show In J c by simp [In] at hy ⊢; omega) (hc J hJ)
  · simp [In] at hx hy; simp; omega

/-- The invariant gives `PCorrect`, `TypeOK` and the spec's `Inv`. -/
theorem inv_props (values : List Nat) (maxLen : Nat) (s : QS) (h : Inv values maxLen s) :
    pCorrect s = true ∧ qsTypeOK values maxLen s = true ∧ qsInv values maxLen s = true := by
  obtain ⟨hlen, hlen1, hlenm, hvals, hperm, hivl, hdisj, hdone, hseg⟩ := h
  have hms : msEq s.seq s.seq0 = true := by
    simp only [msEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hperm.length_eq, fun x _ => hperm.count_eq x⟩
  have hsv : ∀ x ∈ s.seq, x ∈ values := fun x hx => hvals x (hperm.mem_iff.mp hx)
  have htype : qsTypeOK values maxLen s = true := by
    simp only [qsTypeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    and_intros
    all_goals first
      | omega
      | (intro x hx; simpa using hsv x hx)
      | (intro x hx; simpa using hvals x hx)
      | (intro I hI; obtain ⟨a, b, c⟩ := hivl I hI; obtain ⟨lo, hi⟩ := I; simp_all)
  refine ⟨?_, htype, ?_⟩
  · -- done: nothing left to sort, so every two positions are in order
    simp only [pCorrect, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
    by_cases hd : s.done = true
    · right
      refine ⟨hms, ?_⟩
      have hU := hdone hd
      simp only [sorted, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      intro i hi
      by_cases e : i + 1 ≥ s.seq.length
      · exact Or.inl e
      · right
        have := hseg (i + 1) (i + 2) (by omega) (by omega) (by omega) (by simp [hU])
        simpa [at1] using this
    · left; simpa using hd
  · -- the spec's Inv: UV is U and the singletons U does not cover
    simp only [qsInv, htype, hms, Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
      List.isEmpty_iff, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_imp, decide_eq_false_iff_not, Nat.not_lt, Prod.forall, Prod.mk.injEq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hd : s.done = true
      · exact Or.inr (hdone hd)
      · exact Or.inl (by simpa using hd)
    · intro a b h
      rcases toUV h with h | ⟨c, _, h2, _, e⟩
      · exact (hivl _ h).2.2
      · simp at e; omega
    · rintro x ⟨a, ha, rfl⟩
      by_cases hc : ∃ K ∈ s.U, In K (a + 1)
      · obtain ⟨K, hK, hin⟩ := hc
        exact ⟨K, Or.inl hK, hin⟩
      · refine ⟨(a + 1, a + 1), Or.inr ⟨a + 1, ⟨⟨a, by omega, rfl⟩, List.any_eq_false.mpr fun K hK h => ?_⟩, rfl⟩,
          Nat.le_refl _, Nat.le_refl _⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hc ⟨K, hK, h⟩
    · intro a b h a2 b2 h2
      by_cases e : a = a2 ∧ b = b2
      · exact Or.inl e
      · right
        intro x _ hx1 hx2 hx3
        have := uv_same hdisj (toUV h) (toUV h2) (x := x) hx1 ⟨hx2, hx3⟩
        simp at this; exact e this
    · intro a b h a2 b2 h2
      by_cases e : a = a2 ∧ b = b2
      · exact Or.inl e
      · right
        rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
        by_cases hin : (a ≤ x' + 1 ∧ x' + 1 ≤ b) ∧ a2 ≤ y' + 1 ∧ y' + 1 ≤ b2
        · by_cases hxy : y' + 1 ≤ x' + 1
          · exact Or.inl fun _ => hxy
          · right
            apply hseg (x' + 1) (y' + 1) (by omega) (by omega) (by omega)
            intro K hK ⟨hk1, hk2⟩
            have e1 := uv_same hdisj (Or.inl hK) (toUV h) hk1 hin.1
            have e2 := uv_same hdisj (Or.inl hK) (toUV h2) hk2 hin.2
            rw [e1] at e2; simp at e2; exact e e2
        · exact Or.inl fun h => absurd h hin

/-- `PCorrect`, `TypeOK` and `Inv` in every reachable state, for every list of values and every maximum
length. -/
theorem quicksort_invariants (values : List Nat) (maxLen : Nat) :
    ∀ s, (quicksort values maxLen).toSpec.Reachable s →
      pCorrect s = true ∧ qsTypeOK values maxLen s = true ∧ qsInv values maxLen s = true := fun s hs =>
  inv_props values maxLen s (invariant _ _ (inv_init values maxLen) (inv_step values maxLen) s hs)

/-- `MCQuicksort.cfg`: values 1..3, sequences of length 1 to 4. -/
theorem MCQuicksort_invariants : ∀ s, (quicksort [1, 2, 3] 4).toSpec.Reachable s →
    pCorrect s = true ∧ qsTypeOK [1, 2, 3] 4 s = true ∧ qsInv [1, 2, 3] 4 s = true :=
  quicksort_invariants [1, 2, 3] 4

/-- info: 'TlaExamples.Proofs.Quicksort.quicksort_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quicksort_invariants

end TlaExamples.Proofs.Quicksort
