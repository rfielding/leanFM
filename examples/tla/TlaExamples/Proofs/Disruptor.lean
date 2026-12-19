import TlaExamples.Disruptor

/-! # Disruptor, one producer: no data races, for any number of readers and any number published

`MCDisruptor_SPMC.cfg` (one writer, three readers, a ring of four slots, at most 10 published; TLC lists
8,496 states) checks `TypeOk` and `NoDataRaces`: no slot is read while it is written, and at most one writer
writes a slot. Both are proved here for every number of readers and with no bound on what is published
(`spmc_invariants`), so for every reachable state of the config's constrained search too, whose states are
among these.

The ring's bookkeeping is exact (`Inv`): a slot's writers are the writer exactly while it writes the slot of
the next sequence, and a slot's readers are exactly the readers reading the sequence after the last one they
read, which lies at or below what is published. The strengthening that rules out a race is the writer's
guard, kept while it writes: every reader has read at least `published - 3`, so a reader reads a sequence
from `published - 2` to `published`, never the slot of `published + 1` four places round the ring. A reader
appends what its slot holds, which some write of a sequence at most `published` filled. -/

namespace TlaExamples.Proofs.Disruptor
set_option linter.unusedSimpArgs false
open LeanFM.Inductive TlaExamples.Disruptor

/-! ## Lists -/

theorem get_set {α} [Inhabited α] (l : List α) (i j : Nat) (v : α) (hj : j < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  rw [getElem!_pos (l.set i v) j (by simpa using hj), getElem!_pos l j hj, List.getElem_set]

theorem ins_mem {x y : Nat} : ∀ {l : List Nat}, y ∈ ins x l ↔ y = x ∨ y ∈ l
  | [] => by simp [ins]
  | z :: zs => by
    unfold ins
    by_cases h1 : x < z
    · simp [h1]
    · by_cases h2 : x = z
      · subst h2; simp
      · simp only [h1, h2, ite_false, List.mem_cons]; rw [ins_mem]; exact or_left_comm

theorem ins_sorted {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· < ·) → (ins x l).Pairwise (· < ·)
  | [] => fun _ => by simp [ins]
  | z :: zs => fun h => by
    rw [List.pairwise_cons] at h
    unfold ins
    by_cases h1 : x < z
    · simp only [h1, ite_true]
      refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons h.1 h.2)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact Nat.lt_trans h1 (h.1 y hy)
    · by_cases h2 : x = z
      · subst h2; simp only [Nat.lt_irrefl, ite_true, ite_false]; exact List.Pairwise.cons h.1 h.2
      · simp only [h1, h2, ite_false]
        refine List.Pairwise.cons (fun y hy => ?_) (ins_sorted h.2)
        rcases ins_mem.mp hy with rfl | hy
        · omega
        · exact h.1 y hy

theorem minI_le : ∀ (acc : Int) (t : List Int), t.foldl min acc ≤ acc ∧ ∀ y ∈ t, t.foldl min acc ≤ y
  | acc, [] => by simp
  | acc, z :: zs => by
    obtain ⟨h1, h2⟩ := minI_le (min acc z) zs
    refine ⟨by simp only [List.foldl_cons]; omega, fun y hy => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact h2 y hy

theorem le_of_minI {l : List Int} {x : Int} (h : minI l ≥ x) : ∀ y ∈ l, x ≤ y := by
  intro y hy
  cases l with
  | nil => simp at hy
  | cons a t =>
    have := minI_le a t
    simp only [minI, List.headD_cons, List.foldl_cons, Int.min_self] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := this.2 y hy; omega

theorem indexOf_lt (x : Int) : indexOf x < 4 := by simp only [indexOf, size]; omega

theorem indexOf_eq {x y : Int} (h : indexOf x = indexOf y) : x % 4 = y % 4 := by
  simp only [indexOf, size] at h; omega

/-! ## The invariant -/

structure Inv (nr : Nat) (s : Spmc) : Prop where
  ls : s.ring.slots.length = 4
  lrd : s.ring.readers.length = 4
  lwr : s.ring.writers.length = 4
  lread : s.read.length = nr
  lpcW : s.pcW.length = 1
  lpcR : s.pcR.length = nr
  lcons : s.consumed.length = nr
  pub : -1 ≤ s.published
  rd : ∀ r < nr, -1 ≤ s.read[r]! ∧ s.read[r]! ≤ s.published ∧ (s.pcR[r]! = true → s.read[r]! + 1 ≤ s.published)
  wr : s.pcW[0]! = true → ∀ r < nr, s.published + 1 - 4 ≤ s.read[r]!
  wslot : ∀ i < 4, s.ring.writers[i]! = if s.pcW[0]! = true ∧ indexOf (s.published + 1) = i then [0] else []
  wsome : s.pcW[0]! = true → (s.ring.slots[indexOf (s.published + 1)]!).isSome
  rsorted : ∀ i < 4, s.ring.readers[i]!.Pairwise (· < ·)
  rmem : ∀ i < 4, ∀ r, r ∈ s.ring.readers[i]! ↔ (r < nr ∧ s.pcR[r]! = true ∧ indexOf (s.read[r]! + 1) = i)
  sval : ∀ i < 4, ∀ v, s.ring.slots[i]! = some v → 0 ≤ v
  sfill : ∀ i : Nat, i < 4 → (i : Int) ≤ s.published → (s.ring.slots[i]!).isSome
  cons : ∀ r < nr, ∀ v ∈ s.consumed[r]!, v.any (· ≥ 0) = true

theorem inv_init (nr : Nat) : ∀ s ∈ (spmc nr).init, Inv nr s := by
  intro s hs
  simp only [spmc, List.mem_singleton] at hs
  subst hs
  refine ⟨by simp [Ring.init, indices, size], by simp [Ring.init, indices, size], by simp [Ring.init, indices, size],
    by simp, by simp, by simp, by simp, by simp, fun r hr => ?_, fun h => by simp at h, fun i hi => ?_,
    fun h => by simp at h, fun i hi => ?_, fun i hi r => ?_, fun i hi v h => ?_, fun i hi h => by simp at h; omega,
    fun r hr v hv => ?_⟩
  · simp [List.getElem?_range, hr]
  · simp [Ring.init, indices, size, List.getElem?_range, hi]
  · simp [Ring.init, indices, size, List.getElem?_range, hi]
  · simp [Ring.init, indices, size, List.getElem?_range, hi]
    intro hr; simp [List.getElem?_range, hr]
  · simp [Ring.init, indices, size, List.getElem?_range, hi] at h
  · simp [List.getElem?_range, hr] at hv


theorem mem_read {s : Spmc} {nr : Nat} (hs : Inv nr s) {r : Nat} (hr : r < nr) : s.read[r]! ∈ s.read := by
  rw [getElem!_pos s.read r (by rw [hs.lread]; exact hr)]; exact List.getElem_mem _

theorem step_beginWrite (nr : Nat) (s : Spmc) (hs : Inv nr s) (hg : minI s.read ≥ s.published + 1 - (size : Int))
    (hw : s.pcW[0]! = false) :
    Inv nr { s with pcW := s.pcW.set 0 true, ring := s.ring.write (indexOf (s.published + 1)) 0 (s.published + 1) } := by
  obtain ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, _, wslot, _, rsorted, rmem, sval, sfill, cons⟩ := hs
  have hi0 := indexOf_lt (s.published + 1)
  have pw : (s.pcW.set 0 true)[0]! = true := by rw [get_set _ _ _ _ (by omega)]; simp
  refine ⟨by simp [Ring.write, ls], lrd, by simp [Ring.write, lwr], lread, by simp [lpcW], lpcR, lcons, pub, rd,
    fun _ r hr => ?_, fun j hj => ?_, fun _ => ?_, rsorted, rmem, fun j hj v hv => ?_, fun j hj hp => ?_, cons⟩
  · have := le_of_minI hg _ (mem_read ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, fun h => by simp [hw] at h,
      wslot, fun h => by simp [hw] at h, rsorted, rmem, sval, sfill, cons⟩ hr)
    simp only [size] at this; simpa using this
  · simp only [Ring.write]
    rw [pw, get_set _ _ _ _ (by omega)]
    have := wslot j hj
    simp only [hw, Bool.false_eq_true, false_and, ite_false] at this
    by_cases e : indexOf (s.published + 1) = j
    · subst e; simp [this, ins]
    · simp [e, this]
  · simp only [Ring.write]; rw [get_set _ _ _ _ (by omega)]; simp
  · simp only [Ring.write] at hv; rw [get_set _ _ _ _ (by omega)] at hv
    split at hv
    · simp at hv; omega
    · exact sval j hj v hv
  · simp only [Ring.write]; rw [get_set _ _ _ _ (by omega)]
    split
    · simp
    · exact sfill j hj hp

theorem step_endWrite (nr : Nat) (s : Spmc) (hs : Inv nr s) (hw : s.pcW[0]! = true) :
    Inv nr { s with
      pcW := s.pcW.set 0 false, ring := s.ring.endWrite (indexOf (s.published + 1)) 0,
      published := s.published + 1 } := by
  obtain ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, _, wslot, wsome, rsorted, rmem, sval, sfill, cons⟩ := hs
  have hi0 := indexOf_lt (s.published + 1)
  have pw : (s.pcW.set 0 false)[0]! = false := by rw [get_set _ _ _ _ (by omega)]; simp
  refine ⟨ls, lrd, by simp [Ring.endWrite, lwr], lread, by simp [lpcW], lpcR, lcons,
    by show -1 ≤ s.published + 1; omega, fun r hr => ?_,
    fun h => by simp [pw] at h, fun j hj => ?_, fun h => by simp [pw] at h, rsorted, rmem, sval,
    fun j hj hp => ?_, cons⟩
  · have := rd r hr; simp only; omega
  · simp only [Ring.endWrite]
    rw [pw, get_set _ _ _ _ (by omega)]
    have := wslot j hj
    simp only [hw, true_and] at this
    by_cases e : indexOf (s.published + 1) = j
    · subst e; simp [this]
    · simp [e, this]
  · simp only at hp
    by_cases e : (j : Int) ≤ s.published
    · exact sfill j hj e
    · have : indexOf (s.published + 1) = j := by simp only [indexOf, size]; omega
      rw [← this]; exact wsome hw

theorem step_beginRead (nr : Nat) (s : Spmc) (hs : Inv nr s) (r0 : Nat) (hr0 : r0 < nr)
    (hg : s.published ≥ s.read[r0]! + 1) (hp : s.pcR[r0]! = false) :
    Inv nr { s with
      pcR := s.pcR.set r0 true, ring := s.ring.beginRead (indexOf (s.read[r0]! + 1)) r0,
      consumed := s.consumed.set r0 (s.consumed[r0]! ++ [s.ring.slots[indexOf (s.read[r0]! + 1)]!]) } := by
  obtain ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, wr, wslot, wsome, rsorted, rmem, sval, sfill, cons⟩ := hs
  have hir := indexOf_lt (s.read[r0]! + 1)
  have gp : ∀ r < nr, (s.pcR.set r0 true)[r]! = if r0 = r then true else s.pcR[r]! := fun r hr =>
    get_set _ _ _ _ (by omega)
  refine ⟨ls, by simp [Ring.beginRead, lrd], lwr, lread, lpcW, by simp [lpcR], by simp [lcons], pub,
    fun r hr => ?_, wr, wslot, wsome, fun j hj => ?_, fun j hj r => ?_, sval, sfill, fun r hr v hv => ?_⟩
  · rw [gp r hr]; have := rd r hr
    split
    · subst r; exact ⟨this.1, this.2.1, fun _ => by omega⟩
    · exact this
  · simp only [Ring.beginRead]; rw [get_set _ _ _ _ (by omega)]
    split
    · subst j; exact ins_sorted (rsorted _ hir)
    · exact rsorted j hj
  · simp only [Ring.beginRead]; rw [get_set _ _ _ _ (by omega), apply_ite (r ∈ ·), ins_mem]
    have := rmem j hj r
    by_cases hr : r < nr
    · rw [gp r hr]
      by_cases e1 : r0 = r
      · subst e1
        have hn : r0 ∉ s.ring.readers[j]! := fun h => by
          have := ((rmem j hj r0).mp h).2.1; rw [hp] at this; simp at this
        by_cases e2 : indexOf (s.read[r0]! + 1) = j
        · simp only [e2, ite_true, true_or, hr, true_and, iff_self]
        · simp only [e2, ite_false, hn, hr, true_and, ite_true, ↓reduceIte, and_false, iff_self]
      · have e1' : r ≠ r0 := Ne.symm e1
        by_cases e2 : indexOf (s.read[r0]! + 1) = j
        · simp only [e2, ite_true, e1, ite_false, e1', false_or]; exact this
        · simp only [e2, ite_false, e1]; exact this
    · have hn : r ∉ s.ring.readers[j]! := fun h => hr ((rmem j hj r).mp h).1
      have e1' : r ≠ r0 := by omega
      by_cases e2 : indexOf (s.read[r0]! + 1) = j
      · simp only [e2, ite_true, e1', hn, hr, false_or, false_and, iff_self]
      · simp only [e2, ite_false, hn, hr, false_and, iff_self]
  · rw [get_set _ _ _ _ (by omega)] at hv
    split at hv
    · subst r
      rcases List.mem_append.mp hv with hv | hv
      · exact cons r0 hr0 v hv
      · simp only [List.mem_singleton] at hv; subst hv
        have hle : ((indexOf (s.read[r0]! + 1) : Nat) : Int) ≤ s.published := by
          have := rd r0 hr0; simp only [indexOf, size]; omega
        have hsome := sfill _ hir hle
        cases e : s.ring.slots[indexOf (s.read[r0]! + 1)]! with
        | none => rw [e] at hsome; simp at hsome
        | some v => have := sval _ hir v e; simp; omega
    · exact cons r hr v hv

theorem step_endRead (nr : Nat) (s : Spmc) (hs : Inv nr s) (r0 : Nat) (hr0 : r0 < nr) (hp : s.pcR[r0]! = true) :
    Inv nr { s with
      pcR := s.pcR.set r0 false, ring := s.ring.endRead (indexOf (s.read[r0]! + 1)) r0,
      read := s.read.set r0 (s.read[r0]! + 1) } := by
  obtain ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, wr, wslot, wsome, rsorted, rmem, sval, sfill, cons⟩ := hs
  have hir := indexOf_lt (s.read[r0]! + 1)
  have gp : ∀ r < nr, (s.pcR.set r0 false)[r]! = if r0 = r then false else s.pcR[r]! := fun r hr =>
    get_set _ _ _ _ (by omega)
  have gr : ∀ r < nr, (s.read.set r0 (s.read[r0]! + 1))[r]! = if r0 = r then s.read[r0]! + 1 else s.read[r]! :=
    fun r hr => get_set _ _ _ _ (by omega)
  refine ⟨ls, by simp [Ring.endRead, lrd], lwr, by simp [lread], lpcW, by simp [lpcR], lcons, pub,
    fun r hr => ?_, fun h r hr => ?_, wslot, wsome, fun j hj => ?_, fun j hj r => ?_, sval, sfill, cons⟩
  · dsimp only; rw [gp r hr, gr r hr]; have := rd r hr; have h0 := rd r0 hr0
    split
    · subst r; exact ⟨by omega, h0.2.2 hp, fun h => by simp at h⟩
    · exact this
  · dsimp only; rw [gr r hr]; have := wr h r hr
    split
    · subst r; omega
    · exact this
  · simp only [Ring.endRead]; rw [get_set _ _ _ _ (by omega)]
    split
    · exact (rsorted _ hir).sublist (List.erase_sublist)
    · exact rsorted j hj
  · simp only [Ring.endRead]; rw [get_set _ _ _ _ (by omega)]
    have := rmem j hj r
    have nd : (s.ring.readers[indexOf (s.read[r0]! + 1)]!).Nodup := (rsorted _ hir).imp Nat.ne_of_lt
    by_cases hr : r < nr
    · rw [gp r hr, gr r hr]
      by_cases e1 : r0 = r
      · subst e1
        simp only [ite_true, Bool.false_eq_true, false_and, and_false, iff_false]
        by_cases e2 : indexOf (s.read[r0]! + 1) = j
        · simp only [e2, ite_true]
          rw [← e2]; intro h; exact (nd.mem_erase_iff.mp h).1 rfl
        · simp only [e2, ite_false]
          intro h; exact e2 ((rmem j hj r0).mp h).2.2
      · simp only [e1, ite_false]
        by_cases e2 : indexOf (s.read[r0]! + 1) = j
        · simp only [e2, ite_true]
          rw [List.mem_erase_of_ne (Ne.symm e1)]; exact this
        · simp only [e2, ite_false]; exact this
    · have hn : r ∉ s.ring.readers[j]! := fun h => hr ((rmem j hj r).mp h).1
      simp only [hr, false_and, iff_false]
      by_cases e2 : indexOf (s.read[r0]! + 1) = j
      · simp only [e2, ite_true]; exact fun h => hn (List.mem_of_mem_erase h)
      · simp only [e2, ite_false]; exact hn

theorem inv_step (nr : Nat) : ∀ a ∈ (spmc nr).actions, ∀ s, Inv nr s → ∀ t ∈ a.2 s, Inv nr t := by
  intro a ha s hs t ht
  simp only [spmc, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · simp only [List.filterMap_cons, List.filterMap_nil] at ht
    by_cases hg : minI s.read ≥ s.published + 1 - ↑size ∧ (!s.pcW[0]!) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at ht; simp only [List.mem_singleton] at ht; subst ht
      exact step_beginWrite nr s hs hg.1 (by simpa using hg.2)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at ht; simp at ht
  · simp only [List.filterMap_cons, List.filterMap_nil] at ht
    by_cases hg : s.pcW[0]! = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at ht; simp only [List.mem_singleton] at ht; subst ht
      exact step_endWrite nr s hs hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at ht; simp at ht
  · simp only [List.mem_filterMap, List.mem_range] at ht
    obtain ⟨r, hr, ht⟩ := ht
    by_cases hg : s.published ≥ s.read[r]! + 1 ∧ (!s.pcR[r]!) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at ht; simp only [Option.some.injEq] at ht; subst ht
      exact step_beginRead nr s hs r hr hg.1 (by simpa using hg.2)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at ht; simp at ht
  · simp only [List.mem_filterMap, List.mem_range] at ht
    obtain ⟨r, hr, ht⟩ := ht
    by_cases hg : s.pcR[r]! = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at ht; simp only [Option.some.injEq] at ht; subst ht
      exact step_endRead nr s hs r hr hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at ht; simp at ht
theorem mem4 {α} [Inhabited α] {l : List α} (hl : l.length = 4) {x : α} (hx : x ∈ l) : ∃ i < 4, l[i]! = x := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, by omega, by rw [getElem!_pos l i hi]; exact e⟩

/-- What the invariant gives: `TypeOk` and `NoDataRaces`. -/
theorem inv_props (nr : Nat) (s : Spmc) (h : Inv nr s) :
    spmcTypeOk nr s = true ∧ s.ring.noDataRaces = true := by
  obtain ⟨ls, lrd, lwr, lread, lpcW, lpcR, lcons, pub, rd, wr, wslot, wsome, rsorted, rmem, sval, sfill, cons⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [spmcTypeOk, Ring.typeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun l hl r hr => ?_, fun l hl w hw => ?_⟩, fun l hl v hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem4 lrd hl
      exact ((rmem i hi r).mp hr).1
    · obtain ⟨i, hi, rfl⟩ := mem4 lwr hl
      rw [wslot i hi] at hw
      split at hw
      · simp at hw; omega
      · simp at hw
    · obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp hl
      have := cons r (by omega) v (by rw [getElem!_pos s.consumed r hr, e]; exact hv)
      exact this
  · simp only [Ring.noDataRaces, indices, size, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    intro i hi
    rw [wslot i hi]
    split
    · rename_i hc
      refine ⟨Or.inl ?_, by simp⟩
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      intro r hr
      obtain ⟨hr, hp, he⟩ := (rmem i hi r).mp hr
      have h1 := rd r hr
      have h2 := wr hc.1 r hr
      have h3 := h1.2.2 hp
      have := indexOf_eq (he.trans hc.2.symm)
      omega
    · exact ⟨Or.inr rfl, by simp⟩

/-- `TypeOk` and `NoDataRaces` in every reachable state of the one-producer disruptor, for every number of
readers and with no bound on the sequences published. -/
theorem spmc_invariants (nr : Nat) :
    ∀ s, (spmc nr).toSpec.Reachable s → spmcTypeOk nr s = true ∧ s.ring.noDataRaces = true := fun s hs =>
  inv_props nr s (invariant _ _ (inv_init nr) (inv_step nr) s hs)

/-- info: 'TlaExamples.Proofs.Disruptor.spmc_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spmc_invariants

end TlaExamples.Proofs.Disruptor
