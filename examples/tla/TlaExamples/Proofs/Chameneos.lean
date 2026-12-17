import TlaExamples.Chameneos

/-! # Chameneos: TypeOK and SumMet proved for any number of meetings and chameneoses

Chameneos.cfg fixes `N = 4` meetings and `M = 4` chameneoses. The transliteration reads `N` and
`M` as definitions, so here `specOf n m` is the same search with them as parameters (`spec` is
`specOf N M` by `rfl`), and the theorem holds for every `n` and `m`.

`SumMet` (when `N` meetings happened, the chameneoses count `2 * N` meetings between them) is not
inductive alone: it only speaks of the last meeting. The strengthening is the conservation law
behind it, the sum of the meeting counts is `2 * numMeetings` in every state, since a meeting adds
one to each of two *different* chameneoses (`cid ≠ meetingPlace`) and fading adds nothing. Proving
that needs the meeting place to be a real chameneos (`1 ≤ meetingPlace ≤ m` when not empty) so
both writes land in the list. `TypeOK` needs each chameneos's count bounded by `numMeetings`,
which is bounded by `n`. -/

namespace TlaExamples.Proofs.Chameneos
open LeanFM.Inductive TlaExamples.Chameneos

/-- `meet` with the number of meetings `n` as a parameter. -/
def meetOf (n : Nat) (s : St) (cid : Nat) : List St :=
  if s.meetingPlace = 0 then
    if s.numMeetings < n then [{ s with meetingPlace := cid }]
    else [{ s with cham := setAt s.cham (cid - 1) (faded, met s cid) }]
  else if s.meetingPlace ≠ cid then
    let mp := s.meetingPlace
    let nc := complement (col s cid) (col s mp)
    let ch := setAt (setAt s.cham (cid - 1) (nc, met s cid + 1)) (mp - 1) (nc, met s mp + 1)
    [{ cham := ch, meetingPlace := 0, numMeetings := s.numMeetings + 1 }]
  else []

/-- `spec` with `N` meetings and `M` chameneoses as parameters. -/
def specOf (n m : Nat) : Search St where
  init := (colorings m).map fun l => ⟨l, 0, 0⟩
  actions := (List.range m).map fun i =>
    (s!"Meet({i + 1})", fun s => if col s (i + 1) ≠ faded then meetOf n s (i + 1) else [])
  key := fun s => s!"{s.cham},{s.meetingPlace},{s.numMeetings}"

theorem spec_eq : spec = specOf N M := rfl

/-- The strengthened invariant. -/
structure Inv (n m : Nat) (s : St) : Prop where
  len : s.cham.length = m
  color : ∀ p ∈ s.cham, p.1 ≤ 3
  count : ∀ p ∈ s.cham, p.2 ≤ s.numMeetings
  meetings : s.numMeetings ≤ n
  place : s.meetingPlace ≤ m
  sum : (s.cham.map Prod.snd).sum = 2 * s.numMeetings
  placed : s.meetingPlace ≠ 0 → s.numMeetings < n

theorem colorings_spec : ∀ k l, l ∈ colorings k → l.length = k ∧ ∀ p ∈ l, p.1 ≤ 3 ∧ p.2 = 0
  | 0, l, h => by simp [colorings] at h; simp [h]
  | k + 1, l, h => by
    simp only [colorings, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    obtain ⟨l', hl', c, hc, rfl⟩ := h
    have := colorings_spec k l' hl'
    refine ⟨by simp [this.1], ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · (try simp at hc); omega
    · exact this.2 p hp

/-- Setting entry `i` changes the sum of the counts by the new count less the old. -/
theorem sum_set (l : List (Nat × Nat)) (i : Nat) (v : Nat × Nat) (h : i < l.length) :
    ((l.set i v).map Prod.snd).sum + (l.getD i (0, 0)).2 = (l.map Prod.snd).sum + v.2 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp; omega
    | succ i => simp at h ⊢; have := ih i (by omega); simp at this; omega

theorem mem_set_of (l : List (Nat × Nat)) (i : Nat) (v : Nat × Nat) (P : Nat × Nat → Prop)
    (hl : ∀ p ∈ l, P p) (hv : P v) : ∀ p ∈ l.set i v, P p := by
  intro p hp
  rcases List.mem_or_eq_of_mem_set hp with h | h
  · exact hl p h
  · exact h ▸ hv

theorem getD_mem (l : List (Nat × Nat)) (i : Nat) (h : i < l.length) : l.getD i (0, 0) ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem complement_le (a b : Nat) (ha : a ≤ 3) : complement a b ≤ 3 := by
  unfold complement; split <;> omega

theorem met_le (n m : Nat) (s : St) (hs : Inv n m s) (c : Nat) (h : c - 1 < s.cham.length) :
    met s c ≤ s.numMeetings := hs.count _ (getD_mem _ _ h)

theorem col_le (n m : Nat) (s : St) (hs : Inv n m s) (c : Nat) (h : c - 1 < s.cham.length) :
    col s c ≤ 3 := hs.color _ (getD_mem _ _ h)

theorem inv_step (n m : Nat) (s : St) (hs : Inv n m s) (cid : Nat) (h1 : 1 ≤ cid) (h2 : cid ≤ m) :
    ∀ t ∈ meetOf n s cid, Inv n m t := by
  intro t ht
  have hcid : cid - 1 < s.cham.length := by rw [hs.len]; omega
  unfold meetOf at ht
  split at ht
  · split at ht <;> simp only [List.mem_singleton] at ht <;> subst ht
    · exact ⟨hs.len, hs.color, hs.count, hs.meetings, h2, hs.sum, fun _ => by assumption⟩
    · refine ⟨by simp [setAt, hs.len], mem_set_of _ _ _ _ hs.color (by simp [faded]),
        mem_set_of _ _ _ _ hs.count (met_le n m s hs cid hcid), hs.meetings, hs.place, ?_,
        fun h => absurd ‹s.meetingPlace = 0› h⟩
      have := sum_set s.cham (cid - 1) (faded, met s cid) hcid
      have hsum := hs.sum
      show ((s.cham.set (cid - 1) (faded, met s cid)).map Prod.snd).sum = 2 * s.numMeetings
      unfold met at this ⊢
      omega
  · split at ht
    · simp only [List.mem_singleton] at ht; subst ht
      rename_i hmp hne
      have hmp' : s.meetingPlace - 1 < s.cham.length := by have := hs.place; rw [hs.len]; omega
      have hne' : cid - 1 ≠ s.meetingPlace - 1 := by omega
      have hc1 := col_le n m s hs cid hcid
      have hk1 := met_le n m s hs cid hcid
      have hk2 := met_le n m s hs s.meetingPlace hmp'
      have hpl := hs.placed hmp
      have hlen1 : (setAt s.cham (cid - 1) (complement (col s cid) (col s s.meetingPlace), met s cid + 1)).length = s.cham.length := by simp [setAt]
      refine ⟨by simp [setAt, hs.len], ?_, ?_, show s.numMeetings + 1 ≤ n by omega, by simp, ?_, by simp⟩
      · exact mem_set_of _ _ _ _ (mem_set_of _ _ _ _ hs.color (complement_le _ _ hc1))
          (complement_le _ _ hc1)
      · have hc : ∀ p ∈ s.cham, p.2 ≤ s.numMeetings + 1 := fun p hp => by have := hs.count p hp; omega
        exact mem_set_of _ _ _ _ (mem_set_of _ _ _ _ hc (show met s cid + 1 ≤ s.numMeetings + 1 by omega))
          (show met s s.meetingPlace + 1 ≤ s.numMeetings + 1 by omega)
      · generalize hnc : complement (col s cid) (col s s.meetingPlace) = nc
        have e1 := sum_set s.cham (cid - 1) (nc, met s cid + 1) hcid
        have e2 := sum_set (s.cham.set (cid - 1) (nc, met s cid + 1))
          (s.meetingPlace - 1) (nc, met s s.meetingPlace + 1) (by simp; exact hmp')
        have e3 : (s.cham.set (cid - 1) (nc, met s cid + 1)).getD (s.meetingPlace - 1) (0, 0)
            = s.cham.getD (s.meetingPlace - 1) (0, 0) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne']
        rw [e3] at e2
        have hsum := hs.sum
        show (((s.cham.set (cid - 1) (nc, met s cid + 1)).set (s.meetingPlace - 1)
          (nc, met s s.meetingPlace + 1)).map Prod.snd).sum = 2 * (s.numMeetings + 1)
        unfold met at e1 e2 ⊢
        omega
    · simp at ht

/-- `TypeOK` and `SumMet` with `n` meetings and `m` chameneoses. -/
def typeOKOf (n m : Nat) (s : St) : Bool :=
  s.cham.length = m && s.cham.all (fun (c, k) => c ≤ 3 && k ≤ n) && s.meetingPlace ≤ m

def sumMetOf (n : Nat) (s : St) : Bool :=
  s.numMeetings ≠ n || (s.cham.map (·.2)).sum = 2 * n

theorem inv_reachable (n m : Nat) : ∀ s, (specOf n m).toSpec.Reachable s → Inv n m s := by
  apply invariant
  · intro s hs
    simp only [specOf, List.mem_map] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    have := colorings_spec m l hl
    refine ⟨this.1, fun p hp => (this.2 p hp).1, fun p hp => by simp [(this.2 p hp).2],
      Nat.zero_le _, Nat.zero_le _, ?_, fun h => absurd rfl h⟩
    show (l.map Prod.snd).sum = 0
    have h0 : ∀ p ∈ l, p.2 = 0 := fun p hp => (this.2 p hp).2
    clear this hl
    induction l with
    | nil => rfl
    | cons a l ih => simp_all
  · intro a ha s hs t ht
    simp only [specOf, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    simp only at ht
    split at ht
    · exact inv_step n m s hs (i + 1) (by omega) (by omega) t ht
    · simp at ht

/-- Chameneos.cfg, for every number of meetings `n` and chameneoses `m`: `TypeOK` and `SumMet` in
every reachable state of `specOf n m`. -/
theorem Chameneos_invariants_all (n m : Nat) :
    ∀ s, (specOf n m).toSpec.Reachable s → typeOKOf n m s = true ∧ sumMetOf n s = true := by
  intro s h
  have hs := inv_reachable n m s h
  constructor
  · simp only [typeOKOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hs.len, fun p hp => ?_⟩, hs.place⟩
    have := hs.color p hp; have := hs.count p hp; have := hs.meetings
    obtain ⟨c, k⟩ := p
    (try simp only at *); (try simp only [Bool.and_eq_true, decide_eq_true_eq]); omega
  · simp only [sumMetOf, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hn : s.numMeetings = n
    · exact Or.inr (hn ▸ hs.sum)
    · exact Or.inl hn

/-- Chameneos.cfg (`N = 4`, `M = 4`): `TypeOK` and `SumMet` in every reachable state of `spec`. -/
theorem Chameneos_invariants : ∀ s, spec.toSpec.Reachable s → typeOK s = true ∧ sumMet s = true :=
  spec_eq ▸ Chameneos_invariants_all N M

/-- info: 'TlaExamples.Proofs.Chameneos.Chameneos_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chameneos_invariants

end TlaExamples.Proofs.Chameneos
