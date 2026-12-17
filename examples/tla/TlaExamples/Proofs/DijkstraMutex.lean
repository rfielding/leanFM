import TlaExamples.DijkstraMutex

/-! # Dijkstra's mutual exclusion, for every number of processes

The toolbox model `LSpec-model/MC.cfg` checks `MutualExclusion` with 3 processes (90,882 states);
`Safety-4-processors` (33 million states) is too large for the search. Here it holds for every
number of processes `n`.

Mutual exclusion is not inductive by itself: two processes may each be one step from the critical
section. The strengthening says who has *got past* whom: `i` has got past `j` (`Past s i j`) when
`i` is in the critical section, or in its last loop (`Li4b`) having already looked at `j`. The
invariant (`Inv`) is that no two processes have got past each other, together with the fact
that a process's `c` is false from `Li4a` until `Li5` (`cFalse`). Why it is kept:

* `i` passes `j` in its loop only when `c[j]` is true, so `j` is not past anyone (`cFalse`);
* `j` starting its loop (`Li4a`) puts `i` back in the set it has to look at, so it is past no one;
* `i` entering the critical section was already past everyone (its set was empty), and nobody
  was past it.

Each step of process `p` changes `pc`, `c` and `temp` only at `p`, so `Past` between two other
processes does not change; `inv_frame` says this once, and each step proves only what it does at
`p`. The proof is by hand through `LeanFM.Inductive.invariant`, since the invariant quantifies
over pairs of processes and the step reads `temp` through a match. The PROPERTY `DeadlockFreedom`
is temporal and not stated here.
-/

namespace TlaExamples.Proofs.DijkstraMutex
open LeanFM.Inductive TlaExamples.DijkstraMutex

/-- Where process `i` is (`ncs` for one that is not there). -/
def pcAt (s : St) (i : Nat) : Pc := s.pc.getD i .ncs
/-- Process `i`'s `c`. -/
def cAt (s : St) (i : Nat) : Bool := s.c.getD i true
/-- The processes `i` still has to look at in its loop at `Li4b`. -/
def tset (s : St) (i : Nat) : List Nat := match s.temp.getD i .dflt with | .set ps => ps | _ => []
/-- `i` has got past `j`: it is in the critical section, or in its last loop with `j` already looked at. -/
def Past (s : St) (i j : Nat) : Prop := (pcAt s i = .li4b ∧ j ∉ tset s i) ∨ pcAt s i = .cs
/-- The labels where a process's `c` is false. -/
def Crit (q : Pc) : Prop := q = .li4b ∨ q = .cs ∨ q = .li5

/-- The inductive invariant. -/
structure Inv (n : Nat) (s : St) : Prop where
  pcLen : s.pc.length = n
  cLen : s.c.length = n
  tempLen : s.temp.length = n
  cFalse : ∀ i, Crit (pcAt s i) → cAt s i = false
  excl : ∀ i j, i ≠ j → Past s i j → ¬ Past s j i

theorem getD_set_ne {α} (l : List α) (p i : Nat) (v d : α) (h : i ≠ p) : (l.set p v).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem getD_set_eq {α} (l : List α) (p : Nat) (v d : α) (h : p < l.length) : (l.set p v).getD p d = v := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A step of process `p` that moves it to `l` and changes `c` and `temp` at most at `p` keeps the
invariant, given what it does at `p`. -/
theorem inv_frame {n : Nat} {s t : St} {p : Nat} {l : Pc} (h : Inv n s) (hp : p < n)
    (hpc : t.pc = s.pc.set p l) (hc : t.c.length = n) (htl : t.temp.length = n)
    (hco : ∀ i, i ≠ p → cAt t i = cAt s i) (hto : ∀ i, i ≠ p → tset t i = tset s i)
    (hcp : Crit l → cAt t p = false) (hP : ∀ j, j ≠ p → Past t p j → ¬ Past s j p) : Inv n t := by
  have hpcp : pcAt t p = l := by simp only [pcAt, hpc]; exact getD_set_eq _ _ _ _ (by rw [h.pcLen]; exact hp)
  have hpco : ∀ i, i ≠ p → pcAt t i = pcAt s i := fun i hi => by simp only [pcAt, hpc]; exact getD_set_ne _ _ _ _ _ hi
  have hPo : ∀ i j, i ≠ p → (Past t i j ↔ Past s i j) := fun i j hi => by
    simp only [Past, hpco i hi, hto i hi]
  refine ⟨by simp [hpc, h.pcLen], hc, htl, fun i hi => ?_, fun i j hij hi hj => ?_⟩
  · by_cases hip : i = p
    · subst hip; exact hcp (hpcp ▸ hi)
    · rw [hco i hip]; exact h.cFalse i (hpco i hip ▸ hi)
  · by_cases hip : i = p
    · subst hip; exact hP j (Ne.symm hij) hi ((hPo j i (Ne.symm hij)).mp hj)
    · by_cases hjp : j = p
      · subst hjp; exact hP i hip hj ((hPo i j hip).mp hi)
      · exact h.excl i j hij ((hPo i j hip).mp hi) ((hPo j i hjp).mp hj)


/-- A step that leaves `p` outside its last loop and the critical section: nothing to show of `Past`. -/
theorem inv_quiet {n : Nat} {s t : St} {p : Nat} {l : Pc} (h : Inv n s) (hp : p < n)
    (hpc : t.pc = s.pc.set p l) (hc : t.c.length = n) (htl : t.temp.length = n)
    (hco : ∀ i, i ≠ p → cAt t i = cAt s i) (hto : ∀ i, i ≠ p → tset t i = tset s i)
    (hcp : Crit l → cAt t p = false) (h4 : l ≠ .li4b) (hcs : l ≠ .cs) : Inv n t := by
  refine inv_frame h hp hpc hc htl hco hto hcp fun j _ hj => ?_
  have : pcAt t p = l := by simp only [pcAt, hpc]; exact getD_set_eq _ _ _ _ (by rw [h.pcLen]; exact hp)
  rcases hj with ⟨hj, -⟩ | hj <;> rw [this] at hj <;> contradiction

/-- A process outside `0 .. n-1` is nowhere, so it has got past no one. -/
theorem not_past_out {n : Nat} {s : St} (h : Inv n s) {j : Nat} (hj : n ≤ j) (p : Nat) : ¬ Past s j p := by
  have : pcAt s j = .ncs := by simp [pcAt, List.getD_eq_getElem?_getD, h.pcLen, hj]
  simp [Past, this]

theorem cAt_set_ne (s : St) (p : Nat) (v : Bool) (i : Nat) (hi : i ≠ p) :
    cAt { s with c := s.c.set p v } i = cAt s i := getD_set_ne _ _ _ _ _ hi

theorem tset_set_ne (s : St) (p : Nat) (v : Temp) (i : Nat) (hi : i ≠ p) :
    tset { s with temp := s.temp.set p v } i = tset s i := by
  simp only [tset]; rw [getD_set_ne _ _ _ _ _ hi]

theorem inv_init (n : Nat) : ∀ s ∈ (spec n).init, Inv n s := by
  simp only [spec, List.mem_map, List.mem_range]
  rintro s ⟨k, -, rfl⟩
  refine ⟨by simp, by simp, by simp, fun i hi => ?_, fun i j _ hi => ?_⟩
  · exfalso
    simp only [Crit, pcAt, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hi
    split at hi <;> simp at hi
  · exfalso
    simp only [Past, pcAt, tset, List.getD_eq_getElem?_getD, List.getElem?_replicate] at hi
    split at hi <;> simp at hi

/-- The loop at `Li4b` over the processes `T` still to look at: done, it enters the critical
section; otherwise it looks at some `j' ∈ T`, back to `Li1` if `c[j']` is false. -/
theorem inv_li4b {n : Nat} {s t : St} {p : Nat} (h : Inv n s) (hp : p < n) (hq : pcAt s p = .li4b)
    (T : List Nat) (hT : tset s p = T)
    (ht : t ∈ if T.isEmpty = true then [{ s with pc := s.pc.set p .cs }]
      else T.map fun j => ({ s with
        pc := s.pc.set p (if (!s.c.getD j true) = true then Pc.li1 else Pc.li4b)
        temp := s.temp.set p (.set (T.erase j)) } : St)) : Inv n t := by
  have hcp : cAt s p = false := h.cFalse p (by rw [hq]; left; rfl)
  split at ht
  · rename_i hE
    simp only [List.mem_singleton] at ht; subst ht
    refine inv_frame h hp rfl h.cLen h.tempLen (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => hcp) fun j hj _ => ?_
    refine h.excl p j (Ne.symm hj) (Or.inl ⟨hq, ?_⟩)
    rw [hT]; simp at hE; simp [hE]
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp ht
    cases hcj : s.c.getD j' true
    · exact inv_quiet (l := .li1) h hp (by simp) h.cLen (by simp [h.tempLen]) (fun _ _ => rfl)
        (fun i hi => tset_set_ne s p _ i hi) (fun hc => by simp [Crit] at hc) (by simp) (by simp)
    · refine inv_frame (l := .li4b) h hp (by simp) h.cLen (by simp [h.tempLen]) (fun _ _ => rfl)
        (fun i hi => tset_set_ne s p _ i hi) (fun _ => hcp) fun j hj hpast => ?_
      have hlen : p < s.temp.length := by rw [h.tempLen]; exact hp
      have hplen : p < s.pc.length := by rw [h.pcLen]; exact hp
      have hjT : j ∉ T.erase j' := by
        rcases hpast with ⟨-, hj⟩ | hc
        · simp only [tset] at hj; rw [getD_set_eq _ _ _ _ hlen] at hj; exact hj
        · simp only [pcAt] at hc; rw [getD_set_eq _ _ _ _ hplen] at hc; simp at hc
      by_cases hjj : j = j'
      · subst hjj
        intro hs
        have : Crit (pcAt s j) := by rcases hs with ⟨hs, -⟩ | hs <;> simp [Crit, hs]
        have := h.cFalse j this
        simp only [cAt] at this; rw [hcj] at this; exact Bool.noConfusion this
      · exact h.excl p j (Ne.symm hj) (Or.inl ⟨hq, by rw [hT]; exact fun hm => hjT ((List.mem_erase_of_ne hjj).mpr hm)⟩)

theorem inv_step (n : Nat) : ∀ a ∈ (spec n).actions, ∀ s, Inv n s → ∀ t ∈ a.2 s, Inv n t := by
  simp only [spec, List.mem_map, List.mem_range]
  rintro _ ⟨p, hp, rfl⟩ s h t ht
  simp only at ht
  have hcl : p < s.c.length := by rw [h.cLen]; exact hp
  generalize hq : s.pc.getD p .ncs = q at ht
  have hq' : pcAt s p = q := hq
  cases q
  case li4b =>
    simp only at ht
    split at ht
    · rename_i ps hE
      exact inv_li4b h hp hq' ps (by simp only [tset]; rw [hE]) ht
    · rename_i hE
      exact inv_li4b h hp hq' [] (by simp only [tset]) ht
  all_goals simp only [List.mem_singleton] at ht; subst ht
  case li2 =>
    exact inv_quiet h hp rfl (by simp [h.cLen]) h.tempLen (fun i hi => cAt_set_ne s p true i hi)
      (fun _ _ => rfl) (fun hc => by simp [Crit] at hc) (by simp) (by simp)
  case li5 =>
    exact inv_quiet h hp rfl (by simp [h.cLen]) h.tempLen (fun i hi => cAt_set_ne s p true i hi)
      (fun _ _ => rfl) (fun hc => by simp [Crit] at hc) (by simp) (by simp)
  case li3a =>
    exact inv_quiet h hp rfl h.cLen (by simp [h.tempLen]) (fun _ _ => rfl)
      (fun i hi => tset_set_ne s p _ i hi) (fun hc => by simp [Crit] at hc) (by simp) (by simp)
  case cs =>
    exact inv_quiet h hp rfl h.cLen h.tempLen (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => h.cFalse p (by rw [hq']; right; left; rfl)) (by simp) (by simp)
  case li4a =>
    refine inv_frame h hp rfl (by simp [h.cLen]) (by simp [h.tempLen]) (fun i hi => cAt_set_ne s p false i hi)
      (fun i hi => tset_set_ne s p _ i hi) (fun _ => getD_set_eq _ _ _ _ hcl) fun j hj hpast => ?_
    have hlen : p < s.temp.length := by rw [h.tempLen]; exact hp
    have hplen : p < s.pc.length := by rw [h.pcLen]; exact hp
    rcases hpast with ⟨-, hjo⟩ | hc
    · simp only [tset] at hjo; rw [getD_set_eq _ _ _ _ hlen] at hjo
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, not_and] at hjo
      exact not_past_out h (Nat.le_of_not_lt fun hjn => hjo hjn hj) p
    · simp only [pcAt] at hc; rw [getD_set_eq _ _ _ _ hplen] at hc; simp at hc
  all_goals
    refine inv_quiet h hp (by rfl) h.cLen h.tempLen (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    all_goals simp only [Crit, ne_eq]
    all_goals (repeat' split) <;> simp

/-- `MutualExclusion` (`inv_1293897152959430000` in the toolbox's `LSpec-model/MC.cfg`, there with 3
processes) in every reachable state of `spec n`, for every number of processes `n`. -/
theorem LSpec_invariants (n : Nat) :
    ∀ s, (spec n).toSpec.Reachable s → ∀ p ∈ invariants n, p.2 s = true := by
  intro s hs
  have h := invariant (spec n) (Inv n) (inv_init n) (inv_step n) s hs
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  intro i _ j _
  by_cases hij : i = j
  · exact Or.inl hij
  · refine Or.inr ?_
    by_cases hi : s.pc.getD i .ncs = .cs
    · right
      cases hj : s.pc.getD j .ncs <;> simp only [reduceCtorEq, decide_false, decide_true] <;> try rfl
      exact absurd (Or.inr hj) (h.excl i j hij (Or.inr hi))
    · left; simpa using hi

/-- info: 'TlaExamples.Proofs.DijkstraMutex.LSpec_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LSpec_invariants

end TlaExamples.Proofs.DijkstraMutex
