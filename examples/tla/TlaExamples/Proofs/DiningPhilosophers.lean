import TlaExamples.DiningPhilosophers
import LeanFM.InductiveTactic

/-! # Dining philosophers: forks stay forks, and neighbours never eat together, for any table

Two specifications. DiningPhilosophers.tla (DiningPhilosophers.cfg, 5 philosophers) checks `TypeOK`
and `NoDeadlock`; `TypeOK` is proved here for every number of philosophers `n`
(`DiningPhilosophers_TypeOK`). It is inductive alone: a fork taken is `p` or `p % n + 1`, and a
release only returns forks to the table. `NoDeadlock` is not proved here (see the report).

DiningPhilosophersPCal.tla (Chandy and Misra's clean and dirty forks, 5 philosophers) checks `TypeOK`
and `ExclusiveAccess`, both proved for every number of philosophers (`PCal_invariants`).
`ExclusiveAccess` is not inductive by itself; the strengthening is the algorithm's own argument
(`Eating`): **an eating philosopher holds both its forks**. Then two neighbours eating would both
hold the fork they share, but a fork has one holder. `Eating` is inductive because a philosopher
gives away only a fork it holds (never one an eating neighbour holds), and starts eating only when
it holds both forks clean, in which step it gives nothing away. The proof is by hand with
`LeanFM.Inductive.invariant`; the one general lemma (`eating_keep`) says this for any step of one
philosopher, and each action supplies its two facts.

DiningPhilosophers_anim.cfg checks no invariant. -/

namespace TlaExamples.Proofs.DiningPhilosophers
open LeanFM.Inductive TlaExamples.DiningPhilosophers

/-- What `ins` puts in a set of forks. -/
theorem mem_ins {x y : Nat} {l : List Nat} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  unfold ins; split
  · constructor
    · exact Or.inr
    · rintro (rfl | h)
      · simpa using ‹l.contains y = true›
      · exact h
  · simp [List.mem_mergeSort]

/-- A philosopher's forks are forks (`getD` past the end is `[]`). -/
theorem in_range_getD {n : Nat} {ls : List (List Nat)} (h : ∀ l ∈ ls, ∀ f ∈ l, 1 ≤ f ∧ f ≤ n) (i : Nat) :
    ∀ f ∈ ls.getD i [], 1 ≤ f ∧ f ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ls[i]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? hi)

/-- Setting a philosopher's forks to forks keeps every hand a set of forks. -/
theorem in_range_set {n : Nat} {ls : List (List Nat)} (h : ∀ l ∈ ls, ∀ f ∈ l, 1 ≤ f ∧ f ≤ n) (i : Nat)
    (v : List Nat) (hv : ∀ f ∈ v, 1 ≤ f ∧ f ≤ n) : ∀ l ∈ ls.set i v, ∀ f ∈ l, 1 ≤ f ∧ f ≤ n := by
  intro l hl
  rcases List.mem_or_eq_of_mem_set hl with hl | rfl
  · exact h l hl
  · exact hv

/-- TypeOK, as a proposition. -/
def TypeInv (n : Nat) (s : St) : Prop :=
  s.philosophers.length = n ∧ (∀ l ∈ s.philosophers, ∀ f ∈ l, 1 ≤ f ∧ f ≤ n) ∧ (∀ f ∈ s.forks, 1 ≤ f ∧ f ≤ n)

/-- DiningPhilosophers.tla: each step keeps `TypeInv` (a taken fork is `p` or `p % n + 1`, both in
`1 … n`; a released one goes back to the table). -/
theorem type_step (n : Nat) : ∀ a ∈ (spec n).actions, ∀ s, TypeInv n s → ∀ t ∈ a.2 s, TypeInv n t := by
  intro a ha s ⟨hl, hp, hf⟩ t ht
  simp only [spec, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨i, hi, rfl | rfl | rfl⟩ := ha
  all_goals simp only [Nat.add_sub_cancel] at ht
  all_goals repeat' (split at ht)
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at ht
  all_goals try subst ht
  all_goals refine ⟨by simp [hl], ?_, ?_⟩
  · exact in_range_set hp _ _ fun f hf' => by
      rcases mem_ins.mp hf' with rfl | hf'
      · omega
      · exact in_range_getD hp _ f hf'
  · exact fun f hf' => hf f (List.mem_of_mem_erase hf')
  · exact in_range_set hp _ _ fun f hf' => by
      rcases mem_ins.mp hf' with rfl | hf'
      · have := Nat.mod_lt (i + 1) (by omega : n > 0); omega
      · exact in_range_getD hp _ f hf'
  · exact fun f hf' => hf f (List.mem_of_mem_erase hf')
  · exact in_range_set hp _ _ (by simp)
  · intro f hf'
    rcases mem_ins.mp hf' with rfl | hf'
    · omega
    rcases mem_ins.mp hf' with rfl | hf'
    · have := Nat.mod_lt (i + 1) (by omega : n > 0); omega
    · exact hf f hf'

/-- Reading a list after `set`. -/
theorem getD_set {α} (l : List α) (i j : Nat) (v d : α) :
    (l.set j v).getD i d = if j = i ∧ j < l.length then v else l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; by_cases h' : j < l.length <;> simp [h']
  · simp [h]

/-- The index of philosopher `k + 1`'s right fork. -/
def R (np k : Nat) : Nat := if k + 1 = np then 0 else k + 1

/-- A fork's holder, by index (0 past the end). -/
def H (fs : List Fork) (m : Nat) : Nat := (fs.getD m ⟨0, false⟩).holder

/-- An eating philosopher holds both its forks. -/
def Eating (np : Nat) (s : PSt) : Prop :=
  ∀ i < np, s.pc.getD i .loop = .eat → H s.forks i = i + 1 ∧ H s.forks (R np i) = i + 1

/-- The PlusCal invariant: the type, and `Eating`. -/
def PInv (np : Nat) (s : PSt) : Prop :=
  s.forks.length = np ∧ (∀ f ∈ s.forks, 1 ≤ f.holder ∧ f.holder ≤ np) ∧ s.hungry.length = np ∧
  s.pc.length = np ∧ Eating np s

/-- `Eating` is kept by a step of philosopher `k + 1` that changes only the forks it holds, and that
starts it eating only holding both. -/
theorem eating_keep {np k : Nat} {s t : PSt} (hk : k < np) (hpl : s.pc.length = np) (he : Eating np s)
    (hH : ∀ m, H t.forks m = H s.forks m ∨ H s.forks m = k + 1) {v : Pc} (hpc : t.pc = s.pc.set k v)
    (hv : v = .eat → H t.forks k = k + 1 ∧ H t.forks (R np k) = k + 1) : Eating np t := by
  intro i hi hpe
  rw [hpc, getD_set] at hpe
  by_cases hik : k = i
  · subst hik; simp only [hpl, hk, and_self, ite_true] at hpe; exact hv hpe
  · simp only [hik, false_and, ite_false] at hpe
    obtain ⟨h1, h2⟩ := he i hi hpe
    refine ⟨?_, ?_⟩
    · rcases hH i with h | h <;> omega
    · rcases hH (R np i) with h | h <;> omega

/-- `PInv` holds initially (nobody eats). -/
theorem pinit (np : Nat) : ∀ s ∈ (pcalSpec np).init, PInv np s := by
  intro s hs
  simp only [pcalSpec, List.mem_singleton] at hs; subst hs
  refine ⟨by simp, ?_, by simp, by simp, ?_⟩
  · intro f hf
    simp only [List.mem_map, List.mem_range] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    split <;> simp <;> omega
  · intro i hi h
    simp [List.getD_eq_getElem?_getD, hi] at h

/-- A member of a list after `set` was there or is the new value. -/
theorem mem_set_in {α} {l : List α} {i : Nat} {v x : α} (h : x ∈ l.set i v) : x ∈ l ∨ x = v :=
  List.mem_or_eq_of_mem_set h

/-- `getD` inside the list reads a member. -/
theorem getD_mem {α} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; simp

/-- The right fork's index is a fork's index. -/
theorem R_lt {np k : Nat} (hk : k < np) : R np k < np := by unfold R; split <;> omega

/-- Rewriting a fork with its own holder (dirtying it) changes no holder. -/
theorem H_set_same (l : List Fork) (j m : Nat) (c : Bool) : H (l.set j ⟨H l j, c⟩) m = H l m := by
  unfold H; rw [getD_set]; split
  · next h => rw [← h.1]
  · rfl

/-- Setting one fork changes the holder at that index only. -/
theorem H_set (l : List Fork) (j m : Nat) (v : Fork) : H (l.set j v) m = H l m ∨ (j = m ∧ H (l.set j v) m = v.holder) := by
  unfold H; rw [getD_set]; split
  · next h => exact Or.inr ⟨h.1, rfl⟩
  · exact Or.inl rfl

/-- Holders stay philosophers when a fork with a philosopher as holder is set. -/
theorem range_set {np : Nat} {l : List Fork} (hh : ∀ f ∈ l, 1 ≤ f.holder ∧ f.holder ≤ np) (j : Nat) (v : Fork)
    (hv : 1 ≤ v.holder ∧ v.holder ≤ np) : ∀ f ∈ l.set j v, 1 ≤ f.holder ∧ f.holder ≤ np := by
  intro f hf
  rcases List.mem_or_eq_of_mem_set hf with hf | rfl
  · exact hh f hf
  · exact hv

/-- The holder of a fork inside the list is a philosopher. -/
theorem range_H {np : Nat} {l : List Fork} (hh : ∀ f ∈ l, 1 ≤ f.holder ∧ f.holder ≤ np) (j : Nat) (hj : j < l.length) :
    1 ≤ H l j ∧ H l j ≤ np := hh _ (getD_mem hj)

/-- Each PlusCal step keeps `PInv`. `Loop` gives away only a dirty fork it holds, and starts eating
only holding both clean (so it gives nothing away in that step); `Think` touches no fork; `Eat`
dirties both forks, leaving their holders. -/
theorem pstep (np : Nat) : ∀ a ∈ (pcalSpec np).actions, ∀ s, PInv np s → ∀ t ∈ a.2 s, PInv np t := by
  intro a ha s ⟨hfl, hh, hhl, hpl, he⟩ t ht
  simp only [pcalSpec, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨k, hk, rfl | rfl | rfl⟩ := ha
  all_goals have hr : (if k + 1 = np then 1 else k + 1 + 1) - 1 = R np k := by unfold R; split <;> omega
  all_goals simp only [Nat.add_sub_cancel, hr] at ht
  all_goals split at ht
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at ht
  all_goals try subst ht
  · -- Loop: give away a dirty fork it holds, or start eating holding both clean
    refine ⟨?_, ?_, hhl, by simp [hpl], eating_keep hk hpl he ?_ rfl ?_⟩
    · split
      · simp [hfl]
      · split <;> simp [hfl]
    · split
      · exact range_set hh _ _ (by simp only; split <;> omega)
      · split
        · exact range_set hh _ _ (by simp only; split <;> omega)
        · exact hh
    · intro m
      split
      · next c =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        rcases H_set s.forks k m ⟨if k + 1 = 1 then np else k, true⟩ with h | ⟨rfl, _⟩
        · exact Or.inl h
        · exact Or.inr c.1
      · split
        · next c =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          rcases H_set s.forks (R np k) m ⟨if k + 1 = np then 1 else k + 1 + 1, true⟩ with h | ⟨rfl, _⟩
          · exact Or.inl h
          · exact Or.inr c.1
        · exact Or.inl rfl
    · intro hv
      split at hv
      · split at hv
        · next c =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
          have n1 : ¬((decide ((s.forks.getD k ⟨0, false⟩).holder = k + 1) && !(s.forks.getD k ⟨0, false⟩).clean) = true) := by
            rw [c3]; simp
          have n2 : ¬((decide ((s.forks.getD (R np k) ⟨0, false⟩).holder = k + 1) && !(s.forks.getD (R np k) ⟨0, false⟩).clean) = true) := by
            rw [c4]; simp
          simp only [n1, n2]
          exact ⟨c1, c2⟩
        · cases hv
      · cases hv
  · -- Think
    exact ⟨hfl, hh, by simp [hhl], by simp [hpl],
      eating_keep hk hpl he (fun _ => Or.inl rfl) rfl (fun h => by cases h)⟩
  · -- Eat: both forks dirtied, still held
    have hH : ∀ m, H ((s.forks.set k ⟨H s.forks k, false⟩).set (R np k)
        ⟨H (s.forks.set k ⟨H s.forks k, false⟩) (R np k), false⟩) m = H s.forks m := by
      intro m; rw [H_set_same, H_set_same]
    refine ⟨by simp [hfl], ?_, by simp [hhl], by simp [hpl],
      eating_keep hk hpl he (fun m => Or.inl (hH m)) rfl (fun h => by cases h)⟩
    show ∀ f ∈ (s.forks.set k ⟨H s.forks k, false⟩).set (R np k)
      ⟨H (s.forks.set k ⟨H s.forks k, false⟩) (R np k), false⟩, 1 ≤ f.holder ∧ f.holder ≤ np
    have h1 := range_set hh k ⟨H s.forks k, false⟩ (range_H hh k (by omega))
    exact range_set h1 (R np k) ⟨_, false⟩ (range_H h1 _ (by simp [hfl]; exact R_lt hk))

/-- `TypeOK` and `ExclusiveAccess` from `PInv`: two neighbours eating would both hold the fork they
share, and a fork has one holder. -/
theorem pprops (np : Nat) (s : PSt) (h : PInv np s) : ∀ q ∈ pcalInvariants np, q.2 s = true := by
  obtain ⟨hfl, hh, hhl, hpl, he⟩ := h
  simp only [pcalInvariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_⟩
  · simp only [hfl, hhl, hpl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_true, true_and]
    exact hh
  · have hR : ∀ k, (if k + 1 = np then 1 else k + 1 + 1) = R np k + 1 := fun k => by unfold R; split <;> omega
    simp only [List.all_eq_true, List.mem_range]
    intro i hi j hj
    simp only [hR, ne_eq, Nat.add_right_cancel_iff, List.any_cons, List.any_nil, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
      decide_eq_true_eq, decide_eq_false_iff_not]
    by_cases ei : s.pc.getD i .loop = .eat
    · by_cases ej : s.pc.getD j .loop = .eat
      · left
        intro hij
        obtain ⟨hi1, hi2⟩ := he i hi ei
        obtain ⟨hj1, hj2⟩ := he j hj ej
        have key : ∀ a, (a = i ∨ a = R np i) → (a = j ∨ a = R np j) → False := by
          intro a ha hb
          have h1 : H s.forks a = i + 1 := by rcases ha with rfl | rfl <;> assumption
          have h2 : H s.forks a = j + 1 := by rcases hb with rfl | rfl <;> assumption
          omega
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Nat.add_right_cancel_iff]
        exact ⟨⟨fun h => key i (Or.inl rfl) (Or.inl h), fun h => key i (Or.inl rfl) (Or.inr h)⟩,
          fun h => key (R np i) (Or.inr rfl) (Or.inl h), fun h => key (R np i) (Or.inr rfl) (Or.inr h)⟩
      · exact Or.inr fun _ => ej
    · exact Or.inr fun h => absurd h ei

/-- DiningPhilosophers.cfg's `TypeOK`, for every number of philosophers `n` (the config has 5). -/
theorem DiningPhilosophers_TypeOK (n : Nat) : ∀ s, (spec n).toSpec.Reachable s →
    (s.philosophers.length = n && (s.philosophers.flatten ++ s.forks).all fun f => 1 ≤ f && f ≤ n) = true := by
  intro s hs
  obtain ⟨hl, hp, hf⟩ := LeanFM.Inductive.invariant (spec n) (TypeInv n) (by
      intro s hs; simp only [spec, List.mem_singleton] at hs; subst hs
      refine ⟨by simp, by simp [List.mem_replicate], ?_⟩
      intro f hf; simp only [List.mem_map, List.mem_range] at hf; omega) (type_step n) s hs
  simp only [hl, decide_true, Bool.true_and, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_append, List.mem_flatten]
  rintro f (⟨l, hl', hf'⟩ | hf')
  · exact hp l hl' f hf'
  · exact hf f hf'

/-- DiningPhilosophersPCal.cfg's `TypeOK` and `ExclusiveAccess`, for every number of philosophers (the
config has 5). -/
theorem PCal_invariants (np : Nat) : ∀ s, (pcalSpec np).toSpec.Reachable s →
    ∀ q ∈ pcalInvariants np, q.2 s = true := fun s hs =>
  pprops np s (LeanFM.Inductive.invariant _ _ (pinit np) (pstep np) s hs)

/--
info: 'TlaExamples.Proofs.DiningPhilosophers.DiningPhilosophers_TypeOK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms DiningPhilosophers_TypeOK
/-- info: 'TlaExamples.Proofs.DiningPhilosophers.PCal_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PCal_invariants

end TlaExamples.Proofs.DiningPhilosophers
