import TlaExamples.PrisonersSingleSwitch
import LeanFM.InductiveTactic

/-! # Prisoners with a single switch: the counter never announces too early, for any number of prisoners

The four TLC configs fix 3 prisoners or 1, with the light's first state known (off) or unknown. Here
`TypeOK` and `VictoryOK` are proved for every number of prisoners `n ≥ 1` and both kinds of light
(`invariants_hold`), and the four configs are its instances.

`VictoryOK` (an announcement means everyone has visited) is not inductive by itself: it is the
puzzle's whole argument, and the proof keeps that argument as an invariant (`Inv`):

* the counter's count, less one, plus one if the light is now on, is at most the signals given so
  far, plus one if the light may have started on (`count + light ≤ Σ signalled + u + 1`): the
  counter adds one only by switching off a light some prisoner (or the start) switched on;
* each prisoner signals at most the limit (1, or 2 when the start is unknown);
* a prisoner who has signalled has visited;
* an announcement means the count has reached the threshold, and the counter has visited.

From these, at the threshold the signals sum to within `limit - 1` of `limit × (n - 1)`, which no
prisoner short of a signal allows (`all_pos`), so every prisoner has signalled and so has visited.
The same sum bound gives `TypeOK`'s `count ≤ threshold + 1`. The proof is by hand with
`LeanFM.Inductive.invariant` (houdini does not know list sums): small lemmas about `List.sum` of a
list after `set`, then initial states, each warden step, and the invariants from `Inv`. -/

namespace TlaExamples.Proofs.PrisonersSingleSwitch
open LeanFM.Inductive TlaExamples.PrisonersSingleSwitch

/-- The signal limit. -/
def L (lu : Bool) : Nat := if lu then 2 else 1
/-- The counter's threshold. -/
def T (n : Nat) (lu : Bool) : Nat := if lu then n * 2 - 1 else n
/-- 1 when the light may start on. -/
def u (lu : Bool) : Nat := if lu then 1 else 0

/-- One more signal adds one to the sum. -/
theorem sum_set_succ (l : List Nat) (i : Nat) (h : i < l.length) : (l.set i (l[i] + 1)).sum = l.sum + 1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i => simp [ih i (by simpa using h)]; omega

/-- Values each at most `L` sum to at most `length × L`. -/
theorem sum_le_mul (l : List Nat) (L : Nat) (h : ∀ x ∈ l, x ≤ L) : l.sum ≤ l.length * L := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.length_cons, List.mem_cons] at *
    have := h x (Or.inl rfl)
    have := ih (fun y hy => h y (Or.inr hy))
    rw [Nat.succ_mul]; omega

/-- One of them 0: the sum is short of `length × L` by `L`. -/
theorem sum_of_zero (l : List Nat) (L : Nat) (h : ∀ x ∈ l, x ≤ L) (i : Nat) (hi : i < l.length)
    (h0 : l[i] = 0) : l.sum + L ≤ l.length * L := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    simp only [List.sum_cons, List.length_cons, List.mem_cons] at *
    rw [Nat.succ_mul]
    cases i with
    | zero =>
      simp at h0; subst h0
      have := sum_le_mul l L (fun y hy => h y (Or.inr hy)); omega
    | succ i =>
      simp only [List.length_cons] at hi
      have := h x (Or.inl rfl)
      have := ih (fun y hy => h y (Or.inr hy)) i (by omega) (by simpa using h0); omega

/-- Signals each at most `L`, summing to within `L - 1` of the most they could: none is 0. -/
theorem all_pos (l : List Nat) (L : Nat) (h : ∀ x ∈ l, x ≤ L) (hs : l.length * L ≤ l.sum + (L - 1))
    (hL : 1 ≤ L) (i : Nat) (hi : i < l.length) : 0 < l[i] := by
  rcases Nat.eq_zero_or_pos l[i] with h0 | h0
  · have := sum_of_zero l L h i hi h0; omega
  · exact h0

/-- The invariant the proof keeps. -/
def Inv (n : Nat) (lu : Bool) (s : St) : Prop :=
  s.signalled.length = n - 1 ∧ s.hasVisited.length = n ∧ (∀ x ∈ s.signalled, x ≤ L lu) ∧
  1 ≤ s.count ∧ s.count + (if s.lightOn then 1 else 0) ≤ s.signalled.sum + u lu + 1 ∧
  (∀ i (h : i < s.signalled.length), 0 < s.signalled[i] → s.hasVisited[i + 1]? = some true) ∧
  (s.announced = true → T n lu ≤ s.count ∧ s.hasVisited[0]? = some true)

/-- A visit, once recorded, stays recorded. -/
theorem visited_set (l : List Bool) (p j : Nat) (h : l[j]? = some true) : (l.set p true)[j]? = some true := by
  have hj : j < l.length := by
    rcases Nat.lt_or_ge j l.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  rw [List.getElem?_set]
  by_cases hpj : p = j
  · subst hpj; simp [hj]
  · simp [hpj, h]

/-- `Inv` holds initially. -/
theorem inv_init (n : Nat) (lu : Bool) : ∀ s ∈ (spec n lu).init, Inv n lu s := by
  intro s hs
  cases lu <;> simp [spec] at hs <;> (try rcases hs with rfl | rfl) <;> (try subst hs) <;>
    simp [Inv, L, u, List.getElem?_replicate] <;> intro i h <;> simp at h ⊢

/-- Each warden step keeps `Inv`. -/
theorem inv_step (n : Nat) (lu : Bool) (hn : 1 ≤ n) :
    ∀ a ∈ (spec n lu).actions, ∀ s, Inv n lu s → ∀ t ∈ a.2 s, Inv n lu t := by
  intro a ha s hs t ht
  simp only [spec, List.mem_map, List.mem_range] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨hsl, hvl, hle, h1, hsum, hvis, hann⟩ := hs
  simp only at ht
  split at ht
  · -- the counter
    next hp0 =>
    subst hp0
    simp only [setAt, List.mem_singleton] at ht
    subst ht
    cases hl : s.lightOn <;> simp only [hl] at hsum ⊢
    all_goals
      simp only [Inv, Bool.false_eq_true, ↓reduceIte, ] at hsum ⊢
      refine ⟨hsl, by simp [hvl], hle, by omega, by omega,
        fun i hi hp => visited_set _ _ _ (hvis i hi hp), fun ha => ⟨by simpa [T] using ha, ?_⟩⟩
      simp [List.getElem?_set, hvl]; omega
  · -- a normal prisoner
    next hp0 =>
    have hp1 : p - 1 < s.signalled.length := by omega
    have hL : (if lu = true then 2 else 1) = L lu := rfl
    rw [hL] at ht
    simp only [setAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1, Option.getD_some] at ht
    split at ht
    · next hg =>
      simp only [List.mem_singleton] at ht
      subst ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
      obtain ⟨hlo, hlt⟩ := hg
      simp only [hlo, Bool.false_eq_true, ↓reduceIte] at hsum
      have hsum' := sum_set_succ s.signalled (p - 1) hp1
      refine ⟨by simp [hsl], by simp [hvl], ?_, h1, by simp only [↓reduceIte, hsum']; omega, ?_,
        fun ha => ⟨(hann ha).1, visited_set _ _ _ (hann ha).2⟩⟩
      · intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact hle x hx
        · omega
      · intro i hi hpos
        by_cases hi' : i = p - 1
        · subst hi'
          rw [List.getElem?_set]
          have : p - 1 + 1 = p := by omega
          simp [this, hvl, hp]
        · apply visited_set
          simp only [List.getElem_set, Ne.symm hi', ↓reduceIte] at hpos
          exact hvis i (by simpa using hi) hpos
    · simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨hsl, by simp [hvl], hle, h1, hsum, fun i hi hp => visited_set _ _ _ (hvis i hi hp),
        fun ha => ⟨(hann ha).1, visited_set _ _ _ (hann ha).2⟩⟩

/-- `TypeOK` and `VictoryOK` follow from `Inv`. -/
theorem inv_props (n : Nat) (lu : Bool) (hn : 1 ≤ n) (s : St) (h : Inv n lu s) :
    ∀ q ∈ invariants n lu, q.2 s = true := by
  obtain ⟨hsl, hvl, hle, h1, hsum, hvis, hann⟩ := h
  have hsb := sum_le_mul s.signalled (L lu) hle
  rw [hsl] at hsb
  have hb : 0 ≤ (if s.lightOn = true then 1 else 0) := Nat.zero_le _
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', id_eq]
  refine ⟨⟨⟨h1, ?_⟩, fun x hx => ?_⟩, ?_⟩
  · cases lu <;> simp [L, u] at hsum hsb ⊢ <;> rcases n with _ | n <;> simp at hsb ⊢ <;>
      (try rw [Nat.mul_comm] at hsb) <;> omega
  · have := hle x hx; cases lu <;> simp [L] at this <;> omega
  · rcases Bool.eq_false_or_eq_true s.announced with ha | ha
    · right
      obtain ⟨hT, h0⟩ := hann ha
      intro x hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
      rcases j with _ | i
      · rw [h0] at hj; cases hj; rfl
      · have hi : i < s.signalled.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; omega
        have hpos := all_pos s.signalled (L lu) hle (by
          rw [hsl]; cases lu <;> simp [L, u, T] at hsum hT ⊢ <;> rcases n with _ | n <;> simp <;>
            (try rw [Nat.mul_comm]) <;> omega) (by cases lu <;> simp [L]) i hi
        rw [hvis i hi hpos] at hj; cases hj; rfl
    · left; exact ha

/-- Prisoner.tla's `TypeOK` and `VictoryOK` for every number of prisoners `n ≥ 1`, light known or unknown. -/
theorem invariants_hold (n : Nat) (lu : Bool) (hn : 1 ≤ n) :
    ∀ s, (spec n lu).toSpec.Reachable s → ∀ q ∈ invariants n lu, q.2 s = true := fun s hs =>
  inv_props n lu hn s (LeanFM.Inductive.invariant _ _ (inv_init n lu) (inv_step n lu hn) s hs)

/-- Prisoner.cfg (3 prisoners, light off at the start). -/
theorem Prisoner_invariants :
    ∀ s, (spec 3 false).toSpec.Reachable s → ∀ q ∈ invariants 3 false, q.2 s = true :=
  invariants_hold 3 false (by decide)
/-- PrisonerLightUnknown.cfg (3 prisoners, light unknown). -/
theorem PrisonerLightUnknown_invariants :
    ∀ s, (spec 3 true).toSpec.Reachable s → ∀ q ∈ invariants 3 true, q.2 s = true :=
  invariants_hold 3 true (by decide)
/-- PrisonerSolo.cfg (1 prisoner). -/
theorem PrisonerSolo_invariants :
    ∀ s, (spec 1 false).toSpec.Reachable s → ∀ q ∈ invariants 1 false, q.2 s = true :=
  invariants_hold 1 false (by decide)
/-- PrisonerSoloLightUnknown.cfg (1 prisoner, light unknown). -/
theorem PrisonerSoloLightUnknown_invariants :
    ∀ s, (spec 1 true).toSpec.Reachable s → ∀ q ∈ invariants 1 true, q.2 s = true :=
  invariants_hold 1 true (by decide)

/-- info: 'TlaExamples.Proofs.PrisonersSingleSwitch.invariants_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invariants_hold

end TlaExamples.Proofs.PrisonersSingleSwitch
