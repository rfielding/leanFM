import TlaExamples.Huang
import LeanFM.Inductive

/-! # Huang: TypeOK proved, for weights of any depth

Huang.cfg checks one invariant, `TypeOK`, of Huang's termination detection by weight throwing: every
weight held or in flight is a dyadic rational (a reduced pair whose denominator is a power of 2), and the
weights add up to One. TLC checks it under a state constraint (denominators at most 8); this file proves
it for every reachable state of `spec` with no constraint, so for halvings of any depth.

The strengthening (`Inv`) states what the community module DyadicRationals leaves to arithmetic: every
pair is `Good` (reduced, with a power-of-2 denominator), and the weights' values as rationals (`val`,
Lean's core `Rat`) add up to exactly 1. Each action takes a weight from one place and puts its value
somewhere else: `half` halves the value and keeps the pair good (`val_half`, `good_half`), `add` adds the
values and keeps the pair good (`add_good_val`, over the larger denominator, then `reduce`), and
`reduce` changes the pair but not its value (`val_reduce`) and divides a power of 2 by a divisor that is
a power of 2 (`dvd_two_pow`). `TypeOK`'s sum is then a good pair whose value is 1, and two good pairs
with the same value are equal (`good_eq`), so the sum is One exactly as a pair. The properties Safe and
Live are temporal and not stated here. -/

namespace TlaExamples.Proofs.Huang
open LeanFM.Inductive TlaExamples.Huang

/-- A dyadic pair's value. -/
def val (p : Dy) : Rat := mkRat p.1 p.2

/-- A reduced pair whose denominator is a power of 2. -/
structure Good (p : Dy) : Prop where
  pow : ∃ k, p.2 = 2 ^ k
  cop : Nat.Coprime p.1 p.2

theorem dvd_two_pow : ∀ (k g : Nat), g ∣ 2 ^ k → ∃ j, j ≤ k ∧ g = 2 ^ j
  | 0, g, h => ⟨0, Nat.le_refl _, by simpa using h⟩
  | k + 1, g, h => by
    by_cases h2 : 2 ∣ g
    · obtain ⟨g', rfl⟩ := h2
      have : g' ∣ 2 ^ k := by
        rw [Nat.pow_succ'] at h
        exact Nat.dvd_of_mul_dvd_mul_left (by decide) h
      obtain ⟨j, hj, rfl⟩ := dvd_two_pow k g' this
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hc : Nat.Coprime g 2 := by
        have hm : g % 2 = 1 := by
          have := (Nat.dvd_iff_mod_eq_zero (m := 2) (n := g)); omega
        show Nat.gcd g 2 = 1
        rw [Nat.gcd_comm, Nat.gcd_rec, hm]; rfl
      have : g ∣ 2 ^ k := by
        rw [Nat.pow_succ] at h
        exact hc.dvd_of_dvd_mul_right h
      obtain ⟨j, hj, e⟩ := dvd_two_pow k g this
      exact ⟨j, by omega, e⟩

theorem val_reduce (p : Dy) (h : 0 < p.2) : val (reduce p) = val p := by
  obtain ⟨a, b⟩ := p
  simp only at h
  unfold reduce val
  dsimp only
  split
  · rfl
  · rename_i hg
    have g0 : Nat.gcd a b ≠ 0 := by omega
    have := Rat.mkRat_mul_left (a := Nat.gcd a b) g0 (n := ((a / Nat.gcd a b : Nat) : Int)) (d := b / Nat.gcd a b)
    rw [← this, ← Int.natCast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem good_reduce (p : Dy) (h : ∃ k, p.2 = 2 ^ k) : Good (reduce p) := by
  obtain ⟨k, hk⟩ := h
  have hpos : 0 < p.2 := by rw [hk]; exact Nat.two_pow_pos k
  have gpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_right _ hpos
  unfold reduce
  dsimp only
  split
  · rename_i hg
    exact ⟨⟨k, hk⟩, by show Nat.gcd p.1 p.2 = 1; omega⟩
  · refine ⟨?_, Nat.coprime_div_gcd_div_gcd gpos⟩
    obtain ⟨j, hj, e⟩ := dvd_two_pow k _ (hk ▸ Nat.gcd_dvd_right p.1 p.2)
    refine ⟨k - j, ?_⟩
    show p.2 / Nat.gcd p.1 p.2 = 2 ^ (k - j)
    rw [hk, e, Nat.pow_div hj (by decide)]

theorem val_eq_iff {n d : Nat} (hd : 0 < d) (hc : Nat.Coprime n d) :
    (val (n, d)).num = n ∧ (val (n, d)).den = d := by
  simp only [val, Rat.num_mkRat, Rat.den_mkRat, Int.natAbs_natCast]
  have : Nat.gcd d n = 1 := by rw [Nat.gcd_comm]; exact hc
  simp [this, show d ≠ 0 by omega]

theorem good_eq {p q : Dy} (hp : Good p) (hq : Good q) (h : val p = val q) : p = q := by
  obtain ⟨⟨k, hk⟩, hcp⟩ := hp
  obtain ⟨⟨l, hl⟩, hcq⟩ := hq
  have pp : 0 < p.2 := by rw [hk]; exact Nat.two_pow_pos k
  have qp : 0 < q.2 := by rw [hl]; exact Nat.two_pow_pos l
  have a := val_eq_iff pp hcp
  have b := val_eq_iff qp hcq
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  simp only at a b h
  rw [h] at a
  have e1 : (p1 : Int) = q1 := by rw [← a.1, b.1]
  have e2 : p2 = q2 := by rw [← a.2, b.2]
  simp only [Prod.mk.injEq]; exact ⟨by exact_mod_cast e1, e2⟩

theorem val_def (p : Dy) : val p = (p.1 : Rat) / (p.2 : Rat) := by
  simp only [val, Rat.mkRat_eq_div]; rfl

theorem good_pos {p : Dy} (h : Good p) : 0 < p.2 := by
  obtain ⟨⟨k, hk⟩, _⟩ := h; rw [hk]; exact Nat.two_pow_pos k

theorem val_half (p : Dy) (h : Good p) : val (half p) = val p / 2 := by
  have hp := good_pos h
  unfold half
  rw [val_reduce _ (by simp only; omega), val_def, val_def]
  simp only [Rat.natCast_mul]
  have : (p.2 : Rat) ≠ 0 := by exact_mod_cast (show p.2 ≠ 0 by omega)
  grind

theorem good_half (p : Dy) (h : Good p) : Good (half p) := by
  obtain ⟨⟨k, hk⟩, _⟩ := h
  exact good_reduce _ ⟨k + 1, by simp only; rw [hk, Nat.pow_succ]⟩

theorem max_pow (a b : Nat) : max (2 ^ a) (2 ^ b) = 2 ^ (max a b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right (Nat.pow_le_pow_right (by decide) h), Nat.max_eq_right h]
  · rw [Nat.max_eq_left (Nat.pow_le_pow_right (by decide) h), Nat.max_eq_left h]

theorem add_good_val (p q : Dy) (hp : Good p) (hq : Good q) :
    Good (add p q) ∧ val (add p q) = val p + val q := by
  unfold add
  split
  · rename_i h; subst h; refine ⟨hq, ?_⟩; simp [val, zero, Rat.zero_add]
  · obtain ⟨⟨a, ha⟩, _⟩ := hp
    obtain ⟨⟨b, hb⟩, _⟩ := hq
    dsimp only
    rw [ha, hb, max_pow]
    have hl : 0 < 2 ^ max a b := Nat.two_pow_pos (max a b)
    refine ⟨good_reduce _ ⟨max a b, rfl⟩, ?_⟩
    rw [val_reduce _ hl, val_def, val_def p, val_def q, ha, hb]
    simp only [Nat.pow_div (Nat.le_max_right a b) (by decide : 0 < 2), Nat.pow_div (Nat.le_max_left a b) (by decide : 0 < 2)]
    have eA : (2 : Nat) ^ max a b = 2 ^ (max a b - a) * 2 ^ a := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_max_left a b)]
    have eB : (2 : Nat) ^ max a b = 2 ^ (max a b - b) * 2 ^ b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_max_right a b)]
    have rA : ((2 ^ max a b : Nat) : Rat) = ((2 ^ (max a b - a) : Nat) : Rat) * ((2 ^ a : Nat) : Rat) := by
      rw [eA, Rat.natCast_mul]
    have rB : ((2 ^ max a b : Nat) : Rat) = ((2 ^ (max a b - b) : Nat) : Rat) * ((2 ^ b : Nat) : Rat) := by
      rw [eB, Rat.natCast_mul]
    have n1 : ((2 ^ (max a b - a) : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    have n2 : ((2 ^ (max a b - b) : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    have n3 : ((2 ^ a : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    have n4 : ((2 ^ b : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    simp only [Rat.natCast_add, Rat.natCast_mul]
    rw [rA] at ⊢
    grind

theorem good_zero : Good zero := ⟨⟨0, rfl⟩, by decide⟩
theorem good_one : Good one := ⟨⟨0, rfl⟩, by decide⟩
theorem val_zero : val zero = 0 := by simp [val, zero]
theorem val_one : val one = 1 := by simp [val, one]; rfl

/-- The weight held and in flight, as a rational. -/
def total (s : St) : Rat :=
  (s.weight.map val).sum + (s.msgs.map fun m => (m.map val).sum).sum

theorem sum_set {α} [Inhabited α] (f : α → Rat) : ∀ (l : List α) (i : Nat) (v : α), i < l.length →
    ((l.set i v).map f).sum = (l.map f).sum - f l[i]! + f v
  | [], _, _, h => by simp at h
  | x :: l, 0, v, _ => by simp; grind
  | x :: l, i + 1, v, h => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
    rw [sum_set f l i v (by simpa using h)]
    simp; grind

theorem sum_removeAt {α} [Inhabited α] (f : α → Rat) : ∀ (l : List α) (i : Nat), i < l.length →
    ((removeAt l i).map f).sum = (l.map f).sum - f l[i]!
  | [], _, h => by simp at h
  | x :: l, 0, _ => by simp [removeAt]; grind
  | x :: l, i + 1, h => by
    have := sum_removeAt f l i (by simpa using h)
    simp only [removeAt] at this ⊢
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons, List.sum_cons, this]
    simp; grind

theorem mem_removeAt {α} {l : List α} {i : Nat} {x : α} (h : x ∈ removeAt l i) : x ∈ l := by
  simp only [removeAt, List.mem_append] at h
  rcases h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop h

theorem mem_set {α} {l : List α} {i : Nat} {v x : α} (h : x ∈ l.set i v) : x ∈ l ∨ x = v := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr h

structure Inv (s : St) : Prop where
  lact : s.active.length = 5
  lw : s.weight.length = 5
  lm : s.msgs.length = 5
  gw : ∀ w ∈ s.weight, Good w
  gm : ∀ m ∈ s.msgs, ∀ x ∈ m, Good x
  tot : total s = 1

theorem get_mem {α} [Inhabited α] {l : List α} {i : Nat} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- A step that sets process `p`'s weight to `v` and inbox `q` to `m'`, keeping the total. -/
theorem upd_inv {s y : St} {p q : Nat} {v : Dy} {m' : List Dy} (h : Inv s) (hp : p < 5) (hq : q < 5)
    (hv : Good v) (hm' : ∀ x ∈ m', Good x)
    (htot : val v + (m'.map val).sum = val s.weight[p]! + (s.msgs[q]!.map val).sum)
    (ya : y.active.length = 5) (yw : y.weight = s.weight.set p v) (ym : y.msgs = s.msgs.set q m') : Inv y := by
  refine ⟨ya, by rw [yw, List.length_set, h.lw], by rw [ym, List.length_set, h.lm], ?_, ?_, ?_⟩
  · intro w hw; rw [yw] at hw
    rcases mem_set hw with hw | rfl
    · exact h.gw w hw
    · exact hv
  · intro m hm x hx; rw [ym] at hm
    rcases mem_set hm with hm | rfl
    · exact h.gm m hm x hx
    · exact hm' x hx
  · have := h.tot
    simp only [total, yw, ym] at this ⊢
    rw [sum_set val _ p v (by rw [h.lw]; exact hp),
      sum_set (fun m => (m.map val).sum) _ q m' (by rw [h.lm]; exact hq)]
    grind

theorem rcv_inv {s y : St} {p : Nat} {b : Bool} (h : Inv s) (hp : p < 5) (hy : y ∈ rcv s p b) : Inv y := by
  simp only [rcv, List.mem_map, List.mem_range] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  have hw : Good s.weight[p]! := h.gw _ (get_mem (by rw [h.lw]; exact hp))
  have hmem : s.msgs[p]! ∈ s.msgs := get_mem (by rw [h.lm]; exact hp)
  have hx : Good s.msgs[p]![i]! := h.gm _ hmem _ (get_mem hi)
  have ha := add_good_val _ _ hw hx
  refine upd_inv h hp hp ha.1 (fun x hx' => h.gm _ hmem x (mem_removeAt hx')) ?_ (by split <;> simp [h.lact]) rfl rfl
  rw [ha.2, sum_removeAt val _ i hi]
  grind

theorem inv_step : ∀ a ∈ spec.actions, ∀ s, Inv s → ∀ y ∈ a.2 s, Inv y := by
  intro a ha s h y hy
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only at hy
  · -- SendMsg
    simp only [List.mem_flatMap, procs, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨p, hp, hy⟩ := hy
    have hp5 : p < 5 := by omega
    split at hy
    · simp at hy
    · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      have hq5 : q < 5 := by omega
      have hw : Good s.weight[p]! := h.gw _ (get_mem (by rw [h.lw]; exact hp5))
      have hmem : s.msgs[q]! ∈ s.msgs := get_mem (by rw [h.lm]; exact hq5)
      refine upd_inv h hp5 hq5 (good_half _ hw) (fun x hx => ?_) ?_ h.lact rfl rfl
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.gm _ hmem x hx
        · exact good_half _ hw
      · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          val_half _ hw]
        grind
  · -- RcvMsg
    simp only [List.mem_flatMap, others, procs, leader, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    obtain ⟨p, ⟨hp, -⟩, hy⟩ := hy
    exact rcv_inv h (by omega) hy
  · -- Idle
    simp only [List.mem_flatMap, others, procs, leader, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    obtain ⟨p, ⟨hp, -⟩, hy⟩ := hy
    have hp5 : p < 5 := by omega
    split at hy
    · simp at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      have hw : Good s.weight[p]! := h.gw _ (get_mem (by rw [h.lw]; exact hp5))
      have h4 : 4 < s.msgs.length := by rw [h.lm]; decide
      have hmem : s.msgs[4]! ∈ s.msgs := get_mem h4
      refine ⟨by simp [h.lact], by simp [h.lw], by simp [h.lm], ?_, ?_, ?_⟩
      · intro w hw
        rcases mem_set hw with hw | rfl
        · exact h.gw w hw
        · exact good_zero
      · intro m hm x hx
        rcases mem_set hm with hm | rfl
        · exact h.gm m hm x hx
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact h.gm _ hmem x hx
          · exact hw
      · have := h.tot
        simp only [total] at this ⊢
        rw [sum_set val _ p zero (by rw [h.lw]; exact hp5), sum_set (fun m => (m.map val).sum) _ 4 _ h4]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          val_zero]
        grind
  · -- RcvLdr
    exact rcv_inv h (by decide) hy
  · -- IdleLdr
    split at hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact ⟨by simp [h.lact], h.lw, h.lm, h.gw, h.gm, h.tot⟩
    · simp at hy

theorem init_inv : ∀ s ∈ spec.init, Inv s := by
  intro s hs
  simp only [spec, List.mem_singleton] at hs; subst hs
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [procs, leader, good_zero, good_one]
  · simp [procs]
  · simp [total, procs, leader, val_zero, val_one, Rat.zero_add, Rat.add_zero]

theorem inv_reachable : ∀ s, spec.toSpec.Reachable s → Inv s :=
  invariant spec Inv init_inv inv_step

/-- `isDyadic`'s bounded search finds the exponent of a power of 2. -/
theorem isDyadic_of_good {p : Dy} (h : Good p) : isDyadic p = true := by
  obtain ⟨⟨k, hk⟩, _⟩ := h
  simp only [isDyadic, List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨k, by rw [hk]; exact Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_two_pow_self)), hk.symm⟩

theorem foldl_add_good (l : List Dy) (hl : ∀ x ∈ l, Good x) : ∀ a, Good a →
    Good (l.foldl add a) ∧ val (l.foldl add a) = val a + (l.map val).sum := by
  induction l with
  | nil => intro a ha; simp [ha]; grind
  | cons x l ih =>
    intro a ha
    have hx := hl x (by simp)
    have r := add_good_val a x ha hx
    have := ih (fun y hy => hl y (by simp [hy])) _ r.1
    simp only [List.foldl_cons]
    refine ⟨this.1, ?_⟩
    rw [this.2, r.2]; simp; grind

theorem foldl_msgs (l : List (List Dy)) (hl : ∀ m ∈ l, ∀ x ∈ m, Good x) : ∀ a, Good a →
    Good (l.foldl (fun acc m => add (m.foldl add zero) acc) a) ∧
      val (l.foldl (fun acc m => add (m.foldl add zero) acc) a) = val a + (l.map fun m => (m.map val).sum).sum := by
  induction l with
  | nil => intro a ha; simp [ha]; grind
  | cons m l ih =>
    intro a ha
    have hm := foldl_add_good m (hl m (by simp)) zero good_zero
    have r := add_good_val _ a hm.1 ha
    have := ih (fun y hy => hl y (by simp [hy])) _ r.1
    simp only [List.foldl_cons]
    refine ⟨this.1, ?_⟩
    rw [this.2, r.2, hm.2, val_zero]; simp; grind

theorem typeOK_of_inv (s : St) (h : Inv s) : typeOK s = true := by
  have hw := foldl_add_good s.weight h.gw zero good_zero
  have hm := foldl_msgs s.msgs h.gm zero good_zero
  have ha := add_good_val _ _ hw.1 hm.1
  have hv : val (add (s.weight.foldl add zero) (s.msgs.foldl (fun acc m => add (m.foldl add zero) acc) zero)) =
      val one := by
    rw [ha.2, hw.2, hm.2, val_zero, val_one]
    have := h.tot; simp only [total] at this; grind
  have he := good_eq ha.1 good_one hv
  simp only [typeOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨⟨fun m hm => fun x hx => isDyadic_of_good (h.gm m hm x hx), fun w hw => isDyadic_of_good (h.gw w hw)⟩, he⟩

#guard_msgs (drop info) in
/-- Huang.cfg's invariant `TypeOK` in every reachable state, with no state constraint. -/
theorem Huang_TypeOK : ∀ s, spec.toSpec.Reachable s → typeOK s = true :=
  fun s hs => typeOK_of_inv s (inv_reachable s hs)

/-- info: 'TlaExamples.Proofs.Huang.Huang_TypeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Huang_TypeOK

end TlaExamples.Proofs.Huang
