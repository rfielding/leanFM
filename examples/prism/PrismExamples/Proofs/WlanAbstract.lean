import PrismExamples.Proofs.WlanLift

/-! # wlan: every MAX_BACKOFF by an abstraction to MAX_BACKOFF = 0

For `Proofs/Wlan.lean`. `absS` keeps a slot count of 0 or 1 and drops the backoff counters. Every command of
a station other than setting and counting down the slot count is related to itself (`Ord`, `Good`: the same
guard on the abstraction, the updates commuting with it); setting the slot count (one command per `bc`,
`slotCmd`) is related to MAX_BACKOFF = 0's single one, through its outcome 0; a count above 1 counted down
reaches a `variant`. `sent_of` turns a certificate over a table of abstract states (`checkState`) into
`P>=1 [ F s1=12 & s2=12 ]` for every MAX_BACKOFF. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

/-! ## The abstraction: slot counts above 1 forgotten, backoff counters dropped -/

def absP (p : Sta) : Sta := { p with slot := min p.slot 1, bc := 0 }
def absS (s : St) : St := { s with p0 := absP s.p0, p1 := absP s.p1 }
def slotsum (s : St) : Nat := s.p0.slot + s.p1.slot
def locP (m : Nat) (p : Sta) : Prop := p.bc ≤ m ∧ p.slot < 2 ^ m
def loc (m : Nat) (s : St) : Prop := locP m s.p0 ∧ locP m s.p1

/-- The abstract states a concrete step reaches that the abstract model's own step does not: a slot
count of 1 chosen (standing for any positive count), and a count of 1 kept (standing for one above 1). -/
def variants (a : St) : List St :=
  (List.range 2).flatMap fun i =>
    let p := own i a
    (if p.s == 3 && (p.x == 3 || p.x == 2) then [setOwn i a { p with s := 4, x := 0, slot := 1, bc := 0 }] else []) ++
    (if p.s == 5 && p.x == 1 && p.backoff == 0 && p.slot > 0 then
      [setOwn i a { p with s := 5, x := 0, backoff := 15, slot := 1 }] else [])

/-- The least probability of a step towards the goal: 1/16 for a backoff, 1/2^bc for a slot count. -/
def q (m : Nat) : Rat := (1 / 2) ^ m * (1 / 16)

theorem one' : (1.0 : Rat) = 1 := by decide +kernel
theorem ofNat_rat (n : Nat) : (Weight.ofNat n : Rat) = (n : Rat) := rfl

theorem q_pos (m : Nat) : 0 < q m := by
  unfold q; exact Rat.mul_pos (Rat.pow_pos (by decide +kernel)) (by decide +kernel)

theorem q_le_sixteenth (m : Nat) : q m ≤ 1 / 16 := by
  unfold q
  have h1 : (1 / 2 : Rat) ^ m ≤ 1 := pow_le_one' (by decide +kernel) (by decide +kernel) m
  have h2 : (0 : Rat) ≤ 1 / 16 := by decide +kernel
  have := Rat.mul_le_mul_of_nonneg_right h1 h2
  grind

theorem q_le_one (m : Nat) : q m ≤ 1 := Rat.le_trans (q_le_sixteenth m) (by decide +kernel)

theorem inv_two_pow (k : Nat) : (1 : Rat) / ((2 ^ k : Nat) : Rat) = (1 / 2) ^ k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.pow_succ, Rat.pow_succ, ← ih]
    have hp : (0 : Rat) < ((2 ^ k : Nat) : Rat) := by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      exact Rat.natCast_pos.mpr this
    rw [Rat.natCast_mul]
    have : ((2 : Nat) : Rat) = 2 := rfl
    rw [this]
    grind

theorem q_le_slot {m k : Nat} (hk : k ≤ m) : q m ≤ 1.0 / Weight.ofNat (2 ^ k) := by
  rw [one', ofNat_rat, inv_two_pow]
  unfold q
  have h1 : (1 / 2 : Rat) ^ m ≤ (1 / 2) ^ k := pow_anti (by decide +kernel) (by decide +kernel) hk
  have h0 : (0 : Rat) ≤ (1 / 2) ^ m := Rat.pow_nonneg (by decide +kernel)
  have : (1 / 2 : Rat) ^ m * (1 / 16) ≤ (1 / 2) ^ m := by
    have := Rat.mul_le_mul_of_nonneg_left (show (1 / 16 : Rat) ≤ 1 by decide +kernel) h0
    grind
  exact Rat.le_trans this h1


/-- What a concrete distribution `d` from `s` and the abstract one `d'` from `absS s` must satisfy: every
concrete outcome abstracts to an abstract outcome or a variant, and every abstract outcome of probability
at least 1/16 is the abstraction of a concrete one of probability at least `q m` with no more slot counts;
or (a slot count above 1 counted down) every outcome has fewer slot counts and abstracts to a variant. -/
def U (m : Nat) (s : St) (d d' : List (Rat × St)) : Prop :=
  ((∀ pt ∈ d, absS pt.2 ∈ d'.map (·.2) ∨ absS pt.2 ∈ variants (absS s)) ∧
   (∀ pt' ∈ d', 1 / 16 ≤ pt'.1 → ∃ pt ∈ d, q m ≤ pt.1 ∧ absS pt.2 = pt'.2 ∧ slotsum pt.2 ≤ slotsum s)) ∨
  (d ≠ [] ∧ ∀ pt ∈ d, absS pt.2 ∈ variants (absS s) ∧ slotsum pt.2 < slotsum s ∧ q m ≤ pt.1)

/-- A command the abstraction maps exactly: the same guard, outcomes of the same probabilities (1 or 1/16)
whose updates commute with `absS`, each keeping `loc` and the slot counts, summing to 1. -/
structure Ord (m : Nat) (s : St) (c : Cmd Rat) : Prop where
  guard : c.guard (absS s) = c.guard s
  out : ExactO absS (c.outcomes s) (c.outcomes (absS s))
  prob : ∀ o ∈ c.outcomes s, 1 / 16 ≤ o.1
  tot : tot (c.outcomes s) = 1
  keep : ∀ o ∈ c.outcomes s, ∀ t, loc m t → loc m (o.2 t) ∧ slotsum (o.2 t) = slotsum t

/-- What each enabled command contributes: its guard is the same on the abstraction, it is related to
itself, and its outcomes form a distribution keeping `loc` (and, for a synchronised one, no more slot
counts than `s`, for every state it is applied to). -/
structure Good (m : Nat) (s : St) (c : Cmd Rat) : Prop where
  guard : c.guard (absS s) = c.guard s
  rel : c.guard s = true → CmdRel absS (U m s) s c c
  unl : c.act = "" → c.guard s = true → (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ loc m (o.2 s)) ∧ tot (c.outcomes s) = 1
  syn : c.act ≠ "" → c.guard s = true →
    (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ ∀ t, (loc m t ∧ slotsum t ≤ slotsum s) → (loc m (o.2 t) ∧ slotsum (o.2 t) ≤ slotsum s)) ∧
    tot (c.outcomes s) = 1

theorem sixteenth_nonneg : (0 : Rat) ≤ 1 / 16 := by decide +kernel

theorem Ord.good {m : Nat} {s : St} {c : Cmd Rat} (h : Ord m s c) (hs : loc m s) : Good m s c where
  guard := h.guard
  rel := fun _ =>
    { act := rfl
      syn := fun _ => h.out
      unl := fun _ => Or.inl ⟨fun pt hpt => by
          simp only [List.mem_map] at hpt
          obtain ⟨o, ho, rfl⟩ := hpt
          obtain ⟨o', ho', _, hc⟩ := Rel2.mem_left h.out o ho
          exact Or.inl (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨o', ho', rfl⟩, (hc s).symm⟩),
        fun pt' hpt' _ => by
          simp only [List.mem_map] at hpt'
          obtain ⟨o', ho', rfl⟩ := hpt'
          obtain ⟨o, ho, hp, hc⟩ := Rel2.mem_right h.out o' ho'
          refine ⟨(o.1, o.2 s), List.mem_map.mpr ⟨o, ho, rfl⟩, ?_, hc s, ?_⟩
          · exact Rat.le_trans (q_le_sixteenth m) (h.prob o ho)
          · exact Nat.le_of_eq ((h.keep o ho s hs).2)⟩ }
  unl := fun _ _ => ⟨fun o ho => ⟨Rat.le_trans sixteenth_nonneg (h.prob o ho), (h.keep o ho s hs).1⟩, h.tot⟩
  syn := fun _ _ => ⟨fun o ho => ⟨Rat.le_trans sixteenth_nonneg (h.prob o ho), fun t ht =>
    ⟨(h.keep o ho t ht.1).1, by rw [(h.keep o ho t ht.1).2]; exact ht.2⟩⟩, h.tot⟩


set_option linter.unusedSimpArgs false

@[simp] theorem own0 (s : St) : own 0 s = s.p0 := rfl
@[simp] theorem own1 (s : St) : own 1 s = s.p1 := rfl
@[simp] theorem setOwn0 (s : St) (p : Sta) : setOwn 0 s p = { s with p0 := p } := rfl
@[simp] theorem setOwn1 (s : St) (p : Sta) : setOwn 1 s p = { s with p1 := p } := rfl
@[simp] theorem chan0 (s : St) : chan 0 s = s.c0 := rfl
@[simp] theorem chan1 (s : St) : chan 1 s = s.c1 := rfl
@[simp] theorem setChan0 (s : St) (v : Nat) : setChan 0 s v = { s with c0 := v } := rfl
@[simp] theorem setChan1 (s : St) (v : Nat) : setChan 1 s v = { s with c1 := v } := rfl

@[simp] theorem min_one_pos (n : Nat) : (0 < min n 1) = (0 < n) := by
  apply propext; constructor <;> intro h <;> omega
@[simp] theorem min_one_beq (n : Nat) : (min n 1 == 0) = (n == 0) := by
  cases n <;> simp

theorem tot_const {α β : Type} (c : Rat) (g : α → β) : ∀ l : List α, tot (l.map fun v => (c, g v)) = (l.length : Rat) * c
  | [] => by simp [tot_nil]
  | v :: l => by
    simp only [List.map_cons, tot_cons, tot_const c g l, List.length_cons]
    rw [Rat.natCast_add]; grind

/-- One field of `Ord` for a command with one certain outcome. -/
macro "ord_tac" : tactic => `(tactic| first
  | (simp [absS, absP, own, setOwn, chan, setChan, busy, free]; done)
  | (simp only [ExactO, det, tick]
     exact .cons ⟨rfl, fun t => by simp [absS, absP, go, own, setOwn, chan, setChan]⟩ .nil)
  | (intro o ho; simp only [det, tick, List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
     show (1 / 16 : Rat) ≤ 1.0; rw [one']; decide +kernel)
  | (simp only [det, tick, tot_cons, tot_nil]; rw [one']; decide +kernel)
  | (intro o ho t ht; simp only [det, tick, List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
     simp only [loc, locP, slotsum] at ht ⊢; (try simp [go, own, setOwn, chan, setChan]) <;> first | exact ht | omega)
  | (simp only [ExactO]
     exact Rel2.map (R := Eq) (fun v v' (h : v = v') => h ▸ ⟨rfl, fun t => by simp [absS, absP, go, own, setOwn]⟩)
       (Rel2.refl fun _ _ => rfl))
  | (intro o ho; dsimp only at ho; simp only [List.mem_map] at ho; obtain ⟨v, _, h⟩ := ho; subst h
     show (1 / 16 : Rat) ≤ 1 / 16; exact Rat.le_refl)
  | (dsimp only; rw [tot_const, List.length_range]; decide +kernel)
  | (intro o ho t ht; dsimp only at ho; simp only [List.mem_map] at ho; obtain ⟨v, _, h⟩ := ho; subst h
     simp only [loc, locP, slotsum] at ht ⊢; (try simp [go, own, setOwn]) <;> first | exact ht | omega))

theorem sense_ord (i : Nat) (hi : i = 0 ∨ i = 1) (m : Nat) (s : St) : ∀ c ∈ sense Rat i, Ord m s c := by
  rcases hi with rfl | rfl <;>
  simp only [sense, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ord_tac

theorem medium_ord (m : Nat) (s : St) : ∀ c ∈ medium Rat 0, Ord m s c := by
  simp only [medium, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | ord_tac | skip

theorem transmit_good (i : Nat) (hi : i = 0 ∨ i = 1) (m : Nat) (s : St) (hs : loc m s) :
    ∀ c ∈ transmit Rat i, Good m s c := by
  rcases hi with rfl | rfl <;>
  simp only [transmit, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first | (refine Ord.good ⟨?_, ?_, ?_, ?_, ?_⟩ hs <;> ord_tac) | skip
  -- the countdown of a slot count: exact when the count is 1, a variant with fewer counts above it
  · refine ⟨by simp [absS, absP], fun hg => ⟨rfl, fun _ => ?_, fun h => absurd rfl h⟩,
      fun _ hg => ⟨fun o ho => ?_, ?_⟩, fun h => absurd rfl h⟩
    · simp only [own0, own1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ASLOTTIME] at hg
      obtain ⟨⟨⟨hs5, hx⟩, hb⟩, hsl⟩ := hg
      simp only [gt_iff_lt, decide_eq_true_eq] at hsl
      by_cases h1 : s.p0.slot = 1
      · left; simp [U, det, one', variants, absS, absP, go, slotsum, q_le_one, h1, hs5, hx, hb, List.range,
          List.range.loop]
      · right
        have h2 : min (s.p0.slot - 1) 1 = 1 := by omega
        have h3 : min s.p0.slot 1 = 1 := by omega
        simp [U, det, one', variants, absS, absP, go, slotsum, q_le_one, h2, h3, hs5, hx, hb, List.range,
          List.range.loop]
        omega
    · simp only [det, List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      simp only [loc, locP] at hs
      refine ⟨by rw [one']; exact zero_le_one', ?_⟩
      simp only [loc, locP]; simp [go]; omega
    · simp only [det, tot_cons, tot_nil]; rw [one']; decide +kernel
  · refine ⟨by simp [absS, absP], fun hg => ⟨rfl, fun _ => ?_, fun h => absurd rfl h⟩,
      fun _ hg => ⟨fun o ho => ?_, ?_⟩, fun h => absurd rfl h⟩
    · simp only [own0, own1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ASLOTTIME] at hg
      obtain ⟨⟨⟨hs5, hx⟩, hb⟩, hsl⟩ := hg
      simp only [gt_iff_lt, decide_eq_true_eq] at hsl
      by_cases h1 : s.p1.slot = 1
      · left; simp [U, det, one', variants, absS, absP, go, slotsum, q_le_one, h1, hs5, hx, hb, List.range,
          List.range.loop]
      · right
        have h2 : min (s.p1.slot - 1) 1 = 1 := by omega
        have h3 : min s.p1.slot 1 = 1 := by omega
        simp [U, det, one', variants, absS, absP, go, slotsum, q_le_one, h2, h3, hs5, hx, hb, List.range,
          List.range.loop]
        omega
    · simp only [det, List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
      simp only [loc, locP] at hs
      refine ⟨by rw [one']; exact zero_le_one', ?_⟩
      simp only [loc, locP]; simp [go]; omega
    · simp only [det, tot_cons, tot_nil]; rw [one']; decide +kernel

/-! ### Setting the slot count: `MAX_BACKOFF + 1` commands, one enabled -/

theorem filter_range_map {β : Type} (b : Nat) (B : Bool) (f : Nat → β) (g : β → Bool)
    (hg : ∀ k, g (f k) = (B && b == k)) :
    ∀ n, ((List.range n).map f).filter g = if B && b < n then [f b] else []
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.filter_append, filter_range_map b B f g hg n]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hg]
    by_cases hB : B = true
    · subst hB
      by_cases h2 : b = n
      · subst h2; simp
      · have : (b < n + 1) = (b < n) := by apply propext; omega
        simp [h2, this]
    · simp [hB]

/-- The slot command for `bc = k`. -/
def slotCmd (m i k : Nat) : Cmd Rat :=
  { guard := fun s => (own i s).s == 3 && ((own i s).x == DIFS || (own i s).x == DIFS - 1) && (own i s).bc == k,
    outcomes := fun s => (List.range (2 ^ k)).map fun v => (1.0 / Weight.ofNat (2 ^ k), fun t =>
      let t' := go i 4 0 t
      setOwn i t' { own i t' with slot := v, bc := min ((own i s).bc + 1) m }) }

theorem setSlot_eq (m i : Nat) : setSlot Rat m i = (List.range (m + 1)).map (slotCmd m i) := rfl

def base (i : Nat) (s : St) : Bool := (own i s).s == 3 && ((own i s).x == DIFS || (own i s).x == DIFS - 1)

theorem setSlot_filter (m i : Nat) (s : St) (h : (own i s).bc ≤ m) :
    (setSlot Rat m i).filter (·.guard s) = if base i s then [slotCmd m i (own i s).bc] else [] := by
  rw [setSlot_eq, filter_range_map (own i s).bc (base i s) (slotCmd m i) (fun c => c.guard s) (fun k => rfl)]
  cases base i s <;> simp; omega

theorem slot_pos (k : Nat) : (0 : Rat) ≤ 1.0 / Weight.ofNat (2 ^ k) := by
  rw [one', ofNat_rat, inv_two_pow]; exact Rat.pow_nonneg (by decide +kernel)

theorem slot_tot (k : Nat) {β : Type} (g : Nat → β) :
    tot ((List.range (2 ^ k)).map fun v => ((1.0 : Rat) / Weight.ofNat (2 ^ k), g v)) = 1 := by
  rw [tot_const, List.length_range, one', ofNat_rat]
  have : ((2 ^ k : Nat) : Rat) ≠ 0 := by
    have := Nat.two_pow_pos k
    have : (0 : Rat) < ((2 ^ k : Nat) : Rat) := Rat.natCast_pos.mpr this
    grind
  grind

theorem slot_frame (i : Nat) (hi : i = 0 ∨ i = 1) (m : Nat) (s : St) (hs : loc m s) :
    ∀ c ∈ setSlot Rat m i, c.act = "" ∧ (c.guard s = true →
      (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ loc m (o.2 s)) ∧ tot (c.outcomes s) = 1) := by
  intro c hc
  rw [setSlot_eq] at hc
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  refine ⟨rfl, fun hg => ⟨fun o ho => ?_, slot_tot k _⟩⟩
  simp only [slotCmd, List.mem_map, List.mem_range] at ho
  obtain ⟨v, hv, h⟩ := ho
  subst h
  refine ⟨slot_pos k, ?_⟩
  have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [slotCmd, Bool.and_eq_true, beq_iff_eq] at hg
  simp only [loc, locP] at hs ⊢
  rcases hi with rfl | rfl <;> simp [go] <;> omega

theorem slot_rel (i : Nat) (hi : i = 0 ∨ i = 1) (m : Nat) (s : St) (hs : loc m s) (hb : base i s = true) :
    CmdRel absS (U m s) s (slotCmd m i (own i s).bc) (slotCmd 0 i 0) where
  act := rfl
  syn := fun h => absurd rfl h
  unl := fun _ => by
    have hk : (own i s).bc ≤ m := by rcases hi with rfl | rfl <;> simp [loc, locP] at hs ⊢ <;> omega
    left
    refine ⟨fun pt hpt => ?_, fun pt' hpt' _ => ?_⟩
    · simp only [slotCmd, List.mem_map, List.mem_range] at hpt
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hpt
      simp only [base, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, DIFS] at hb
      by_cases h0 : v = 0
      · left; subst h0
        rcases hi with rfl | rfl <;> simp [slotCmd, absS, absP, go]
      · right
        rcases hi with rfl | rfl <;> simp only [own0, own1] at hb <;>
          simp [variants, absS, absP, go, List.range, List.range.loop, hb] <;> first | (left; omega) | (right; omega)
    · simp only [slotCmd, List.mem_map, List.mem_range, Nat.pow_zero, List.range_one, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hpt'
      subst hpt'
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.two_pow_pos _), rfl⟩, rfl⟩,
        q_le_slot hk, ?_, ?_⟩
      · rcases hi with rfl | rfl <;> simp [absS, absP, go]
      · rcases hi with rfl | rfl <;> simp [slotsum, go]

/-! ### The modules related -/

theorem filter_same (m : Nat) (s : St) (l : List (Cmd Rat)) (h : ∀ c ∈ l, Good m s c) :
    Rel2 (CmdRel absS (U m s) s) (l.filter (·.guard s)) (l.filter (·.guard (absS s))) := by
  rw [List.filter_congr (q := fun c => c.guard s) (fun c hc => (h c hc).guard)]
  exact Rel2.refl fun c hc => by
    rw [List.mem_filter] at hc
    exact (h c hc.1).rel hc.2

theorem medium_rel (m : Nat) (s : St) (hs : loc m s) :
    ModRel absS (U m s) s (medium Rat 0) (medium Rat 0) :=
  ⟨rfl, fun _ => rfl, filter_same m s _ fun c hc => (medium_ord m s c hc).good hs⟩

theorem setSlot_acts (m i : Nat) : (setSlot Rat m i).filterMap actOf = [] := by
  rw [setSlot_eq]; simp [actOf, slotCmd, List.filterMap_map]

theorem setSlot_any (m i : Nat) (a : String) :
    (setSlot Rat m i).any (·.act == a) = (setSlot Rat 0 i).any (·.act == a) := by
  rw [setSlot_eq, setSlot_eq]; simp [slotCmd]
  show (List.range (m + 1)).any (fun _ => "" == a) = ("" == a)
  rw [List.range_succ, List.any_append]
  cases ("" == a) <;> simp

theorem base_absS (i : Nat) (hi : i = 0 ∨ i = 1) (s : St) : base i (absS s) = base i s := by
  rcases hi with rfl | rfl <;> rfl

theorem station_rel (i : Nat) (hi : i = 0 ∨ i = 1) (m : Nat) (s : St) (hs : loc m s) :
    ModRel absS (U m s) s (station Rat m i) (station Rat 0 i) where
  acts := by simp only [station, List.filterMap_append, setSlot_acts]
  any a := by simp only [station, List.any_append, setSlot_any]
  en := by
    simp only [station, List.filter_append]
    have hk : (own i s).bc ≤ m := by rcases hi with rfl | rfl <;> simp [loc, locP] at hs ⊢ <;> omega
    have hk0 : (own i (absS s)).bc ≤ 0 := by rcases hi with rfl | rfl <;> simp [absS, absP]
    refine Rel2.append (Rel2.append (filter_same m s _ fun c hc => (sense_ord i hi m s c hc).good hs) ?_)
      (filter_same m s _ (transmit_good i hi m s hs))
    rw [setSlot_filter m i s hk, setSlot_filter 0 i (absS s) hk0, base_absS i hi]
    have h0 : (own i (absS s)).bc = 0 := by omega
    rw [h0]
    split
    · exact .cons (slot_rel i hi m s hs (by assumption)) .nil
    · exact .nil

def modsAt (m : Nat) : List (List (Cmd Rat)) := [medium Rat 0, station Rat m 0, station Rat m 1]

theorem mods_rel (m : Nat) (s : St) (hs : loc m s) :
    Rel2 (ModRel absS (U m s) s) (modsAt m) (modsAt 0) :=
  .cons (medium_rel m s hs) (.cons (station_rel 0 (.inl rfl) m s hs) (.cons (station_rel 1 (.inr rfl) m s hs) .nil))

theorem chain_choices (m : Nat) : (chainOf Rat m 0).choices = choicesOf (modsAt m) := rfl

/-- The concrete choices form distributions keeping `loc`; a synchronised one adds no slot counts. -/
theorem mods_frame (m : Nat) (s : St) (hs : loc m s) :
    ∀ c ∈ choicesOf (modsAt m) s, (∀ pt ∈ c.2, 0 ≤ pt.1 ∧ loc m pt.2) ∧ wsum c.2 (fun _ => 1) = 1 ∧
      (c.1 ≠ "" → ∀ pt ∈ c.2, loc m pt.2 ∧ slotsum pt.2 ≤ slotsum s) := by
  have hgood : ∀ mod ∈ modsAt m, ∀ c ∈ mod, Good m s c ∨ (c.act = "" ∧ (c.guard s = true →
      (∀ o ∈ c.outcomes s, 0 ≤ o.1 ∧ loc m (o.2 s)) ∧ tot (c.outcomes s) = 1)) := by
    intro mod hmod c hc
    simp only [modsAt, List.mem_cons, List.not_mem_nil, or_false] at hmod
    rcases hmod with rfl | rfl | rfl
    · exact .inl ((medium_ord m s c hc).good hs)
    all_goals
      simp only [station, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · first | exact .inl ((sense_ord 0 (.inl rfl) m s c hc).good hs) | exact .inl ((sense_ord 1 (.inr rfl) m s c hc).good hs)
      · first | exact .inr (slot_frame 0 (.inl rfl) m s hs c hc) | exact .inr (slot_frame 1 (.inr rfl) m s hs c hc)
      · first | exact .inl (transmit_good 0 (.inl rfl) m s hs c hc) | exact .inl (transmit_good 1 (.inr rfl) m s hs c hc)
  refine frame_lift (modsAt m) s (loc m) (fun t => loc m t ∧ slotsum t ≤ slotsum s) ⟨hs, Nat.le_refl _⟩
    (fun _ h => h.1) (fun mod hmod c hc ha hg => ?_) (fun mod hmod c hc ha hg => ?_)
  · rcases hgood mod hmod c hc with h | h
    · exact h.unl ha hg
    · exact h.2 hg
  · rcases hgood mod hmod c hc with h | h
    · exact h.syn ha hg
    · exact absurd h.1 ha

/-! ## From an abstract certificate to every MAX_BACKOFF -/

/-- Every variable, as digits in base 16 (each is below 16 in an abstract state). -/
def fields (s : St) : List Nat :=
  [s.col, s.c0, s.c1, s.p0.x, s.p0.s, s.p0.slot, s.p0.backoff, s.p0.bc,
   s.p1.x, s.p1.s, s.p1.slot, s.p1.backoff, s.p1.bc]
def code (s : St) : Nat := (fields s).foldl (fun c f => c * 16 + f) 0
def decode (i : Nat) : St :=
  let d (j : Nat) : Nat := i / 16 ^ (12 - j) % 16
  { col := d 0, c0 := d 1, c1 := d 2, p0 := ⟨d 3, d 4, d 5, d 6, d 7⟩, p1 := ⟨d 8, d 9, d 10, d 11, d 12⟩ }

section Assembly
variable (tab : Tab Nat)

/-- An abstract state is in the table. -/
def mem (a : St) : Bool := memTab code decode tab a
/-- Its rank, at most 181. -/
def R (a : St) : Nat := min (tab.get (code a) 0) 181

/-- The abstract model: MAX_BACKOFF = 0. -/
abbrev C0 : ChainOf Rat St := chainOf Rat 0 0

/-- An abstract state outside the goal: every choice stays in the table and has a step of probability at
least 1/16 to a lower rank, and its variants are in the table. -/
def checkState (a : St) : Bool :=
  bothSent a || ((choices C0 a).all (fun c => c.2.all (fun pt => mem tab pt.2) &&
    c.2.any (fun pt => decide ((1 / 16 : Rat) ≤ pt.1) && decide (R tab pt.2 < R tab a))) &&
    (variants a).all (mem tab))

/-- The invariant: the abstraction in the table, and every `bc` at most MAX_BACKOFF with slot counts
below 2^MAX_BACKOFF. -/
def inv (m : Nat) (s : St) : Prop := mem tab (absS s) = true ∧ loc m s

/-- The rank: 182 for each slot count, then the abstraction's rank. -/
def rank (s : St) : Nat := 182 * slotsum s + R tab (absS s)

theorem R_le (a : St) : R tab a ≤ 181 := Nat.min_le_right _ _

theorem bothSent_absS (s : St) : bothSent (absS s) = bothSent s := rfl

theorem mem_choices {C : ChainOf Rat St} {a : St} {c : String × List (Rat × St)} (h : c ∈ C.choices a) :
    c ∈ choices C a := by
  unfold choices; split
  · rename_i he; rw [he] at h; simp at h
  · exact h

theorem step_all (hall : ∀ a, mem tab a = true → checkState tab a = true) (m : Nat) :
    ∀ s, inv tab m s → bothSent s = false → ∀ c ∈ choices (chainOf Rat m 0) s,
      (∀ pt ∈ c.2, inv tab m pt.2 ∧ 0 ≤ pt.1) ∧ wsum c.2 (fun _ => 1) = 1 ∧
      ∃ pt ∈ c.2, q m ≤ pt.1 ∧ rank tab pt.2 < rank tab s := by
  intro s ⟨hmem, hloc⟩ hg c hc
  have hchk := hall _ hmem
  have hg' : bothSent (absS s) = false := by rw [bothSent_absS]; exact hg
  simp only [checkState, hg', Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hchk
  obtain ⟨hch, hvar⟩ := hchk
  have hrel := lift absS (U m s) s (mods_rel m s hloc)
  have hne0 : choicesOf (modsAt 0) (absS s) ≠ [] := by
    intro he
    have : choices C0 (absS s) = [("(deadlock)", [(1, absS s)])] := by
      unfold choices; rw [chain_choices, he]
    obtain ⟨_, pt, hpt, _, hR⟩ := hch _ (by rw [this]; exact List.mem_singleton_self _)
    simp only [List.mem_singleton] at hpt
    subst hpt
    exact Nat.lt_irrefl _ hR
  have hneM : choicesOf (modsAt m) s ≠ [] := fun he => hne0 ((Rel2.nil_iff hrel).mp he)
  have hcM : c ∈ choicesOf (modsAt m) s := by
    unfold choices at hc; rw [chain_choices] at hc; split at hc
    · rename_i he; exact absurd he hneM
    · exact hc
  obtain ⟨c', hc', hcr⟩ := Rel2.mem_left hrel c hcM
  obtain ⟨hcl', pt', hpt', h16, hR⟩ := hch c' (mem_choices hc')
  obtain ⟨hnn, hw, hsyn⟩ := mods_frame m s hloc c hcM
  have hRs : ∀ pt ∈ c.2, slotsum pt.2 ≤ slotsum s → R tab (absS pt.2) < R tab (absS s) →
      rank tab pt.2 < rank tab s := fun pt _ h1 h2 => by unfold rank; omega
  refine ⟨fun pt hpt => ⟨⟨?_, (hnn pt hpt).2⟩, (hnn pt hpt).1⟩, hw, ?_⟩
  · rcases hcr with ⟨_, hU⟩ | ⟨_, hE⟩
    · rcases hU with ⟨hU1, _⟩ | ⟨_, hU2⟩
      · rcases hU1 pt hpt with h | h
        · obtain ⟨x, hx, he⟩ := List.mem_map.mp h
          rw [← he]; exact hcl' x hx
        · exact hvar _ h
      · exact hvar _ (hU2 pt hpt).1
    · obtain ⟨x, hx, _, he⟩ := Rel2.mem_left hE pt hpt
      rw [he]; exact hcl' x hx
  · rcases hcr with ⟨_, hU⟩ | ⟨hn, hE⟩
    · rcases hU with ⟨_, hU2⟩ | ⟨hne, hU3⟩
      · obtain ⟨pt, hpt, hq, he, hsl⟩ := hU2 pt' hpt' h16
        exact ⟨pt, hpt, hq, hRs pt hpt hsl (by rw [he]; exact hR)⟩
      · obtain ⟨pt, hpt⟩ := List.exists_mem_of_ne_nil c.2 hne
        obtain ⟨_, hlt, hq⟩ := hU3 pt hpt
        refine ⟨pt, hpt, hq, ?_⟩
        have := R_le tab (absS pt.2)
        unfold rank; omega
    · obtain ⟨pt, hpt, hp, he⟩ := Rel2.mem_right hE pt' hpt'
      refine ⟨pt, hpt, ?_, hRs pt hpt (hsyn hn pt hpt).2 (by rw [he]; exact hR)⟩
      rw [hp]; exact Rat.le_trans (q_le_sixteenth m) h16

theorem frame (hall : ∀ a, mem tab a = true → checkState tab a = true) (m : Nat) :
    MFrame (chainOf Rat m 0) bothSent (inv tab m) :=
  ⟨fun s hs hg c hc pt hpt => ((step_all tab hall m s hs hg c hc).1 pt hpt).1,
   fun s hs hg c hc pt hpt => ((step_all tab hall m s hs hg c hc).1 pt hpt).2,
   fun s hs hg c hc => (step_all tab hall m s hs hg c hc).2.1⟩

theorem rank_le (m : Nat) (s : St) (hs : inv tab m s) : rank tab s ≤ 182 * (2 * 2 ^ m) + 181 := by
  have := R_le tab (absS s)
  obtain ⟨_, ⟨_, h0⟩, ⟨_, h1⟩⟩ := hs
  unfold rank slotsum; omega

theorem loc_init (m : Nat) : loc m init := by
  simp only [loc, locP, init]; exact ⟨⟨Nat.zero_le _, Nat.two_pow_pos m⟩, ⟨Nat.zero_le _, Nat.two_pow_pos m⟩⟩

/-- `P>=1 [ F s1=12 & s2=12 ]` for every MAX_BACKOFF, from an abstract certificate. -/
theorem sent_of (hall : ∀ a, mem tab a = true → checkState tab a = true) (hinit : mem tab init = true)
    (m : Nat) : PminProb (chainOf Rat m 0) bothSent init 1 :=
  (MinCert.one (inv tab m) (frame tab hall m) (rank tab) _ (rank_le tab m) (q m) (q_pos m) (q_le_one m)
    fun s hs hg c hc => (step_all tab hall m s hs hg c hc).2.2).pminProb ⟨hinit, loc_init m⟩

end Assembly

end PrismExamples.Proofs.Wlan
