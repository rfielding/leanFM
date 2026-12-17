import LeanFM.Probabilistic

/-! Exact answers to a DTMC's questions, and certificates that prove them
(clause selfhost.logic.probabilistic-proofs).

A model written once over its weight type (`ChainOf W σ` with `[Weight W]`) is checked as floats and proved
over `Rat`, exact rationals in Lean's core, so no float enters a proof. Its meaning needs no measure theory:
`reach C goal n s` is the probability of reaching `goal` from `s` within `n` steps, and `cumul C goal rew n s`
the expected reward collected before reaching it within `n` steps, both rationals defined by recursion over
`n`, combining several commands and deadlocks as `build` does (`dist`). The probability of reaching `goal`
(PRISM's `P=? [F goal]`) is `v` when every bounded probability is at most `v` and some comes within any
`ε > 0` of it (`ReachProb`); an expected reward (`R=? [F goal]`) is `v` when `goal` is reached with
probability 1 and the bounded rewards approach `v` likewise (`ExpReward`).

A `Cert` proves a probability: states closed under the chain's steps, distributions of weights at least 0
summing to 1, a value per state that is 1 on the goal and a fixed point elsewhere, and from each state of
value above 0 the goal reached within `steps` steps with probability at least `δ`. `Cert.reachProb` proves,
once for every chain, that the value is the probability: no bounded probability exceeds it (by induction on
`n`), and what is missing shrinks by `1 - δ` every `steps` steps, so geometrically. `RewardCert` does the same
for an expected reward. `Cert.ofRanks` gives the progress condition from a ranking: from each state of value
above 0 one step of weight at least `q` to a state of lower rank (or the goal). `check` decides a concrete
certificate over a finite list of states, for the kernel to evaluate (`decide +kernel`). -/

namespace LeanFM.Probabilistic.Exact

variable {σ : Type}

/-- `Σ p · f t` over a distribution. -/
def wsum (d : List (Rat × σ)) (f : σ → Rat) : Rat :=
  d.foldr (fun pt a => pt.1 * f pt.2 + a) 0

/-- A DTMC state's successors as `build` combines them: several enabled commands each with probability
`1/k`, none a self-loop. -/
def dist (C : ChainOf Rat σ) (s : σ) : List (Rat × σ) :=
  match C.choices s with
  | [] => [(1, s)]
  | [(_, d)] => d
  | raw => raw.flatMap fun c => c.2.map fun pt => (pt.1 / raw.length, pt.2)

/-- The probability of reaching `goal` from `s` within `n` steps. -/
def reach (C : ChainOf Rat σ) (goal : σ → Bool) : Nat → σ → Rat
  | 0, s => if goal s then 1 else 0
  | n + 1, s => if goal s then 1 else wsum (dist C s) (reach C goal n)

/-- The probability of not having reached `goal` from `s` within `n` steps. -/
def avoid (C : ChainOf Rat σ) (goal : σ → Bool) : Nat → σ → Rat
  | 0, s => if goal s then 0 else 1
  | n + 1, s => if goal s then 0 else wsum (dist C s) (avoid C goal n)

/-- The expected reward collected before reaching `goal` from `s`, within `n` steps; `rew s` is earned on
leaving `s`. -/
def cumul (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) : Nat → σ → Rat
  | 0, _ => 0
  | n + 1, s => if goal s then 0 else rew s + wsum (dist C s) (cumul C goal rew n)

/-- `v` is the least upper bound of `f`: no `f n` exceeds it, and some comes within any `ε > 0`. -/
def IsLimit (f : Nat → Rat) (v : Rat) : Prop :=
  (∀ n, f n ≤ v) ∧ ∀ ε : Rat, 0 < ε → ∃ n, v - ε < f n

/-- PRISM's `P=? [F goal]` from `s` is `v`. -/
def ReachProb (C : ChainOf Rat σ) (goal : σ → Bool) (s : σ) (v : Rat) : Prop :=
  IsLimit (fun n => reach C goal n s) v

/-- PRISM's `R=? [F goal]` from `s` is `v`: `goal` is reached with probability 1 (else PRISM answers
infinity), and the expected reward collected before it is `v`. -/
def ExpReward (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (s : σ) (v : Rat) : Prop :=
  ReachProb C goal s 1 ∧ IsLimit (fun n => cumul C goal rew n s) v

/-! ### Weighted sums -/

theorem wsum_nil (f : σ → Rat) : wsum [] f = 0 := rfl

theorem wsum_cons (pt : Rat × σ) (d : List (Rat × σ)) (f : σ → Rat) :
    wsum (pt :: d) f = pt.1 * f pt.2 + wsum d f := rfl

theorem wsum_sub (d : List (Rat × σ)) (f g : σ → Rat) :
    wsum d f - wsum d g = wsum d (fun t => f t - g t) := by
  induction d with
  | nil => simp only [wsum_nil]; grind
  | cons pt d ih => simp only [wsum_cons]; rw [← ih]; grind

theorem wsum_add (d : List (Rat × σ)) (f g : σ → Rat) :
    wsum d f + wsum d g = wsum d (fun t => f t + g t) := by
  induction d with
  | nil => simp only [wsum_nil]; grind
  | cons pt d ih => simp only [wsum_cons]; rw [← ih]; grind

theorem wsum_mul (d : List (Rat × σ)) (c : Rat) (f : σ → Rat) :
    wsum d (fun t => c * f t) = c * wsum d f := by
  induction d with
  | nil => simp [wsum_nil]
  | cons pt d ih => simp only [wsum_cons]; rw [ih]; grind

theorem wsum_const (d : List (Rat × σ)) (c : Rat) :
    wsum d (fun _ => c) = c * wsum d (fun _ => 1) := by
  have := wsum_mul d c (fun _ => 1); simp only [Rat.mul_one] at this; exact this

theorem wsum_mono {d : List (Rat × σ)} {f g : σ → Rat} (hp : ∀ pt ∈ d, 0 ≤ pt.1)
    (h : ∀ pt ∈ d, f pt.2 ≤ g pt.2) : wsum d f ≤ wsum d g := by
  induction d with
  | nil => exact Rat.le_refl
  | cons pt d ih =>
    simp only [wsum_cons]
    have h1 := Rat.mul_le_mul_of_nonneg_left (h pt (by simp)) (hp pt (by simp))
    have h2 := ih (fun q hq => hp q (by simp [hq])) (fun q hq => h q (by simp [hq]))
    grind

theorem wsum_nonneg {d : List (Rat × σ)} {f : σ → Rat} (hp : ∀ pt ∈ d, 0 ≤ pt.1)
    (h : ∀ pt ∈ d, 0 ≤ f pt.2) : 0 ≤ wsum d f := by
  have := wsum_mono (f := fun _ => 0) (g := f) hp h
  rwa [wsum_const, Rat.zero_mul] at this

/-- One successor's share is at most the whole sum, when every term is at least 0. -/
theorem wsum_ge_term {d : List (Rat × σ)} {f : σ → Rat} (hp : ∀ pt ∈ d, 0 ≤ pt.1)
    (h : ∀ pt ∈ d, 0 ≤ f pt.2) {pt : Rat × σ} (hpt : pt ∈ d) : pt.1 * f pt.2 ≤ wsum d f := by
  induction d with
  | nil => simp at hpt
  | cons q d ih =>
    simp only [wsum_cons]
    have hq := Rat.mul_nonneg (hp q (by simp)) (h q (by simp))
    have hrest := wsum_nonneg (d := d) (f := f) (fun r hr => hp r (by simp [hr])) (fun r hr => h r (by simp [hr]))
    rcases List.mem_cons.mp hpt with rfl | hd
    · grind
    · have := ih (fun r hr => hp r (by simp [hr])) (fun r hr => h r (by simp [hr])) hd
      grind

/-! ### Geometric decay -/

theorem pow_decay {δ : Rat} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : Nat) :
    (1 - δ) ^ j * (1 + j * δ) ≤ 1 := by
  induction j with
  | zero => simp only [Rat.pow_zero]; grind
  | succ j ih =>
    rw [Rat.pow_succ]
    have hr : 0 ≤ (1 - δ) ^ j := Rat.pow_nonneg (by grind)
    have key : (1 - δ) * (1 + ((j + 1 : Nat) : Rat) * δ) ≤ 1 + (j : Rat) * δ := by
      have hd : 0 ≤ δ * δ * ((j : Rat) + 1) :=
        Rat.mul_nonneg (Rat.mul_nonneg h0 h0) (by have := Rat.natCast_nonneg (a := j); grind)
      simp only [Rat.natCast_add]; grind
    have := Rat.mul_le_mul_of_nonneg_left key hr
    grind

theorem pow_le_one' {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∀ n : Nat, q ^ n ≤ 1
  | 0 => by simp only [Rat.pow_zero]; grind
  | n + 1 => by
    rw [Rat.pow_succ]
    have := pow_le_one' h0 h1 n
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg h0 : 0 ≤ q ^ n)
    grind

/-- Powers of a weight at most 1 only fall. -/
theorem pow_anti {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1) {a b : Nat} (h : a ≤ b) : q ^ b ≤ q ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear h
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    rw [← Nat.add_assoc, Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.pow_nonneg h0 : 0 ≤ q ^ (a + k))
    grind

/-- Some natural exceeds any rational. -/
theorem exists_nat_gt (q : Rat) : ∃ j : Nat, q < j := by
  refine ⟨q.ceil.toNat + 1, ?_⟩
  have h1 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have h2 : (q.ceil : Rat) ≤ ((q.ceil.toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
  have h3 : ((q.ceil.toNat : Int) : Rat) = (q.ceil.toNat : Rat) := Rat.intCast_natCast _
  rw [Rat.natCast_add]
  grind

/-- `Y · (1 - δ)^j` falls below any `ε > 0`. -/
theorem geom_small {δ Y ε : Rat} (h0 : 0 < δ) (h1 : δ ≤ 1) (hY : 0 ≤ Y) (hε : 0 < ε) :
    ∃ j : Nat, Y * (1 - δ) ^ j < ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (Y / (δ * ε))
  refine ⟨j, ?_⟩
  have hd := pow_decay (Rat.le_of_lt h0) h1 j
  have hr : 0 ≤ (1 - δ) ^ j := Rat.pow_nonneg (by grind)
  have hpos : 0 < δ * ε := Rat.mul_pos h0 hε
  -- Y < j δ ε, so Y (1-δ)^j ≤ Y / (1 + jδ) < ε
  have hY' : Y < (j : Rat) * (δ * ε) := by
    have := (Rat.div_lt_iff hpos).mp hj; grind
  have hj0 : 0 ≤ (j : Rat) := Rat.natCast_nonneg
  have hm : Y * ((1 - δ) ^ j * (1 + j * δ)) ≤ Y := by
    have := Rat.mul_le_mul_of_nonneg_left hd hY; grind
  have hrj : (1 - δ) ^ j * ((j : Rat) * δ) ≤ 1 := by
    have : 0 ≤ (1 - δ) ^ j := hr; grind
  have : Y * (1 - δ) ^ j * ((j : Rat) * δ) ≤ Y := by
    have := Rat.mul_le_mul_of_nonneg_left hrj hY; grind
  -- if Y (1-δ)^j ≥ ε then Y (1-δ)^j · jδ ≥ ε · jδ > Y
  apply Rat.not_le.mp
  intro hge
  have h4 : ε * ((j : Rat) * δ) ≤ Y * (1 - δ) ^ j * ((j : Rat) * δ) :=
    Rat.mul_le_mul_of_nonneg_right hge (Rat.mul_nonneg hj0 (Rat.le_of_lt h0))
  grind

/-! ### Certificates for a probability -/

/-- A certificate that `x s` is the probability of reaching `goal` from every state `s` satisfying `inv`. -/
structure Cert (C : ChainOf Rat σ) (goal : σ → Bool) (x : σ → Rat) where
  inv : σ → Prop
  closed : ∀ s, inv s → goal s = false → ∀ pt ∈ dist C s, inv pt.2
  nonneg : ∀ s, inv s → goal s = false → ∀ pt ∈ dist C s, 0 ≤ pt.1
  total : ∀ s, inv s → goal s = false → wsum (dist C s) (fun _ => 1) = 1
  lower : ∀ s, inv s → 0 ≤ x s
  upper : ∀ s, inv s → x s ≤ 1
  onGoal : ∀ s, inv s → goal s = true → x s = 1
  fixed : ∀ s, inv s → goal s = false → x s = wsum (dist C s) x
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → 0 < x s → δ ≤ reach C goal steps s

/-- The chain's own facts a certificate needs, without values: closed, weights at least 0, summing to 1. -/
structure Frame (C : ChainOf Rat σ) (goal : σ → Bool) (inv : σ → Prop) : Prop where
  closed : ∀ s, inv s → goal s = false → ∀ pt ∈ dist C s, inv pt.2
  nonneg : ∀ s, inv s → goal s = false → ∀ pt ∈ dist C s, 0 ≤ pt.1
  total : ∀ s, inv s → goal s = false → wsum (dist C s) (fun _ => 1) = 1

variable {C : ChainOf Rat σ} {goal : σ → Bool}

theorem Frame.reach_nonneg {inv : σ → Prop} (F : Frame C goal inv) :
    ∀ n s, inv s → 0 ≤ reach C goal n s := by
  intro n; induction n with
  | zero => intro s _; simp only [reach]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reach]; split
    · grind
    · rename_i hg
      exact wsum_nonneg (F.nonneg s hs (by simpa using hg)) fun pt h => ih _ (F.closed s hs (by simpa using hg) pt h)

theorem Frame.reach_le_one {inv : σ → Prop} (F : Frame C goal inv) :
    ∀ n s, inv s → reach C goal n s ≤ 1 := by
  intro n; induction n with
  | zero => intro s _; simp only [reach]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reach]; split
    · grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      have := wsum_mono (f := reach C goal n) (g := fun _ => 1) (F.nonneg s hs hg')
        fun pt h => ih _ (F.closed s hs hg' pt h)
      rw [F.total s hs hg'] at this; exact this

/-- More steps never lower the probability. -/
theorem Frame.reach_mono {inv : σ → Prop} (F : Frame C goal inv) :
    ∀ n s, inv s → reach C goal n s ≤ reach C goal (n + 1) s := by
  intro n; induction n with
  | zero =>
    intro s hs; simp only [reach]; split
    · exact Rat.le_refl
    · rename_i hg
      exact wsum_nonneg (F.nonneg s hs (by simpa using hg))
        fun pt h => F.reach_nonneg 0 _ (F.closed s hs (by simpa using hg) pt h)
  | succ n ih =>
    intro s hs; simp only [reach]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact wsum_mono (F.nonneg s hs hg') fun pt h => ih _ (F.closed s hs hg' pt h)

theorem Frame.reach_mono_le {inv : σ → Prop} (F : Frame C goal inv) {m n : Nat} (h : m ≤ n) :
    ∀ s, inv s → reach C goal m s ≤ reach C goal n s := by
  intro s hs
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Rat.le_refl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hl | hl
    · exact Rat.le_trans (ih (by omega)) (F.reach_mono n s hs)
    · have : m = n + 1 := by omega
      subst this; exact Rat.le_refl

theorem Frame.reach_add_avoid {inv : σ → Prop} (F : Frame C goal inv) :
    ∀ n s, inv s → reach C goal n s + avoid C goal n s = 1 := by
  intro n; induction n with
  | zero => intro s _; simp only [reach, avoid]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reach, avoid]; split
    · grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [wsum_add, ← F.total s hs hg']
      -- the two sums agree term by term
      have : ∀ d : List (Rat × σ), (∀ pt ∈ d, inv pt.2) →
          wsum d (fun t => reach C goal n t + avoid C goal n t) = wsum d (fun _ => 1) := by
        intro d hd; induction d with
        | nil => rfl
        | cons pt d ihd =>
          simp only [wsum_cons]; rw [ih _ (hd pt (by simp)), ihd fun q hq => hd q (by simp [hq])]
      exact this _ (F.closed s hs hg')

theorem Cert.frame {x : σ → Rat} (c : Cert C goal x) : Frame C goal c.inv := ⟨c.closed, c.nonneg, c.total⟩

/-- No bounded probability exceeds the certified value. -/
theorem Cert.reach_le {x : σ → Rat} (c : Cert C goal x) : ∀ n s, c.inv s → reach C goal n s ≤ x s := by
  intro n; induction n with
  | zero =>
    intro s hs; simp only [reach]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [reach]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [c.fixed s hs hg']
      exact wsum_mono (c.nonneg s hs hg') fun pt h => ih _ (c.closed s hs hg' pt h)

/-- What is missing after `n + k` steps is at most what was missing after `n`, times the probability of
avoiding the goal for `k` more. -/
theorem Cert.missing {x : σ → Rat} (c : Cert C goal x) (n : Nat) (E : Rat)
    (hE : ∀ t, c.inv t → x t - reach C goal n t ≤ E) :
    ∀ k s, c.inv s → x s - reach C goal (n + k) s ≤ E * avoid C goal k s := by
  intro k; induction k with
  | zero =>
    intro s hs; simp only [avoid, Nat.add_zero]; split
    · rename_i hg
      cases n <;> simp only [reach, hg, ite_true] <;> rw [c.onGoal s hs hg] <;> grind
    · grind [hE s hs]
  | succ k ih =>
    intro s hs; simp only [avoid, reach]; split
    · rename_i hg; rw [c.onGoal s hs hg]; grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [c.fixed s hs hg', wsum_sub, ← wsum_mul]
      exact wsum_mono (c.nonneg s hs hg') fun pt h => ih _ (c.closed s hs hg' pt h)

theorem Cert.decay {x : σ → Rat} (c : Cert C goal x) :
    ∀ j s, c.inv s → x s - reach C goal (j * c.steps) s ≤ (1 - c.δ) ^ j := by
  intro j; induction j with
  | zero =>
    intro s hs; simp only [Nat.zero_mul, Rat.pow_zero]
    have := c.frame.reach_nonneg 0 s hs; have := c.upper s hs; grind
  | succ j ih =>
    intro s hs
    have hm := c.missing (j * c.steps) _ ih c.steps s hs
    rw [show (j + 1) * c.steps = j * c.steps + c.steps by rw [Nat.succ_mul]]
    have hE : 0 ≤ (1 - c.δ) ^ j := Rat.pow_nonneg (by have := c.δle; grind)
    rw [Rat.pow_succ]
    by_cases hx : 0 < x s
    · have hp := c.progress s hs hx
      have ha := c.frame.reach_add_avoid c.steps s hs
      have : avoid C goal c.steps s ≤ 1 - c.δ := by grind
      have := Rat.mul_le_mul_of_nonneg_left this hE
      grind
    · have := c.frame.reach_nonneg (j * c.steps + c.steps) s hs
      have : 0 ≤ (1 - c.δ) ^ j * (1 - c.δ) := Rat.mul_nonneg hE (by have := c.δle; grind)
      grind

/-- A certificate proves the probability of reaching `goal`, `P=? [F goal]`, from each state it covers. -/
theorem Cert.reachProb {x : σ → Rat} (c : Cert C goal x) {s : σ} (hs : c.inv s) :
    ReachProb C goal s (x s) := by
  refine ⟨fun n => c.reach_le n s hs, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := geom_small (Y := 1) c.δpos c.δle (by grind) hε
  refine ⟨j * c.steps, ?_⟩
  have := c.decay j s hs
  simp only [Rat.one_mul] at hj
  show x s - ε < reach C goal (j * c.steps) s
  grind

/-! ### Progress from a ranking -/

/-- From each state of value above 0 that is not the goal, one step of weight at least `q` to a state of
lower rank that is the goal or of value above 0 gives probability at least `q ^ rank` of reaching the goal
within `rank` steps. -/
theorem Frame.reach_rank {inv : σ → Prop} (F : Frame C goal inv) {x : σ → Rat} (rank : σ → Nat) {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → 0 < x s →
      ∃ pt ∈ dist C s, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2)) :
    ∀ r s, rank s = r → inv s → (goal s = true ∨ 0 < x s) → q ^ r ≤ reach C goal r s := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro s hr hs hx
    cases hgs : goal s with
    | true =>
      have : reach C goal r s = 1 := by cases r <;> simp [reach, hgs]
      rw [this]; exact pow_le_one' hq0 hq1 _
    | false =>
      have hx' : 0 < x s := by simpa [hgs] using hx
      obtain ⟨pt, hpt, hqp, hlt, hgt⟩ := step s hs hgs hx'
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [reach, hgs]
      have ht := F.closed s hs hgs pt hpt
      have hrec := ih (rank pt.2) (by omega) pt.2 rfl ht hgt
      have hmono := F.reach_mono_le (show rank pt.2 ≤ r' by omega) pt.2 ht
      have hterm := wsum_ge_term (F.nonneg s hs hgs) (fun p h => F.reach_nonneg r' _ (F.closed s hs hgs p h)) hpt
      have hpow : q ^ (r' + 1) ≤ q * q ^ rank pt.2 := by
        rw [Rat.pow_succ, Rat.mul_comm]
        apply Rat.mul_le_mul_of_nonneg_left _ hq0
        exact pow_anti hq0 hq1 (by omega)
      have h1 : q * q ^ rank pt.2 ≤ pt.1 * reach C goal r' pt.2 := by
        have hp0 : 0 ≤ q ^ rank pt.2 := Rat.pow_nonneg hq0
        have a := Rat.mul_le_mul_of_nonneg_right hqp hp0
        have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hrec hmono) (Rat.le_trans hq0 hqp)
        exact Rat.le_trans a b
      exact Rat.le_trans hpow (Rat.le_trans h1 hterm)

/-- A certificate with progress given by a ranking bounded by `M`: `δ = q ^ M` within `M` steps. -/
def Cert.ofRanks {x : σ → Rat} (inv : σ → Prop) (F : Frame C goal inv)
    (lower : ∀ s, inv s → 0 ≤ x s) (upper : ∀ s, inv s → x s ≤ 1)
    (onGoal : ∀ s, inv s → goal s = true → x s = 1)
    (fixed : ∀ s, inv s → goal s = false → x s = wsum (dist C s) x)
    (rank : σ → Nat) (M : Nat) (hM : ∀ s, inv s → rank s ≤ M) (q : Rat) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → 0 < x s →
      ∃ pt ∈ dist C s, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2)) :
    Cert C goal x where
  inv := inv
  closed := F.closed
  nonneg := F.nonneg
  total := F.total
  lower := lower
  upper := upper
  onGoal := onGoal
  fixed := fixed
  steps := M
  δ := q ^ M
  δpos := Rat.pow_pos hq0
  δle := pow_le_one' (Rat.le_of_lt hq0) hq1 _
  progress := by
    intro s hs hx
    have h := F.reach_rank rank (Rat.le_of_lt hq0) hq1 step (rank s) s rfl hs (Or.inr hx)
    have hmono := F.reach_mono_le (hM s hs) s hs
    have hpow : q ^ M ≤ q ^ rank s := pow_anti (Rat.le_of_lt hq0) hq1 (hM s hs)
    exact Rat.le_trans hpow (Rat.le_trans h hmono)

/-! ### Certificates for an expected reward -/

/-- A certificate that `y s` is the expected reward collected before reaching `goal`, from every state
satisfying `inv`: the goal is reached from each within `steps` steps with probability at least `δ`. -/
structure RewardCert (C : ChainOf Rat σ) (goal : σ → Bool) (rew y : σ → Rat) where
  inv : σ → Prop
  frame : Frame C goal inv
  lower : ∀ s, inv s → 0 ≤ y s
  bound : Rat
  upper : ∀ s, inv s → y s ≤ bound
  onGoal : ∀ s, inv s → goal s = true → y s = 0
  fixed : ∀ s, inv s → goal s = false → y s = rew s + wsum (dist C s) y
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → δ ≤ reach C goal steps s

/-- Reaching the goal has probability 1 under a reward certificate. -/
def RewardCert.certOne {rew y : σ → Rat} (c : RewardCert C goal rew y) : Cert C goal (fun _ => 1) where
  inv := c.inv
  closed := c.frame.closed
  nonneg := c.frame.nonneg
  total := c.frame.total
  lower := fun _ _ => by grind
  upper := fun _ _ => Rat.le_refl
  onGoal := fun _ _ _ => rfl
  fixed := fun s hs hg => (c.frame.total s hs hg).symm
  steps := c.steps
  δ := c.δ
  δpos := c.δpos
  δle := c.δle
  progress := fun s hs _ => c.progress s hs

theorem RewardCert.cumul_le {rew y : σ → Rat} (c : RewardCert C goal rew y) :
    ∀ n s, c.inv s → cumul C goal rew n s ≤ y s := by
  intro n; induction n with
  | zero => intro s hs; exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [cumul]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [c.fixed s hs hg']
      have := wsum_mono (c.frame.nonneg s hs hg') fun pt h => ih _ (c.frame.closed s hs hg' pt h)
      grind

theorem RewardCert.missing {rew y : σ → Rat} (c : RewardCert C goal rew y) (n : Nat) (E : Rat)
    (hE : ∀ t, c.inv t → y t - cumul C goal rew n t ≤ E) :
    ∀ k s, c.inv s → y s - cumul C goal rew (n + k) s ≤ E * avoid C goal k s := by
  intro k; induction k with
  | zero =>
    intro s hs; simp only [avoid, Nat.add_zero]; split
    · rename_i hg
      cases n <;> simp only [cumul, hg, ite_true] <;> rw [c.onGoal s hs hg] <;> grind
    · grind [hE s hs]
  | succ k ih =>
    intro s hs; simp only [avoid, cumul]; split
    · rename_i hg; rw [c.onGoal s hs hg]; grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [c.fixed s hs hg']
      have h : wsum (dist C s) (fun t => y t - cumul C goal rew (n + k) t) ≤
          wsum (dist C s) (fun t => E * avoid C goal k t) :=
        wsum_mono (c.frame.nonneg s hs hg') fun pt h => ih _ (c.frame.closed s hs hg' pt h)
      rw [← wsum_sub, wsum_mul] at h
      grind

theorem RewardCert.decay {rew y : σ → Rat} (c : RewardCert C goal rew y) :
    ∀ j s, c.inv s → y s - cumul C goal rew (j * c.steps) s ≤ c.bound * (1 - c.δ) ^ j := by
  have hB : 0 ≤ c.bound ∨ ∀ s, ¬ c.inv s := by
    rcases Classical.em (∃ s, c.inv s) with ⟨s, hs⟩ | h
    · exact Or.inl (Rat.le_trans (c.lower s hs) (c.upper s hs))
    · exact Or.inr fun s hs => h ⟨s, hs⟩
  intro j; induction j with
  | zero =>
    intro s hs; simp only [Nat.zero_mul, Rat.pow_zero, Rat.mul_one, cumul]
    have := c.upper s hs; grind
  | succ j ih =>
    intro s hs
    have hB0 : 0 ≤ c.bound := hB.elim id fun h => absurd hs (h s)
    have hm := c.missing (j * c.steps) _ ih c.steps s hs
    rw [show (j + 1) * c.steps = j * c.steps + c.steps by rw [Nat.succ_mul]]
    have hE : 0 ≤ c.bound * (1 - c.δ) ^ j := Rat.mul_nonneg hB0 (Rat.pow_nonneg (by have := c.δle; grind))
    have hp := c.progress s hs
    have ha := c.frame.reach_add_avoid c.steps s hs
    have : avoid C goal c.steps s ≤ 1 - c.δ := by grind
    have := Rat.mul_le_mul_of_nonneg_left this hE
    rw [Rat.pow_succ]
    grind

/-- A reward certificate proves `R=? [F goal]` from each state it covers. -/
theorem RewardCert.expReward {rew y : σ → Rat} (c : RewardCert C goal rew y) {s : σ} (hs : c.inv s) :
    ExpReward C goal rew s (y s) := by
  refine ⟨c.certOne.reachProb hs, fun n => c.cumul_le n s hs, fun ε hε => ?_⟩
  have hB0 : 0 ≤ c.bound := Rat.le_trans (c.lower s hs) (c.upper s hs)
  obtain ⟨j, hj⟩ := geom_small c.δpos c.δle hB0 hε
  refine ⟨j * c.steps, ?_⟩
  have := c.decay j s hs
  show y s - ε < cumul C goal rew (j * c.steps) s
  grind

/-! ### Checking a concrete certificate -/

/-- The largest rank over a list of states. -/
def maxRank (rank : σ → Nat) (S : List σ) : Nat := S.foldr (fun s m => max (rank s) m) 0

theorem le_maxRank (rank : σ → Nat) : ∀ {S : List σ} {s}, s ∈ S → rank s ≤ maxRank rank S
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: S, _, .tail _ h => Nat.le_trans (le_maxRank rank (S := S) h) (Nat.le_max_right _ _)

/-- A state's own conditions in a certificate over the list `S`. -/
def checkState [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat)
    (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ x s) && decide (x s ≤ 1) &&
  (if goal s then decide (x s = 1) else
    (dist C s).all (fun pt => S.contains pt.2 && decide (0 ≤ pt.1)) &&
    decide (wsum (dist C s) (fun _ => 1) = 1) && decide (x s = wsum (dist C s) x) &&
    (!decide (0 < x s) || (dist C s).any fun pt =>
      decide (q ≤ pt.1) && decide (rank pt.2 < rank s) && (goal pt.2 || decide (0 < x pt.2))))

/-- A certificate over the finite list `S`, decided: the kernel evaluates it (`decide +kernel`). -/
def check [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat)
    (rank : σ → Nat) (q : Rat) : Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkState C goal S x rank q)

/-- A certificate that `check` accepted. -/
def Cert.ofCheck [DecidableEq σ] {C : ChainOf Rat σ} {goal : σ → Bool} {S : List σ} {x : σ → Rat}
    {rank : σ → Nat} {q : Rat} (h : check C goal S x rank q = true) : Cert C goal x :=
  have hq : 0 < q ∧ q ≤ 1 ∧ ∀ s ∈ S, checkState C goal S x rank q s = true := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hs : ∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1 ∧ (goal s = true → x s = 1) ∧ (goal s = false →
      (∀ pt ∈ dist C s, pt.2 ∈ S ∧ 0 ≤ pt.1) ∧ wsum (dist C s) (fun _ => 1) = 1 ∧
      x s = wsum (dist C s) x ∧ (0 < x s → ∃ pt ∈ dist C s,
        q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2))) := by
    intro s hS
    have h := hq.2.2 s hS
    simp only [checkState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.any_eq_true] at h2
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
      refine ⟨fun pt hpt => h3 pt hpt, h4, h5, fun hx => ?_⟩
      rcases h6 with h6 | ⟨pt, hpt, ⟨hqp, hr⟩, hgt⟩
      · exact absurd hx h6
      · exact ⟨pt, hpt, hqp, hr, hgt⟩
  Cert.ofRanks (· ∈ S)
    ⟨fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.1,
     fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.2,
     fun s hS hg => ((hs s hS).2.2.2 hg).2.1⟩
    (fun s hS => (hs s hS).1) (fun s hS => (hs s hS).2.1) (fun s hS hg => (hs s hS).2.2.1 hg)
    (fun s hS hg => ((hs s hS).2.2.2 hg).2.2.1) rank (maxRank rank S) (fun _ hS => le_maxRank rank hS)
    q hq.1 hq.2.1 (fun s hS hg hx => ((hs s hS).2.2.2 hg).2.2.2 hx)

/-! ### Checking a concrete reward certificate -/

/-- A state's own conditions in a reward certificate over the list `S`, bounded by `B`. -/
def checkRewardState [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (S : List σ)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ y s) && decide (y s ≤ B) &&
  (if goal s then decide (y s = 0) else
    (dist C s).all (fun pt => S.contains pt.2 && decide (0 ≤ pt.1)) &&
    decide (wsum (dist C s) (fun _ => 1) = 1) && decide (y s = rew s + wsum (dist C s) y) &&
    (dist C s).any fun pt => decide (q ≤ pt.1) && decide (rank pt.2 < rank s))

/-- A reward certificate over the finite list `S`, decided. -/
def checkReward [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (S : List σ)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) : Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkRewardState C goal rew S y B rank q)

/-- A reward certificate that `checkReward` accepted. -/
def RewardCert.ofCheck [DecidableEq σ] {C : ChainOf Rat σ} {goal : σ → Bool} {rew : σ → Rat} {S : List σ}
    {y : σ → Rat} {B : Rat} {rank : σ → Nat} {q : Rat} (h : checkReward C goal rew S y B rank q = true) :
    RewardCert C goal rew y :=
  have hq : 0 < q ∧ q ≤ 1 ∧ ∀ s ∈ S, checkRewardState C goal rew S y B rank q s = true := by
    simp only [checkReward, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hs : ∀ s ∈ S, 0 ≤ y s ∧ y s ≤ B ∧ (goal s = true → y s = 0) ∧ (goal s = false →
      (∀ pt ∈ dist C s, pt.2 ∈ S ∧ 0 ≤ pt.1) ∧ wsum (dist C s) (fun _ => 1) = 1 ∧
      y s = rew s + wsum (dist C s) y ∧ ∃ pt ∈ dist C s, q ≤ pt.1 ∧ rank pt.2 < rank s) := by
    intro s hS
    have h := hq.2.2 s hS
    simp only [checkRewardState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem, decide_eq_true_eq, List.any_eq_true] at h2
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, pt, hpt, hqp, hr⟩ := h2
      exact ⟨fun pt hpt => h3 pt hpt, h4, h5, pt, hpt, hqp, hr⟩
  have F : Frame C goal (· ∈ S) :=
    ⟨fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.1,
     fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.2,
     fun s hS hg => ((hs s hS).2.2.2 hg).2.1⟩
  { inv := (· ∈ S), frame := F, lower := fun s hS => (hs s hS).1, bound := B,
    upper := fun s hS => (hs s hS).2.1, onGoal := fun s hS hg => (hs s hS).2.2.1 hg,
    fixed := fun s hS hg => ((hs s hS).2.2.2 hg).2.2.1,
    steps := maxRank rank S, δ := q ^ maxRank rank S, δpos := Rat.pow_pos hq.1,
    δle := pow_le_one' (Rat.le_of_lt hq.1) hq.2.1 _,
    progress := by
      intro s hS
      have hq0 := Rat.le_of_lt hq.1
      have h := F.reach_rank (x := fun _ => 1) rank hq0 hq.2.1
        (fun s hS hg _ => by
          obtain ⟨pt, hpt, hqp, hr⟩ := ((hs s hS).2.2.2 hg).2.2.2
          exact ⟨pt, hpt, hqp, hr, Or.inr (by grind)⟩)
        (rank s) s rfl hS (Or.inr (by grind))
      have hmono := F.reach_mono_le (le_maxRank rank hS) s hS
      exact Rat.le_trans (pow_anti hq0 hq.2.1 (le_maxRank rank hS)) (Rat.le_trans h hmono) }

/-! ### PRISM's properties from a checked certificate -/

/-- PRISM's `filter(max, prop, "init")` is `v`: no initial state's value exceeds `v`, and one's is `v`. -/
def FilterMax (value : σ → Rat → Prop) (init : List σ) (v : Rat) : Prop :=
  (∀ s ∈ init, ∃ w, w ≤ v ∧ value s w) ∧ ∃ s ∈ init, value s v

/-- `check` and the value `v` at the state `s0`, decided together. -/
def checkReachAt [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat)
    (rank : σ → Nat) (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  check C goal S x rank q && S.contains s0 && decide (x s0 = v)

theorem reachProb_of_check [DecidableEq σ] {C : ChainOf Rat σ} {goal : σ → Bool} {S : List σ}
    {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkReachAt C goal S x rank q s0 v = true) : ReachProb C goal s0 v := by
  simp only [checkReachAt, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hm⟩, hv⟩ := h
  have := (Cert.ofCheck hc).reachProb (s := s0) hm
  rwa [hv] at this

/-- `checkReward` with every initial state covered and one of value `B`, decided together. -/
def checkRewardMax [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (S : List σ)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) : Bool :=
  checkReward C goal rew S y B rank q && C.init.all (S.contains ·) && C.init.any (fun s => decide (y s = B))

theorem rewardMax_of_check [DecidableEq σ] {C : ChainOf Rat σ} {goal : σ → Bool} {rew : σ → Rat}
    {S : List σ} {y : σ → Rat} {B : Rat} {rank : σ → Nat} {q : Rat}
    (h : checkRewardMax C goal rew S y B rank q = true) : FilterMax (ExpReward C goal rew) C.init B := by
  simp only [checkRewardMax, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hi⟩, s1, hs1, hv⟩ := h
  let c := RewardCert.ofCheck hc
  refine ⟨fun s hs => ⟨y s, c.upper s (hi s hs), c.expReward (hi s hs)⟩, s1, hs1, ?_⟩
  have := c.expReward (s := s1) (hi s1 hs1)
  rwa [hv] at this

/-! ### Finding a certificate

These only propose: what they find is accepted only if `check` or `checkReward` accepts it. -/

/-- Breadth-first exploration: `seen` so far, `queue` still to expand, at most `fuel` expansions. -/
def explore [DecidableEq σ] (C : ChainOf Rat σ) : Nat → List σ → List σ → List σ
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, s :: queue, seen =>
    let new := (dist C s).foldl (fun (acc : List σ) pt =>
      if seen.contains pt.2 || acc.contains pt.2 then acc else acc ++ [pt.2]) []
    explore C fuel (queue ++ new) (seen ++ new)

/-- The states reachable from `init`, at most `fuel` of them expanded. Written by structural recursion, as
all the finders are, so the kernel can run them inside `decide +kernel`. -/
def reachable [DecidableEq σ] (C : ChainOf Rat σ) (fuel : Nat := 1000000) : List σ :=
  let init := C.init.foldl (fun (acc : List σ) s => if acc.contains s then acc else acc ++ [s]) []
  explore C fuel init init

/-- One round of rank propagation: a state with no rank yet takes one more than its best ranked successor
through a step of weight above 0. -/
def rankRound [DecidableEq σ] (C : ChainOf Rat σ) (r : List (σ × Option Nat)) : List (σ × Option Nat) :=
  r.map fun (s, k) =>
    if k.isSome then (s, k) else
      (s, (dist C s).foldl (fun (b : Option Nat) (pt : Rat × σ) => if pt.1 > 0 then
        match (r.lookup pt.2).join, b with
        | some m, none => some (m + 1)
        | some m, some b => some (min b (m + 1))
        | none, b => b else b) none)

/-- Each state's distance to `goal` through steps of weight above 0 (`none`: never reaches it). -/
def ranks [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) : List (σ × Option Nat) :=
  (List.range S.length).foldl (fun r _ => rankRound C r) (S.map fun s => (s, if goal s then some 0 else none))

/-- Solves `A z = b` exactly by Gauss-Jordan elimination (rows of `A` each followed by `b`'s entry);
`none` if singular. -/
def gauss (rows : List (List Rat)) : Option (List Rat) :=
  let n := rows.length
  let step := fun (a : Option (List (List Rat))) (col : Nat) => a.bind fun a =>
    match ((List.range n).filter (· ≥ col)).find? (fun r => (a.getD r []).getD col 0 != 0) with
    | none => none
    | some piv =>
      let prow := a.getD piv []
      let a := (a.set piv (a.getD col [])).set col prow
      let p := prow.getD col 0
      let prow := prow.map (· / p)
      some ((List.range n).map fun r =>
        if r == col then prow else
          let row := a.getD r []
          let f := row.getD col 0
          if f == 0 then row else (row.zip prow).map fun (u, v) => u - f * v)
  ((List.range n).foldl step (some rows)).map fun a => a.map fun row => row.getD n 0

/-- Exact probabilities of reaching `goal` over `S`: 0 where no step path reaches it. -/
def solveReach [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) : Option (List (σ × Rat)) :=
  let rk := ranks C goal S
  let free := (rk.filter fun (s, k) => k.isSome && !goal s).map (·.1)
  let idx := fun (t : σ) => free.idxOf? t
  let rows := free.map fun s =>
    let base := (List.range free.length).map fun _ => (0 : Rat)
    let (coef, rhs) := (dist C s).foldl (fun (acc : List Rat × Rat) pt =>
      if goal pt.2 then (acc.1, acc.2 + pt.1) else match idx pt.2 with
        | some j => (acc.1.modify j (· - pt.1), acc.2)
        | none => acc) (base, 0)
    let coef := coef.modify (free.idxOf s) (· + 1)
    coef ++ [rhs]
  (gauss rows).map fun z => S.map fun s =>
    (s, if goal s then 1 else match idx s with | some j => z.getD j 0 | none => 0)

/-- Exact expected rewards until `goal` over `S` (every state must reach it). -/
def solveReward [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (S : List σ) :
    Option (List (σ × Rat)) :=
  let free := S.filter fun s => !goal s
  let idx := fun (t : σ) => free.idxOf? t
  let rows := free.map fun s =>
    let base := (List.range free.length).map fun _ => (0 : Rat)
    let coef := (dist C s).foldl (fun (acc : List Rat) pt => match idx pt.2 with
        | some j => acc.modify j (· - pt.1)
        | none => acc) base
    let coef := coef.modify (free.idxOf s) (· + 1)
    coef ++ [rew s]
  (gauss rows).map fun z => S.map fun s => (s, match idx s with | some j => z.getD j 0 | none => 0)

end LeanFM.Probabilistic.Exact
