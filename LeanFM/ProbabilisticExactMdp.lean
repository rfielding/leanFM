import LeanFM.ProbabilisticExact

/-! Exact answers to an MDP's questions, and certificates that prove them
(clause selfhost.logic.probabilistic-proofs).

An MDP is a `ChainOf Rat σ` whose choices in a state are separate distributions, one picked by a scheduler
(`choices`; a state with none has PRISM's self-loop). Its meaning needs no measure theory and no schedulers
written out: `reachMax C goal n s` is the most probability, over every scheduler, of reaching `goal` from
`s` within `n` steps, and `reachMin` the least, both defined by recursion over `n`, the best choice taken at
each step (`optMax`, `optMin`); `cumulMax` and `cumulMin` do the same for the reward collected before reaching
`goal`, a reward `rew s a` earned on leaving `s` by the choice named `a` (a state reward ignores `a`). PRISM's
`Pmax=? [F goal]` is `v` when every bounded maximum is at most `v` and some comes within any `ε > 0` of it
(`PmaxProb`), and `Pmin` likewise (`PminProb`): for a finite MDP these limits are the optimum over all
schedulers. `Rmax=? [F goal]` is `v` when every scheduler reaches the goal with probability 1 (else PRISM
answers infinity) and the bounded maxima approach `v` (`RmaxReward`); `Rmin` asks the goal reached with
probability 1 by some scheduler and the bounded minima approach `v` (`RminReward`), which is PRISM's value
whenever the goal is reached with probability 1 under every scheduler, the case the certificates prove.

A certificate proves a value per state, sound once for every MDP:
* `MaxCert` (Pmax): `x` is a super-solution of every choice (no bounded maximum exceeds it), and a policy,
  one choice per state, attains it with progress, so the DTMC it leaves (`follow`) has `x` as its
  probability by `Cert`, and that DTMC's bounded probabilities are below the bounded maxima.
* `MinCert` (Pmin): `x` is a sub-solution of every choice and some choice attains it (no bounded minimum
  exceeds it), and from each state of value above 0 every scheduler reaches the goal within `steps` steps
  with probability at least `δ`, so what is missing shrinks geometrically. `MinCert.ofRanks` gives that from a
  ranking: every choice has a step of weight at least `q` to a lower rank.
* `RmaxCert` and `RminCert` do the same for an expected reward, the goal reached with probability 1 under
  every scheduler.
`checkMin`, `checkMax`, `checkRmax` and `checkRmin` decide a concrete certificate over a finite list of
states for the kernel (`decide +kernel`); the policy is not written: some attaining choice with progress
must exist in each state. `pminProb_of_check` and the others turn an accepted check into PRISM's property. -/

namespace LeanFM.Probabilistic.Exact.Mdp

variable {σ : Type}

/-- An MDP state's choices, each a name and a distribution; a state with none has a self-loop. -/
def choices (C : ChainOf Rat σ) (s : σ) : List (String × List (Rat × σ)) :=
  match C.choices s with
  | [] => [("(deadlock)", [(1, s)])]
  | cs => cs

theorem choices_ne_nil (C : ChainOf Rat σ) (s : σ) : choices C s ≠ [] := by
  unfold choices; split <;> simp_all

theorem exists_mem_choices (C : ChainOf Rat σ) (s : σ) : ∃ c, c ∈ choices C s := by
  cases h : choices C s with
  | nil => exact absurd h (choices_ne_nil C s)
  | cons c _ => exact ⟨c, by simp⟩

theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem lt_of_lt_of_le' {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem wsum_congr {d : List (Rat × σ)} {f g : σ → Rat} (h : ∀ pt ∈ d, f pt.2 = g pt.2) :
    wsum d f = wsum d g := by
  induction d with
  | nil => rfl
  | cons pt d ih => simp only [wsum_cons]; rw [h pt (by simp), ih fun q hq => h q (by simp [hq])]

/-! ### The best of a nonempty list -/

section Opt
variable {α : Type}

/-- The most of `f` over a list (0 for none). -/
def optMax (f : α → Rat) : List α → Rat
  | [] => 0
  | [a] => f a
  | a :: b :: l => if f a ≤ optMax f (b :: l) then optMax f (b :: l) else f a

/-- The least of `f` over a list (0 for none). -/
def optMin (f : α → Rat) : List α → Rat
  | [] => 0
  | [a] => f a
  | a :: b :: l => if optMax (fun x => - f x) (b :: l) ≤ - f a then f a else optMin f (b :: l)

theorem le_optMax (f : α → Rat) {a : α} : ∀ {l : List α}, a ∈ l → f a ≤ optMax f l
  | [], h => by simp at h
  | [b], h => by simp at h; subst h; simp only [optMax]; exact Rat.le_refl
  | b :: c :: l, h => by
    have ih : a ∈ c :: l → f a ≤ optMax f (c :: l) := le_optMax f
    simp only [optMax]
    rcases List.mem_cons.mp h with rfl | h
    · split <;> grind
    · have := ih h; split <;> grind

theorem optMax_mem (f : α → Rat) : ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, optMax f l = f a
  | [], h => absurd rfl h
  | [b], _ => ⟨b, by simp, rfl⟩
  | b :: c :: l, _ => by
    obtain ⟨a, ha, he⟩ := optMax_mem f (l := c :: l) (by simp)
    simp only [optMax]
    split
    · exact ⟨a, List.mem_cons_of_mem _ ha, he⟩
    · exact ⟨b, by simp, rfl⟩

theorem optMin_eq_neg (f : α → Rat) : ∀ l : List α, optMin f l = - optMax (fun x => - f x) l
  | [] => by simp [optMin, optMax]
  | [b] => by simp [optMin, optMax]
  | b :: c :: l => by
    have ih := optMin_eq_neg f (c :: l)
    simp only [optMin, optMax]
    split <;> split <;> grind

theorem optMin_le (f : α → Rat) {a : α} {l : List α} (h : a ∈ l) : optMin f l ≤ f a := by
  rw [optMin_eq_neg]; have := le_optMax (fun x => - f x) h; grind

theorem optMin_mem (f : α → Rat) {l : List α} (h : l ≠ []) : ∃ a ∈ l, optMin f l = f a := by
  obtain ⟨a, ha, he⟩ := optMax_mem (fun x => - f x) h
  exact ⟨a, ha, by rw [optMin_eq_neg, he]; grind⟩

theorem optMax_le (f : α → Rat) {l : List α} (hl : l ≠ []) {b : Rat} (h : ∀ a ∈ l, f a ≤ b) :
    optMax f l ≤ b := by
  obtain ⟨a, ha, he⟩ := optMax_mem f hl; rw [he]; exact h a ha

theorem le_optMin (f : α → Rat) {l : List α} (hl : l ≠ []) {b : Rat} (h : ∀ a ∈ l, b ≤ f a) :
    b ≤ optMin f l := by
  obtain ⟨a, ha, he⟩ := optMin_mem f hl; rw [he]; exact h a ha

theorem optMax_mono {f g : α → Rat} {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ g a) :
    optMax f l ≤ optMax g l :=
  optMax_le f hl fun a ha => Rat.le_trans (h a ha) (le_optMax g ha)

theorem optMin_mono {f g : α → Rat} {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ g a) :
    optMin f l ≤ optMin g l :=
  le_optMin g hl fun a ha => Rat.le_trans (optMin_le f ha) (h a ha)

theorem optMin_le_optMax (f : α → Rat) {l : List α} (hl : l ≠ []) : optMin f l ≤ optMax f l := by
  obtain ⟨a, ha, he⟩ := optMin_mem f hl; rw [he]; exact le_optMax f ha

/-- `1 - min = max (1 - ·)`. -/
theorem one_sub_optMin (f : α → Rat) {l : List α} (hl : l ≠ []) :
    1 - optMin f l = optMax (fun a => 1 - f a) l := by
  apply Rat.le_antisymm
  · obtain ⟨a, ha, he⟩ := optMin_mem f hl; rw [he]; exact le_optMax (fun a => 1 - f a) ha
  · exact optMax_le _ hl fun a ha => by have := optMin_le f ha; grind

end Opt

/-! ### Bounded optima and PRISM's properties -/

/-- The most probability, over every scheduler, of reaching `goal` from `s` within `n` steps. -/
def reachMax (C : ChainOf Rat σ) (goal : σ → Bool) : Nat → σ → Rat
  | 0, s => if goal s then 1 else 0
  | n + 1, s => if goal s then 1 else optMax (fun c => wsum c.2 (reachMax C goal n)) (choices C s)

/-- The least probability, over every scheduler, of reaching `goal` from `s` within `n` steps. -/
def reachMin (C : ChainOf Rat σ) (goal : σ → Bool) : Nat → σ → Rat
  | 0, s => if goal s then 1 else 0
  | n + 1, s => if goal s then 1 else optMin (fun c => wsum c.2 (reachMin C goal n)) (choices C s)

/-- The most probability, over every scheduler, of not having reached `goal` within `n` steps. -/
def avoidMax (C : ChainOf Rat σ) (goal : σ → Bool) : Nat → σ → Rat
  | 0, s => if goal s then 0 else 1
  | n + 1, s => if goal s then 0 else optMax (fun c => wsum c.2 (avoidMax C goal n)) (choices C s)

/-- The most expected reward collected before reaching `goal`, within `n` steps; `rew s a` is earned on
leaving `s` by the choice named `a`. -/
def cumulMax (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) : Nat → σ → Rat
  | 0, _ => 0
  | n + 1, s => if goal s then 0 else
      optMax (fun c => rew s c.1 + wsum c.2 (cumulMax C goal rew n)) (choices C s)

/-- The least expected reward collected before reaching `goal`, within `n` steps. -/
def cumulMin (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) : Nat → σ → Rat
  | 0, _ => 0
  | n + 1, s => if goal s then 0 else
      optMin (fun c => rew s c.1 + wsum c.2 (cumulMin C goal rew n)) (choices C s)

/-- PRISM's `Pmax=? [F goal]` from `s` is `v`. -/
def PmaxProb (C : ChainOf Rat σ) (goal : σ → Bool) (s : σ) (v : Rat) : Prop :=
  IsLimit (fun n => reachMax C goal n s) v

/-- PRISM's `Pmin=? [F goal]` from `s` is `v`. -/
def PminProb (C : ChainOf Rat σ) (goal : σ → Bool) (s : σ) (v : Rat) : Prop :=
  IsLimit (fun n => reachMin C goal n s) v

/-- PRISM's `Rmax=? [F goal]` from `s` is `v`: every scheduler reaches `goal` with probability 1, and the
most expected reward collected before it is `v`. -/
def RmaxReward (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (s : σ) (v : Rat) : Prop :=
  PminProb C goal s 1 ∧ IsLimit (fun n => cumulMax C goal rew n s) v

/-- PRISM's `Rmin=? [F goal]` from `s` is `v`: some scheduler reaches `goal` with probability 1, and the
bounded least expected rewards approach `v`. -/
def RminReward (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (s : σ) (v : Rat) : Prop :=
  PmaxProb C goal s 1 ∧ IsLimit (fun n => cumulMin C goal rew n s) v

/-- The DTMC a policy leaves: in each state the one choice `pol s`. -/
def follow (C : ChainOf Rat σ) (pol : σ → String × List (Rat × σ)) : ChainOf Rat σ :=
  { C with choices := fun s => [pol s] }

theorem dist_follow (C : ChainOf Rat σ) (pol : σ → String × List (Rat × σ)) (s : σ) :
    dist (follow C pol) s = (pol s).2 := rfl

/-! ### The MDP's own facts -/

/-- Every choice of every state of `inv` outside the goal stays in `inv`, has weights at least 0 summing
to 1. -/
structure MFrame (C : ChainOf Rat σ) (goal : σ → Bool) (inv : σ → Prop) : Prop where
  closed : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, ∀ pt ∈ c.2, inv pt.2
  nonneg : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, ∀ pt ∈ c.2, 0 ≤ pt.1
  total : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, wsum c.2 (fun _ => 1) = 1

variable {C : ChainOf Rat σ} {goal : σ → Bool} {inv : σ → Prop}

theorem MFrame.toFollow (F : MFrame C goal inv) {pol : σ → String × List (Rat × σ)}
    (hpol : ∀ s, inv s → goal s = false → pol s ∈ choices C s) : Frame (follow C pol) goal inv :=
  ⟨fun s hs hg pt h => F.closed s hs hg _ (hpol s hs hg) pt h,
   fun s hs hg pt h => F.nonneg s hs hg _ (hpol s hs hg) pt h,
   fun s hs hg => F.total s hs hg _ (hpol s hs hg)⟩

theorem MFrame.reachMin_nonneg (F : MFrame C goal inv) : ∀ n s, inv s → 0 ≤ reachMin C goal n s := by
  intro n; induction n with
  | zero => intro s _; simp only [reachMin]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reachMin]; split
    · grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact le_optMin _ (choices_ne_nil C s) fun c hc =>
        wsum_nonneg (F.nonneg s hs hg' c hc) fun pt h => ih _ (F.closed s hs hg' c hc pt h)

theorem MFrame.reachMax_le_one (F : MFrame C goal inv) : ∀ n s, inv s → reachMax C goal n s ≤ 1 := by
  intro n; induction n with
  | zero => intro s _; simp only [reachMax]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reachMax]; split
    · grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact optMax_le _ (choices_ne_nil C s) fun c hc => by
        have := wsum_mono (f := reachMax C goal n) (g := fun _ => 1) (F.nonneg s hs hg' c hc)
          fun pt h => ih _ (F.closed s hs hg' c hc pt h)
        rwa [F.total s hs hg' c hc] at this

theorem MFrame.reachMin_le_reachMax (F : MFrame C goal inv) :
    ∀ n s, inv s → reachMin C goal n s ≤ reachMax C goal n s := by
  intro n; induction n with
  | zero => intro s _; simp only [reachMin, reachMax]; exact Rat.le_refl
  | succ n ih =>
    intro s hs; simp only [reachMin, reachMax]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact Rat.le_trans (optMin_le_optMax _ (choices_ne_nil C s)) (optMax_mono (choices_ne_nil C s)
        fun c hc => wsum_mono (F.nonneg s hs hg' c hc) fun pt h => ih _ (F.closed s hs hg' c hc pt h))

/-- More steps never lower the least probability. -/
theorem MFrame.reachMin_mono (F : MFrame C goal inv) :
    ∀ n s, inv s → reachMin C goal n s ≤ reachMin C goal (n + 1) s := by
  intro n; induction n with
  | zero =>
    intro s hs; simp only [reachMin]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact le_optMin _ (choices_ne_nil C s) fun c hc =>
        wsum_nonneg (F.nonneg s hs hg' c hc) fun pt h => F.reachMin_nonneg 0 _ (F.closed s hs hg' c hc pt h)
  | succ n ih =>
    intro s hs; simp only [reachMin]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact optMin_mono (choices_ne_nil C s) fun c hc =>
        wsum_mono (F.nonneg s hs hg' c hc) fun pt h => ih _ (F.closed s hs hg' c hc pt h)

theorem MFrame.reachMin_mono_le (F : MFrame C goal inv) {m n : Nat} (h : m ≤ n) :
    ∀ s, inv s → reachMin C goal m s ≤ reachMin C goal n s := by
  intro s hs
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Rat.le_refl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hl | hl
    · exact Rat.le_trans (ih (by omega)) (F.reachMin_mono n s hs)
    · have : m = n + 1 := by omega
      subst this; exact Rat.le_refl

theorem MFrame.reachMin_add_avoidMax (F : MFrame C goal inv) :
    ∀ n s, inv s → reachMin C goal n s + avoidMax C goal n s = 1 := by
  intro n; induction n with
  | zero => intro s _; simp only [reachMin, avoidMax]; split <;> grind
  | succ n ih =>
    intro s hs; simp only [reachMin, avoidMax]; split
    · grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      have : optMax (fun c => wsum c.2 (avoidMax C goal n)) (choices C s) =
          optMax (fun c => 1 - wsum c.2 (reachMin C goal n)) (choices C s) := by
        apply Rat.le_antisymm <;> apply optMax_mono (choices_ne_nil C s) <;> intro c hc <;>
        · have ht := F.total s hs hg' c hc
          have : wsum c.2 (fun t => reachMin C goal n t + avoidMax C goal n t) = wsum c.2 (fun _ => 1) :=
            wsum_congr fun pt h => ih _ (F.closed s hs hg' c hc pt h)
          rw [← wsum_add, ht] at this
          grind
      rw [this, ← one_sub_optMin _ (choices_ne_nil C s)]; grind

/-- From each state of value above 0 outside the goal, every choice has a step of weight at least `q` to a
state of lower rank that is the goal or of value above 0: every scheduler reaches the goal within `rank`
steps with probability at least `q ^ rank`. -/
theorem MFrame.reachMin_rank (F : MFrame C goal inv) {x : σ → Rat} (rank : σ → Nat) {q : Rat}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → 0 < x s → ∀ c ∈ choices C s,
      ∃ pt ∈ c.2, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2)) :
    ∀ r s, rank s = r → inv s → (goal s = true ∨ 0 < x s) → q ^ r ≤ reachMin C goal r s := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro s hr hs hx
    cases hgs : goal s with
    | true =>
      have : reachMin C goal r s = 1 := by cases r <;> simp [reachMin, hgs]
      rw [this]; exact pow_le_one' hq0 hq1 _
    | false =>
      have hx' : 0 < x s := by simpa [hgs] using hx
      have hc0 := step s hs hgs hx'
      -- at least one choice, so rank s > 0
      obtain ⟨c0, hc0m⟩ : ∃ c, c ∈ choices C s := by
        cases h : choices C s with
        | nil => exact absurd h (choices_ne_nil C s)
        | cons c _ => exact ⟨c, by simp⟩
      obtain ⟨pt0, _, _, hlt0, _⟩ := hc0 c0 hc0m
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [reachMin, hgs]
      apply le_optMin _ (choices_ne_nil C s)
      intro c hc
      obtain ⟨pt, hpt, hqp, hlt, hgt⟩ := hc0 c hc
      have ht := F.closed s hs hgs c hc pt hpt
      have hrec := ih (rank pt.2) (by omega) pt.2 rfl ht hgt
      have hmono := F.reachMin_mono_le (show rank pt.2 ≤ r' by omega) pt.2 ht
      have hterm := wsum_ge_term (F.nonneg s hs hgs c hc)
        (fun p h => F.reachMin_nonneg r' _ (F.closed s hs hgs c hc p h)) hpt
      have hpow : q ^ (r' + 1) ≤ q * q ^ rank pt.2 := by
        rw [Rat.pow_succ, Rat.mul_comm]
        apply Rat.mul_le_mul_of_nonneg_left _ hq0
        exact pow_anti hq0 hq1 (by omega)
      have h1 : q * q ^ rank pt.2 ≤ pt.1 * reachMin C goal r' pt.2 := by
        have hp0 : 0 ≤ q ^ rank pt.2 := Rat.pow_nonneg hq0
        have a := Rat.mul_le_mul_of_nonneg_right hqp hp0
        have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hrec hmono) (Rat.le_trans hq0 hqp)
        exact Rat.le_trans a b
      exact Rat.le_trans hpow (Rat.le_trans h1 hterm)

/-- Progress under every scheduler from a ranking bounded by `M`: when every choice of every state outside
the goal has a step of weight at least `q` to a lower rank, every scheduler reaches the goal within `M`
steps with probability at least `q ^ M`. -/
theorem MFrame.progressAll (F : MFrame C goal inv) (rank : σ → Nat) (M : Nat) (hM : ∀ s, inv s → rank s ≤ M)
    {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, ∃ pt ∈ c.2, q ≤ pt.1 ∧ rank pt.2 < rank s) :
    ∀ s, inv s → q ^ M ≤ reachMin C goal M s := by
  intro s hs
  have hr := F.reachMin_rank (x := fun _ => 1) rank hq0 hq1
    (fun s hs hg _ c hc => by
      obtain ⟨pt, hpt, h1, h2⟩ := step s hs hg c hc
      exact ⟨pt, hpt, h1, h2, Or.inr (by grind)⟩) (rank s) s rfl hs (Or.inr (by grind))
  exact Rat.le_trans (pow_anti hq0 hq1 (hM s hs)) (Rat.le_trans hr (F.reachMin_mono_le (hM s hs) s hs))

/-- A policy's bounded probabilities are below the bounded maxima. -/
theorem MFrame.reach_follow_le (F : MFrame C goal inv) {pol : σ → String × List (Rat × σ)}
    (hpol : ∀ s, inv s → goal s = false → pol s ∈ choices C s) :
    ∀ n s, inv s → reach (follow C pol) goal n s ≤ reachMax C goal n s := by
  intro n; induction n with
  | zero => intro s _; simp only [reach, reachMax]; exact Rat.le_refl
  | succ n ih =>
    intro s hs; simp only [reach, reachMax]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [dist_follow]
      have hc := hpol s hs hg'
      exact Rat.le_trans (wsum_mono (F.nonneg s hs hg' _ hc) fun pt h => ih _ (F.closed s hs hg' _ hc pt h))
        (le_optMax (fun c => wsum c.2 (reachMax C goal n)) hc)

/-- The bounded minima are below a policy's bounded probabilities. -/
theorem MFrame.reachMin_le_follow (F : MFrame C goal inv) {pol : σ → String × List (Rat × σ)}
    (hpol : ∀ s, inv s → goal s = false → pol s ∈ choices C s) :
    ∀ n s, inv s → reachMin C goal n s ≤ reach (follow C pol) goal n s := by
  intro n; induction n with
  | zero => intro s _; simp only [reach, reachMin]; exact Rat.le_refl
  | succ n ih =>
    intro s hs; simp only [reach, reachMin]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [dist_follow]
      have hc := hpol s hs hg'
      exact Rat.le_trans (optMin_le (fun c => wsum c.2 (reachMin C goal n)) hc)
        (wsum_mono (F.nonneg s hs hg' _ hc) fun pt h => ih _ (F.closed s hs hg' _ hc pt h))

/-- A policy's bounded rewards are below the bounded maxima. -/
theorem MFrame.cumul_follow_le (F : MFrame C goal inv) {rew : σ → String → Rat}
    {pol : σ → String × List (Rat × σ)} (hpol : ∀ s, inv s → goal s = false → pol s ∈ choices C s) :
    ∀ n s, inv s → cumul (follow C pol) goal (fun s => rew s (pol s).1) n s ≤ cumulMax C goal rew n s := by
  intro n; induction n with
  | zero => intro s _; simp only [cumul, cumulMax]; exact Rat.le_refl
  | succ n ih =>
    intro s hs; simp only [cumul, cumulMax]; split
    · exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      rw [dist_follow]
      have hc := hpol s hs hg'
      have := wsum_mono (F.nonneg s hs hg' _ hc) fun pt h => ih _ (F.closed s hs hg' _ hc pt h)
      have := le_optMax (fun c => rew s c.1 + wsum c.2 (cumulMax C goal rew n)) hc
      grind

/-- A minimum of 1 is also a maximum of 1. -/
theorem MFrame.pmax_of_pmin_one (F : MFrame C goal inv) {s : σ} (hs : inv s)
    (h : PminProb C goal s 1) : PmaxProb C goal s 1 :=
  ⟨fun n => F.reachMax_le_one n s hs, fun ε hε => by
    obtain ⟨n, hn⟩ := h.2 ε hε
    exact ⟨n, lt_of_lt_of_le' hn (F.reachMin_le_reachMax n s hs)⟩⟩

/-! ### Certificates for Pmin -/

/-- A certificate that `x s` is the least probability, over every scheduler, of reaching `goal` from every
state of `inv`. -/
structure MinCert (C : ChainOf Rat σ) (goal : σ → Bool) (x : σ → Rat) where
  inv : σ → Prop
  frame : MFrame C goal inv
  lower : ∀ s, inv s → 0 ≤ x s
  upper : ∀ s, inv s → x s ≤ 1
  onGoal : ∀ s, inv s → goal s = true → x s = 1
  /-- no choice does worse than `x` -/
  sub : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, x s ≤ wsum c.2 x
  /-- some choice attains it -/
  attain : ∀ s, inv s → goal s = false → ∃ c ∈ choices C s, wsum c.2 x ≤ x s
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → 0 < x s → δ ≤ reachMin C goal steps s

theorem MinCert.reach_le {x : σ → Rat} (c : MinCert C goal x) :
    ∀ n s, c.inv s → reachMin C goal n s ≤ x s := by
  intro n; induction n with
  | zero =>
    intro s hs; simp only [reachMin]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [reachMin]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      obtain ⟨d, hd, hle⟩ := c.attain s hs hg'
      exact Rat.le_trans (optMin_le _ hd) (Rat.le_trans
        (wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h)) hle)

theorem MinCert.missing {x : σ → Rat} (c : MinCert C goal x) (n : Nat) (E : Rat) (hE0 : 0 ≤ E)
    (hE : ∀ t, c.inv t → x t - reachMin C goal n t ≤ E) :
    ∀ k s, c.inv s → x s - reachMin C goal (n + k) s ≤ E * avoidMax C goal k s := by
  intro k; induction k with
  | zero =>
    intro s hs; simp only [avoidMax, Nat.add_zero]; split
    · rename_i hg
      cases n <;> simp only [reachMin, hg, ite_true] <;> rw [c.onGoal s hs hg] <;> grind
    · grind [hE s hs]
  | succ k ih =>
    intro s hs; rw [show n + (k + 1) = (n + k) + 1 from rfl]; simp only [avoidMax, reachMin]; split
    · rename_i hg; rw [c.onGoal s hs hg]; grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      obtain ⟨d, hd, he⟩ := optMin_mem (fun c => wsum c.2 (reachMin C goal (n + k))) (choices_ne_nil C s)
      rw [he]
      have h1 := c.sub s hs hg' d hd
      have h2 : wsum d.2 (fun t => x t - reachMin C goal (n + k) t) ≤
          wsum d.2 (fun t => E * avoidMax C goal k t) :=
        wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h)
      rw [← wsum_sub, wsum_mul] at h2
      have h3 := Rat.mul_le_mul_of_nonneg_left
        (le_optMax (fun c => wsum c.2 (avoidMax C goal k)) hd) hE0
      grind

theorem MinCert.decay {x : σ → Rat} (c : MinCert C goal x) :
    ∀ j s, c.inv s → x s - reachMin C goal (j * c.steps) s ≤ (1 - c.δ) ^ j := by
  intro j; induction j with
  | zero =>
    intro s hs; simp only [Nat.zero_mul, Rat.pow_zero]
    have := c.frame.reachMin_nonneg 0 s hs; have := c.upper s hs; grind
  | succ j ih =>
    intro s hs
    have hE : 0 ≤ (1 - c.δ) ^ j := Rat.pow_nonneg (by have := c.δle; grind)
    have hm := c.missing (j * c.steps) _ hE ih c.steps s hs
    rw [show (j + 1) * c.steps = j * c.steps + c.steps by rw [Nat.succ_mul]]
    rw [Rat.pow_succ]
    by_cases hx : 0 < x s
    · have hp := c.progress s hs hx
      have ha := c.frame.reachMin_add_avoidMax c.steps s hs
      have : avoidMax C goal c.steps s ≤ 1 - c.δ := by grind
      have := Rat.mul_le_mul_of_nonneg_left this hE
      grind
    · have := c.frame.reachMin_nonneg (j * c.steps + c.steps) s hs
      have : 0 ≤ (1 - c.δ) ^ j * (1 - c.δ) := Rat.mul_nonneg hE (by have := c.δle; grind)
      grind

/-- A certificate proves `Pmin=? [F goal]` from each state it covers. -/
theorem MinCert.pminProb {x : σ → Rat} (c : MinCert C goal x) {s : σ} (hs : c.inv s) :
    PminProb C goal s (x s) := by
  refine ⟨fun n => c.reach_le n s hs, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := geom_small (Y := 1) c.δpos c.δle (by grind) hε
  refine ⟨j * c.steps, ?_⟩
  have := c.decay j s hs
  simp only [Rat.one_mul] at hj
  show x s - ε < reachMin C goal (j * c.steps) s
  grind

/-- A Pmin certificate with progress given by a ranking bounded by `M`. -/
def MinCert.ofRanks {x : σ → Rat} (inv : σ → Prop) (F : MFrame C goal inv)
    (lower : ∀ s, inv s → 0 ≤ x s) (upper : ∀ s, inv s → x s ≤ 1)
    (onGoal : ∀ s, inv s → goal s = true → x s = 1)
    (sub : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, x s ≤ wsum c.2 x)
    (attain : ∀ s, inv s → goal s = false → ∃ c ∈ choices C s, wsum c.2 x ≤ x s)
    (rank : σ → Nat) (M : Nat) (hM : ∀ s, inv s → rank s ≤ M) (q : Rat) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → 0 < x s → ∀ c ∈ choices C s,
      ∃ pt ∈ c.2, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2)) :
    MinCert C goal x where
  inv := inv
  frame := F
  lower := lower
  upper := upper
  onGoal := onGoal
  sub := sub
  attain := attain
  steps := M
  δ := q ^ M
  δpos := Rat.pow_pos hq0
  δle := pow_le_one' (Rat.le_of_lt hq0) hq1 _
  progress := by
    intro s hs hx
    have h := F.reachMin_rank rank (Rat.le_of_lt hq0) hq1 step (rank s) s rfl hs (Or.inr hx)
    have hmono := F.reachMin_mono_le (hM s hs) s hs
    exact Rat.le_trans (pow_anti (Rat.le_of_lt hq0) hq1 (hM s hs)) (Rat.le_trans h hmono)

/-- Probability 1 under every scheduler from a ranking: every choice of every state outside the goal has a
step of weight at least `q` to a lower rank. -/
def MinCert.one (inv : σ → Prop) (F : MFrame C goal inv) (rank : σ → Nat) (M : Nat)
    (hM : ∀ s, inv s → rank s ≤ M) (q : Rat) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, ∃ pt ∈ c.2, q ≤ pt.1 ∧ rank pt.2 < rank s) :
    MinCert C goal (fun _ => 1) :=
  MinCert.ofRanks inv F (fun _ _ => by grind) (fun _ _ => Rat.le_refl) (fun _ _ _ => rfl)
    (fun s hs hg c hc => rat_le_of_eq (F.total s hs hg c hc).symm)
    (fun s hs hg => by
      obtain ⟨c, hc⟩ := exists_mem_choices C s
      exact ⟨c, hc, rat_le_of_eq (F.total s hs hg c hc)⟩)
    rank M hM q hq0 hq1 fun s hs hg _ c hc => by
      obtain ⟨pt, hpt, hq, hr⟩ := step s hs hg c hc
      exact ⟨pt, hpt, hq, hr, Or.inr (by grind)⟩

/-! ### Certificates for Pmax -/

/-- A certificate that `x s` is the most probability, over every scheduler, of reaching `goal` from every
state of `inv`: no choice does better than `x`, and the policy `pol` attains it with progress. -/
structure MaxCert (C : ChainOf Rat σ) (goal : σ → Bool) (x : σ → Rat) where
  inv : σ → Prop
  frame : MFrame C goal inv
  lower : ∀ s, inv s → 0 ≤ x s
  upper : ∀ s, inv s → x s ≤ 1
  onGoal : ∀ s, inv s → goal s = true → x s = 1
  super : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, wsum c.2 x ≤ x s
  pol : σ → String × List (Rat × σ)
  polIn : ∀ s, inv s → goal s = false → pol s ∈ choices C s
  polAttain : ∀ s, inv s → goal s = false → x s ≤ wsum (pol s).2 x
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → 0 < x s → δ ≤ reach (follow C pol) goal steps s

/-- The policy's DTMC has `x` as its probability. -/
def MaxCert.cert {x : σ → Rat} (c : MaxCert C goal x) : Cert (follow C c.pol) goal x where
  inv := c.inv
  closed := (c.frame.toFollow c.polIn).closed
  nonneg := (c.frame.toFollow c.polIn).nonneg
  total := (c.frame.toFollow c.polIn).total
  lower := c.lower
  upper := c.upper
  onGoal := c.onGoal
  fixed := fun s hs hg => Rat.le_antisymm (c.polAttain s hs hg) (c.super s hs hg _ (c.polIn s hs hg))
  steps := c.steps
  δ := c.δ
  δpos := c.δpos
  δle := c.δle
  progress := c.progress

theorem MaxCert.reach_le {x : σ → Rat} (c : MaxCert C goal x) :
    ∀ n s, c.inv s → reachMax C goal n s ≤ x s := by
  intro n; induction n with
  | zero =>
    intro s hs; simp only [reachMax]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [reachMax]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact optMax_le _ (choices_ne_nil C s) fun d hd => Rat.le_trans
        (wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h))
        (c.super s hs hg' d hd)

/-- A certificate proves `Pmax=? [F goal]` from each state it covers. -/
theorem MaxCert.pmaxProb {x : σ → Rat} (c : MaxCert C goal x) {s : σ} (hs : c.inv s) :
    PmaxProb C goal s (x s) := by
  refine ⟨fun n => c.reach_le n s hs, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (c.cert.reachProb (s := s) hs).2 ε hε
  exact ⟨n, lt_of_lt_of_le' hn (c.frame.reach_follow_le c.polIn n s hs)⟩

/-- A Pmax certificate with the policy's progress given by a ranking bounded by `M`. -/
def MaxCert.ofRanks {x : σ → Rat} (inv : σ → Prop) (F : MFrame C goal inv)
    (lower : ∀ s, inv s → 0 ≤ x s) (upper : ∀ s, inv s → x s ≤ 1)
    (onGoal : ∀ s, inv s → goal s = true → x s = 1)
    (super : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, wsum c.2 x ≤ x s)
    (pol : σ → String × List (Rat × σ)) (polIn : ∀ s, inv s → goal s = false → pol s ∈ choices C s)
    (polAttain : ∀ s, inv s → goal s = false → x s ≤ wsum (pol s).2 x)
    (rank : σ → Nat) (M : Nat) (hM : ∀ s, inv s → rank s ≤ M) (q : Rat) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (step : ∀ s, inv s → goal s = false → 0 < x s →
      ∃ pt ∈ (pol s).2, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2)) :
    MaxCert C goal x where
  inv := inv
  frame := F
  lower := lower
  upper := upper
  onGoal := onGoal
  super := super
  pol := pol
  polIn := polIn
  polAttain := polAttain
  steps := M
  δ := q ^ M
  δpos := Rat.pow_pos hq0
  δle := pow_le_one' (Rat.le_of_lt hq0) hq1 _
  progress := by
    intro s hs hx
    have F' := F.toFollow polIn
    have h := F'.reach_rank (x := x) rank (Rat.le_of_lt hq0) hq1
      (fun s hs hg hx => by rw [dist_follow]; exact step s hs hg hx) (rank s) s rfl hs (Or.inr hx)
    have hmono := F'.reach_mono_le (hM s hs) s hs
    exact Rat.le_trans (pow_anti (Rat.le_of_lt hq0) hq1 (hM s hs)) (Rat.le_trans h hmono)

/-! ### Certificates for Rmax and Rmin -/

/-- A certificate that `y s` is the most expected reward collected before reaching `goal`, from every state
of `inv`: every scheduler reaches the goal within `steps` steps with probability at least `δ`, no choice
does better than `y`, and the policy `pol` attains it. -/
structure RmaxCert (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (y : σ → Rat) where
  inv : σ → Prop
  frame : MFrame C goal inv
  lower : ∀ s, inv s → 0 ≤ y s
  bound : Rat
  upper : ∀ s, inv s → y s ≤ bound
  onGoal : ∀ s, inv s → goal s = true → y s = 0
  super : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, rew s c.1 + wsum c.2 y ≤ y s
  pol : σ → String × List (Rat × σ)
  polIn : ∀ s, inv s → goal s = false → pol s ∈ choices C s
  polAttain : ∀ s, inv s → goal s = false → y s ≤ rew s (pol s).1 + wsum (pol s).2 y
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → δ ≤ reachMin C goal steps s

/-- Every scheduler reaches the goal with probability 1. -/
def RmaxCert.certOne {rew : σ → String → Rat} {y : σ → Rat} (c : RmaxCert C goal rew y) :
    MinCert C goal (fun _ => 1) where
  inv := c.inv
  frame := c.frame
  lower := fun _ _ => by grind
  upper := fun _ _ => Rat.le_refl
  onGoal := fun _ _ _ => rfl
  sub := fun s hs hg d hd => rat_le_of_eq (c.frame.total s hs hg d hd).symm
  attain := fun s hs hg => ⟨c.pol s, c.polIn s hs hg, rat_le_of_eq (c.frame.total s hs hg _ (c.polIn s hs hg))⟩
  steps := c.steps
  δ := c.δ
  δpos := c.δpos
  δle := c.δle
  progress := fun s hs _ => c.progress s hs

/-- The policy's DTMC has `y` as its expected reward. -/
def RmaxCert.rewardCert {rew : σ → String → Rat} {y : σ → Rat} (c : RmaxCert C goal rew y) :
    RewardCert (follow C c.pol) goal (fun s => rew s (c.pol s).1) y where
  inv := c.inv
  frame := c.frame.toFollow c.polIn
  lower := c.lower
  bound := c.bound
  upper := c.upper
  onGoal := c.onGoal
  fixed := fun s hs hg => Rat.le_antisymm (c.polAttain s hs hg) (c.super s hs hg _ (c.polIn s hs hg))
  steps := c.steps
  δ := c.δ
  δpos := c.δpos
  δle := c.δle
  progress := fun s hs => Rat.le_trans (c.progress s hs) (c.frame.reachMin_le_follow c.polIn c.steps s hs)

theorem RmaxCert.cumul_le {rew : σ → String → Rat} {y : σ → Rat} (c : RmaxCert C goal rew y) :
    ∀ n s, c.inv s → cumulMax C goal rew n s ≤ y s := by
  intro n; induction n with
  | zero => intro s hs; exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [cumulMax]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      exact optMax_le _ (choices_ne_nil C s) fun d hd => by
        have := wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h)
        have := c.super s hs hg' d hd
        grind

/-- A certificate proves `Rmax=? [F goal]` from each state it covers. -/
theorem RmaxCert.rmaxReward {rew : σ → String → Rat} {y : σ → Rat} (c : RmaxCert C goal rew y) {s : σ}
    (hs : c.inv s) : RmaxReward C goal rew s (y s) := by
  refine ⟨c.certOne.pminProb (s := s) hs, fun n => c.cumul_le n s hs, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (c.rewardCert.expReward (s := s) hs).2.2 ε hε
  exact ⟨n, lt_of_lt_of_le' hn (c.frame.cumul_follow_le c.polIn n s hs)⟩

/-- A certificate that `y s` is the least expected reward collected before reaching `goal`, from every
state of `inv`: every scheduler reaches the goal within `steps` steps with probability at least `δ`, no
choice does better than `y`, and some choice attains it. -/
structure RminCert (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (y : σ → Rat) where
  inv : σ → Prop
  frame : MFrame C goal inv
  lower : ∀ s, inv s → 0 ≤ y s
  bound : Rat
  upper : ∀ s, inv s → y s ≤ bound
  onGoal : ∀ s, inv s → goal s = true → y s = 0
  sub : ∀ s, inv s → goal s = false → ∀ c ∈ choices C s, y s ≤ rew s c.1 + wsum c.2 y
  attain : ∀ s, inv s → goal s = false → ∃ c ∈ choices C s, rew s c.1 + wsum c.2 y ≤ y s
  steps : Nat
  δ : Rat
  δpos : 0 < δ
  δle : δ ≤ 1
  progress : ∀ s, inv s → δ ≤ reachMin C goal steps s

def RminCert.certOne {rew : σ → String → Rat} {y : σ → Rat} (c : RminCert C goal rew y) :
    MinCert C goal (fun _ => 1) where
  inv := c.inv
  frame := c.frame
  lower := fun _ _ => by grind
  upper := fun _ _ => Rat.le_refl
  onGoal := fun _ _ _ => rfl
  sub := fun s hs hg d hd => rat_le_of_eq (c.frame.total s hs hg d hd).symm
  attain := fun s hs hg => by
    obtain ⟨d, hd, _⟩ := c.attain s hs hg
    exact ⟨d, hd, rat_le_of_eq (c.frame.total s hs hg d hd)⟩
  steps := c.steps
  δ := c.δ
  δpos := c.δpos
  δle := c.δle
  progress := fun s hs _ => c.progress s hs

theorem RminCert.cumul_le {rew : σ → String → Rat} {y : σ → Rat} (c : RminCert C goal rew y) :
    ∀ n s, c.inv s → cumulMin C goal rew n s ≤ y s := by
  intro n; induction n with
  | zero => intro s hs; exact c.lower s hs
  | succ n ih =>
    intro s hs; simp only [cumulMin]; split
    · rename_i hg; rw [c.onGoal s hs hg]; exact Rat.le_refl
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      obtain ⟨d, hd, hle⟩ := c.attain s hs hg'
      have := optMin_le (fun c => rew s c.1 + wsum c.2 (cumulMin C goal rew n)) hd
      have := wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h)
      grind

theorem RminCert.missing {rew : σ → String → Rat} {y : σ → Rat} (c : RminCert C goal rew y) (n : Nat)
    (E : Rat) (hE0 : 0 ≤ E) (hE : ∀ t, c.inv t → y t - cumulMin C goal rew n t ≤ E) :
    ∀ k s, c.inv s → y s - cumulMin C goal rew (n + k) s ≤ E * avoidMax C goal k s := by
  intro k; induction k with
  | zero =>
    intro s hs; simp only [avoidMax, Nat.add_zero]; split
    · rename_i hg
      cases n <;> simp only [cumulMin, hg, ite_true] <;> rw [c.onGoal s hs hg] <;> grind
    · grind [hE s hs]
  | succ k ih =>
    intro s hs; rw [show n + (k + 1) = (n + k) + 1 from rfl]; simp only [avoidMax, cumulMin]; split
    · rename_i hg; rw [c.onGoal s hs hg]; grind
    · rename_i hg
      have hg' : goal s = false := by simpa using hg
      obtain ⟨d, hd, he⟩ := optMin_mem (fun c => rew s c.1 + wsum c.2 (cumulMin C goal rew (n + k)))
        (choices_ne_nil C s)
      rw [he]
      have h1 := c.sub s hs hg' d hd
      have h2 : wsum d.2 (fun t => y t - cumulMin C goal rew (n + k) t) ≤
          wsum d.2 (fun t => E * avoidMax C goal k t) :=
        wsum_mono (c.frame.nonneg s hs hg' d hd) fun pt h => ih _ (c.frame.closed s hs hg' d hd pt h)
      rw [← wsum_sub, wsum_mul] at h2
      have h3 := Rat.mul_le_mul_of_nonneg_left
        (le_optMax (fun c => wsum c.2 (avoidMax C goal k)) hd) hE0
      grind

theorem RminCert.decay {rew : σ → String → Rat} {y : σ → Rat} (c : RminCert C goal rew y) :
    ∀ j s, c.inv s → y s - cumulMin C goal rew (j * c.steps) s ≤ c.bound * (1 - c.δ) ^ j := by
  have hB : 0 ≤ c.bound ∨ ∀ s, ¬ c.inv s := by
    rcases Classical.em (∃ s, c.inv s) with ⟨s, hs⟩ | h
    · exact Or.inl (Rat.le_trans (c.lower s hs) (c.upper s hs))
    · exact Or.inr fun s hs => h ⟨s, hs⟩
  intro j; induction j with
  | zero =>
    intro s hs; simp only [Nat.zero_mul, Rat.pow_zero, Rat.mul_one, cumulMin]
    have := c.upper s hs; grind
  | succ j ih =>
    intro s hs
    have hB0 : 0 ≤ c.bound := hB.elim id fun h => absurd hs (h s)
    have hE : 0 ≤ c.bound * (1 - c.δ) ^ j := Rat.mul_nonneg hB0 (Rat.pow_nonneg (by have := c.δle; grind))
    have hm := c.missing (j * c.steps) _ hE ih c.steps s hs
    rw [show (j + 1) * c.steps = j * c.steps + c.steps by rw [Nat.succ_mul]]
    have hp := c.progress s hs
    have ha := c.frame.reachMin_add_avoidMax c.steps s hs
    have : avoidMax C goal c.steps s ≤ 1 - c.δ := by grind
    have := Rat.mul_le_mul_of_nonneg_left this hE
    rw [Rat.pow_succ]
    grind

/-- A certificate proves `Rmin=? [F goal]` from each state it covers. -/
theorem RminCert.rminReward {rew : σ → String → Rat} {y : σ → Rat} (c : RminCert C goal rew y) {s : σ}
    (hs : c.inv s) : RminReward C goal rew s (y s) := by
  refine ⟨c.frame.pmax_of_pmin_one hs (c.certOne.pminProb hs), fun n => c.cumul_le n s hs, fun ε hε => ?_⟩
  have hB0 : 0 ≤ c.bound := Rat.le_trans (c.lower s hs) (c.upper s hs)
  obtain ⟨j, hj⟩ := geom_small c.δpos c.δle hB0 hε
  refine ⟨j * c.steps, ?_⟩
  have := c.decay j s hs
  show y s - ε < cumulMin C goal rew (j * c.steps) s
  grind

/-! ### Checking a concrete certificate

Each checker decides, for every state of a finite list `S`, every condition of its certificate: every
choice's successors in the set (`mem`, every state it accepts in `S`), its weights at least 0 summing to 1,
and the value conditions; progress by a ranking `rank` and a least step weight `q`. `mem` is `S.contains`
in the `check…At` forms; a cheaper test (a table indexed by a code of the state, confirmed by decoding)
serves when `S` is long. -/

/-- A choice's successors satisfy `mem`, with weights at least 0 summing to 1. -/
def checkChoice (mem : σ → Bool) (c : String × List (Rat × σ)) : Bool :=
  c.2.all (fun pt => mem pt.2 && decide (0 ≤ pt.1)) && decide (wsum c.2 (fun _ => 1) = 1)

/-- A step of weight at least `q` to a lower rank, to the goal or a state of value above 0. -/
def checkStep (goal : σ → Bool) (x : σ → Rat) (rank : σ → Nat) (q : Rat) (s : σ)
    (c : String × List (Rat × σ)) : Bool :=
  c.2.any fun pt => decide (q ≤ pt.1) && decide (rank pt.2 < rank s) && (goal pt.2 || decide (0 < x pt.2))

/-- A state's conditions in a Pmin certificate: every choice no better than `x`, with progress where `x`
is above 0; some choice attaining `x`. -/
def checkMinState (C : ChainOf Rat σ) (goal : σ → Bool) (mem : σ → Bool) (x : σ → Rat)
    (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ x s) && decide (x s ≤ 1) &&
  (if goal s then decide (x s = 1) else
    (choices C s).all (fun c => checkChoice mem c && decide (x s ≤ wsum c.2 x) &&
      (!decide (0 < x s) || checkStep goal x rank q s c)) &&
    (choices C s).any (fun c => decide (wsum c.2 x ≤ x s)))

/-- A state's conditions in a Pmax certificate: no choice better than `x`; some choice attaining it, with
progress where `x` is above 0 (the policy). -/
def checkMaxState (C : ChainOf Rat σ) (goal : σ → Bool) (mem : σ → Bool) (x : σ → Rat)
    (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ x s) && decide (x s ≤ 1) &&
  (if goal s then decide (x s = 1) else
    (choices C s).all (fun c => checkChoice mem c && decide (wsum c.2 x ≤ x s)) &&
    (choices C s).any (fun c => decide (x s ≤ wsum c.2 x) && (!decide (0 < x s) || checkStep goal x rank q s c)))

/-- A state's conditions in an Rmax certificate: every choice with progress and no better than `y`, some
choice attaining it. -/
def checkRmaxState (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (mem : σ → Bool)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ y s) && decide (y s ≤ B) &&
  (if goal s then decide (y s = 0) else
    (choices C s).all (fun c => checkChoice mem c && decide (rew s c.1 + wsum c.2 y ≤ y s) &&
      checkStep goal (fun _ => 1) rank q s c) &&
    (choices C s).any (fun c => decide (y s ≤ rew s c.1 + wsum c.2 y)))

/-- A state's conditions in an Rmin certificate: every choice with progress and no better than `y`, some
choice attaining it. -/
def checkRminState (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (mem : σ → Bool)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) (s : σ) : Bool :=
  decide (0 ≤ y s) && decide (y s ≤ B) &&
  (if goal s then decide (y s = 0) else
    (choices C s).all (fun c => checkChoice mem c && decide (y s ≤ rew s c.1 + wsum c.2 y) &&
      checkStep goal (fun _ => 1) rank q s c) &&
    (choices C s).any (fun c => decide (rew s c.1 + wsum c.2 y ≤ y s)))

theorem checkChoice_spec {mem : σ → Bool} {c : String × List (Rat × σ)} (h : checkChoice mem c = true) :
    (∀ pt ∈ c.2, mem pt.2 = true ∧ 0 ≤ pt.1) ∧ wsum c.2 (fun _ => 1) = 1 := by
  simp only [checkChoice, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem checkStep_spec {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s : σ} {c : String × List (Rat × σ)}
    (h : checkStep goal x rank q s c = true) :
    ∃ pt ∈ c.2, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2) := by
  simp only [checkStep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨pt, hpt, ⟨hq, hr⟩, hg⟩ := h
  exact ⟨pt, hpt, hq, hr, hg⟩

theorem frame_of_checks {S : List σ} {mem : σ → Bool} (hmem : ∀ s, mem s = true → s ∈ S)
    (h : ∀ s ∈ S, goal s = false → ∀ c ∈ choices C s, checkChoice mem c = true) :
    MFrame C goal (· ∈ S) :=
  ⟨fun s hs hg c hc pt hpt => hmem _ ((checkChoice_spec (h s hs hg c hc)).1 pt hpt).1,
   fun s hs hg c hc pt hpt => ((checkChoice_spec (h s hs hg c hc)).1 pt hpt).2,
   fun s hs hg c hc => (checkChoice_spec (h s hs hg c hc)).2⟩

theorem progress_of_checks {S : List σ} {rank : σ → Nat} {q : Rat} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (F : MFrame C goal (· ∈ S))
    (h : ∀ s ∈ S, goal s = false → ∀ c ∈ choices C s, checkStep goal (fun _ => 1) rank q s c = true) :
    ∀ s ∈ S, q ^ maxRank rank S ≤ reachMin C goal (maxRank rank S) s :=
  F.progressAll rank _ (fun _ hS => le_maxRank rank hS) (Rat.le_of_lt hq0) hq1 fun s hS hg c hc => by
    obtain ⟨pt, hpt, h1, h2, _⟩ := checkStep_spec (h s hS hg c hc)
    exact ⟨pt, hpt, h1, h2⟩

/-- A Pmin certificate over `S` that `checkMinState` accepted in every state. -/
def MinCert.ofAll {S : List σ} {mem : σ → Bool} (hmem : ∀ s, mem s = true → s ∈ S) {x : σ → Rat}
    {rank : σ → Nat} {q : Rat} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hall : S.all (checkMinState C goal mem x rank q) = true) : MinCert C goal x :=
  have hs : ∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1 ∧ (goal s = true → x s = 1) ∧ (goal s = false →
      (∀ c ∈ choices C s, checkChoice mem c = true ∧ x s ≤ wsum c.2 x ∧
        (0 < x s → checkStep goal x rank q s c = true)) ∧
      ∃ c ∈ choices C s, wsum c.2 x ≤ x s) := by
    intro s hS
    have h := (List.all_eq_true.mp hall) s hS
    simp only [checkMinState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true] at h2
      obtain ⟨h3, h4⟩ := h2
      refine ⟨fun c hc => ?_, h4⟩
      obtain ⟨⟨h5, h6⟩, h7⟩ := h3 c hc
      exact ⟨h5, h6, fun hx => h7.elim (fun h => absurd hx h) id⟩
  let F : MFrame C goal (· ∈ S) := frame_of_checks hmem fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).1
  MinCert.ofRanks (· ∈ S) F (fun s hS => (hs s hS).1) (fun s hS => (hs s hS).2.1)
    (fun s hS hg => (hs s hS).2.2.1 hg) (fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2.1)
    (fun s hS hg => ((hs s hS).2.2.2 hg).2) rank (maxRank rank S) (fun _ hS => le_maxRank rank hS)
    q hq0 hq1 (fun s hS hg hx c hc => checkStep_spec ((((hs s hS).2.2.2 hg).1 c hc).2.2 hx))

theorem pminProb_of_all {S : List σ} {mem : σ → Bool} (hmem : ∀ s, mem s = true → s ∈ S) {x : σ → Rat}
    {rank : σ → Nat} {q : Rat} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hall : S.all (checkMinState C goal mem x rank q) = true) {s0 : σ} {v : Rat} (h0 : s0 ∈ S)
    (hv : x s0 = v) : PminProb C goal s0 v := by
  have := (MinCert.ofAll hmem hq0 hq1 hall).pminProb (s := s0) h0
  rwa [hv] at this

theorem pmaxProb_of_all {S : List σ} {mem : σ → Bool} (hmem : ∀ s, mem s = true → s ∈ S) {x : σ → Rat}
    {rank : σ → Nat} {q : Rat} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hall : S.all (checkMaxState C goal mem x rank q) = true) {s0 : σ} {v : Rat} (h0 : s0 ∈ S)
    (hv : x s0 = v) : PmaxProb C goal s0 v := by
  have hs : ∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1 ∧ (goal s = true → x s = 1) ∧ (goal s = false →
      (∀ c ∈ choices C s, checkChoice mem c = true ∧ wsum c.2 x ≤ x s) ∧
      ∃ c ∈ choices C s, x s ≤ wsum c.2 x ∧ (0 < x s → checkStep goal x rank q s c = true)) := by
    intro s hs'
    have h := (List.all_eq_true.mp hall) s hs'
    simp only [checkMaxState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true] at h2
      obtain ⟨h3, c, hc, h4, h5⟩ := h2
      exact ⟨h3, c, hc, h4, fun hx => h5.elim (fun h => absurd hx h) id⟩
  -- a policy: in each state of `S` outside the goal, an attaining choice with progress
  have hex : ∀ s, ∃ c : String × List (Rat × σ), s ∈ S → goal s = false →
      c ∈ choices C s ∧ x s ≤ wsum c.2 x ∧ (0 < x s → checkStep goal x rank q s c = true) := by
    intro s
    by_cases h : s ∈ S ∧ goal s = false
    · obtain ⟨c, hc, h1, h2⟩ := ((hs s h.1).2.2.2 h.2).2
      exact ⟨c, fun _ _ => ⟨hc, h1, h2⟩⟩
    · exact ⟨("", []), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨pol, hpol⟩ := Classical.axiomOfChoice hex
  let F : MFrame C goal (· ∈ S) :=
    frame_of_checks hmem fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).1
  let c : MaxCert C goal x := MaxCert.ofRanks (· ∈ S) F (fun s hS => (hs s hS).1)
    (fun s hS => (hs s hS).2.1) (fun s hS hg => (hs s hS).2.2.1 hg)
    (fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2) pol (fun s hS hg => (hpol s hS hg).1)
    (fun s hS hg => (hpol s hS hg).2.1) rank (maxRank rank S) (fun _ hS => le_maxRank rank hS) q hq0 hq1
    (fun s hS hg hx => checkStep_spec ((hpol s hS hg).2.2 hx))
  have := c.pmaxProb (s := s0) h0
  rwa [hv] at this

theorem rmaxReward_of_all {rew : σ → String → Rat} {S : List σ} {mem : σ → Bool}
    (hmem : ∀ s, mem s = true → s ∈ S) {y : σ → Rat} {B : Rat} {rank : σ → Nat} {q : Rat} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hall : S.all (checkRmaxState C goal rew mem y B rank q) = true) {s0 : σ} {v : Rat}
    (h0 : s0 ∈ S) (hv : y s0 = v) : RmaxReward C goal rew s0 v := by
  have hs : ∀ s ∈ S, 0 ≤ y s ∧ y s ≤ B ∧ (goal s = true → y s = 0) ∧ (goal s = false →
      (∀ c ∈ choices C s, checkChoice mem c = true ∧ rew s c.1 + wsum c.2 y ≤ y s ∧
        checkStep goal (fun _ => 1) rank q s c = true) ∧
      ∃ c ∈ choices C s, y s ≤ rew s c.1 + wsum c.2 y) := by
    intro s hs'
    have h := (List.all_eq_true.mp hall) s hs'
    simp only [checkRmaxState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h2
      obtain ⟨h3, h4⟩ := h2
      exact ⟨fun c hc => ⟨(h3 c hc).1.1, (h3 c hc).1.2, (h3 c hc).2⟩, h4⟩
  have hex : ∀ s, ∃ c : String × List (Rat × σ), s ∈ S → goal s = false →
      c ∈ choices C s ∧ y s ≤ rew s c.1 + wsum c.2 y := by
    intro s
    by_cases h : s ∈ S ∧ goal s = false
    · obtain ⟨c, hc, h1⟩ := ((hs s h.1).2.2.2 h.2).2
      exact ⟨c, fun _ _ => ⟨hc, h1⟩⟩
    · exact ⟨("", []), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨pol, hpol⟩ := Classical.axiomOfChoice hex
  let F : MFrame C goal (· ∈ S) :=
    frame_of_checks hmem fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).1
  have hp := progress_of_checks hq0 hq1 F
    fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2.2
  let c : RmaxCert C goal rew y :=
    { inv := (· ∈ S), frame := F, lower := fun s hS => (hs s hS).1, bound := B,
      upper := fun s hS => (hs s hS).2.1, onGoal := fun s hS hg => (hs s hS).2.2.1 hg,
      super := fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2.1,
      pol := pol, polIn := fun s hS hg => (hpol s hS hg).1, polAttain := fun s hS hg => (hpol s hS hg).2,
      steps := maxRank rank S, δ := q ^ maxRank rank S, δpos := Rat.pow_pos hq0,
      δle := pow_le_one' (Rat.le_of_lt hq0) hq1 _, progress := hp }
  have := c.rmaxReward (s := s0) h0
  rwa [hv] at this

theorem rminReward_of_all {rew : σ → String → Rat} {S : List σ} {mem : σ → Bool}
    (hmem : ∀ s, mem s = true → s ∈ S) {y : σ → Rat} {B : Rat} {rank : σ → Nat} {q : Rat} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hall : S.all (checkRminState C goal rew mem y B rank q) = true) {s0 : σ} {v : Rat}
    (h0 : s0 ∈ S) (hv : y s0 = v) : RminReward C goal rew s0 v := by
  have hs : ∀ s ∈ S, 0 ≤ y s ∧ y s ≤ B ∧ (goal s = true → y s = 0) ∧ (goal s = false →
      (∀ c ∈ choices C s, checkChoice mem c = true ∧ y s ≤ rew s c.1 + wsum c.2 y ∧
        checkStep goal (fun _ => 1) rank q s c = true) ∧
      ∃ c ∈ choices C s, rew s c.1 + wsum c.2 y ≤ y s) := by
    intro s hs'
    have h := (List.all_eq_true.mp hall) s hs'
    simp only [checkRminState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, List.any_eq_true] at h2
      obtain ⟨h3, h4⟩ := h2
      exact ⟨fun c hc => ⟨(h3 c hc).1.1, (h3 c hc).1.2, (h3 c hc).2⟩, h4⟩
  let F : MFrame C goal (· ∈ S) :=
    frame_of_checks hmem fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).1
  have hp := progress_of_checks hq0 hq1 F
    fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2.2
  let c : RminCert C goal rew y :=
    { inv := (· ∈ S), frame := F, lower := fun s hS => (hs s hS).1, bound := B,
      upper := fun s hS => (hs s hS).2.1, onGoal := fun s hS hg => (hs s hS).2.2.1 hg,
      sub := fun s hS hg c hc => (((hs s hS).2.2.2 hg).1 c hc).2.1,
      attain := fun s hS hg => ((hs s hS).2.2.2 hg).2,
      steps := maxRank rank S, δ := q ^ maxRank rank S, δpos := Rat.pow_pos hq0,
      δle := pow_le_one' (Rat.le_of_lt hq0) hq1 _, progress := hp }
  have := c.rminReward (s := s0) h0
  rwa [hv] at this

/-- A large check is split into parts, each its own `decide +kernel` (so its own kernel check, whose memory
is freed before the next): a list's parts joined by `all_append_of`, or a computed list's consecutive
slices `(S.drop a).take c` joined by `all_drop_step` from `all_of_drop` to `all_drop_end`. -/
theorem all_append_of {a b : List σ} {f : σ → Bool} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem all_of_drop {S : List σ} {f : σ → Bool} (h : (S.drop 0).all f = true) : S.all f = true := by
  simpa using h

theorem all_drop_step {S : List σ} {f : σ → Bool} (a c : Nat) (h1 : ((S.drop a).take c).all f = true)
    (h2 : (S.drop (a + c)).all f = true) : (S.drop a).all f = true := by
  rw [← List.take_append_drop c (S.drop a), List.drop_drop]
  exact all_append_of h1 h2

theorem all_drop_end {S : List σ} {f : σ → Bool} (a : Nat) (h : S.length ≤ a) : (S.drop a).all f = true := by
  simp [List.drop_eq_nil_of_le h]

/-! #### With `S.contains` as the set: one Boolean for the kernel -/

section Contains
variable [DecidableEq σ]

theorem mem_of_contains {S : List σ} : ∀ s, S.contains s = true → s ∈ S :=
  fun _ h => List.contains_iff_mem.mp h

/-- A Pmin certificate over `S`, decided. -/
def checkMin (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat) (rank : σ → Nat) (q : Rat) :
    Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkMinState C goal S.contains x rank q)

/-- A Pmax certificate over `S`, decided; the policy is any attaining choice with progress. -/
def checkMax (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat) (rank : σ → Nat) (q : Rat) :
    Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkMaxState C goal S.contains x rank q)

/-- An Rmax certificate over `S`, decided. -/
def checkRmax (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (S : List σ) (y : σ → Rat)
    (B : Rat) (rank : σ → Nat) (q : Rat) : Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkRmaxState C goal rew S.contains y B rank q)

/-- An Rmin certificate over `S`, decided. -/
def checkRmin (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (S : List σ) (y : σ → Rat)
    (B : Rat) (rank : σ → Nat) (q : Rat) : Bool :=
  decide (0 < q) && decide (q ≤ 1) && S.all (checkRminState C goal rew S.contains y B rank q)

/-- A Pmin certificate that `checkMin` accepted. -/
def MinCert.ofCheck {S : List σ} {x : σ → Rat} {rank : σ → Nat} {q : Rat}
    (h : checkMin C goal S x rank q = true) : MinCert C goal x := by
  simp only [checkMin, Bool.and_eq_true, decide_eq_true_eq] at h
  exact MinCert.ofAll mem_of_contains h.1.1 h.1.2 h.2

/-- `checkMin` and the value `v` at `s0`, decided together. -/
def checkPminAt (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat) (rank : σ → Nat)
    (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  checkMin C goal S x rank q && S.contains s0 && decide (x s0 = v)

theorem pminProb_of_check {S : List σ} {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkPminAt C goal S x rank q s0 v = true) : PminProb C goal s0 v := by
  simp only [checkPminAt, checkMin, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact pminProb_of_all mem_of_contains h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-- `checkMax` and the value `v` at `s0`, decided together. -/
def checkPmaxAt (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) (x : σ → Rat) (rank : σ → Nat)
    (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  checkMax C goal S x rank q && S.contains s0 && decide (x s0 = v)

theorem pmaxProb_of_check {S : List σ} {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkPmaxAt C goal S x rank q s0 v = true) : PmaxProb C goal s0 v := by
  simp only [checkPmaxAt, checkMax, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact pmaxProb_of_all mem_of_contains h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-- `checkRmax` and the value `v` at `s0`, decided together. -/
def checkRmaxAt (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (S : List σ)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  checkRmax C goal rew S y B rank q && S.contains s0 && decide (y s0 = v)

theorem rmaxReward_of_check {rew : σ → String → Rat} {S : List σ} {y : σ → Rat} {B : Rat}
    {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkRmaxAt C goal rew S y B rank q s0 v = true) : RmaxReward C goal rew s0 v := by
  simp only [checkRmaxAt, checkRmax, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact rmaxReward_of_all mem_of_contains h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

/-- `checkRmin` and the value `v` at `s0`, decided together. -/
def checkRminAt (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (S : List σ)
    (y : σ → Rat) (B : Rat) (rank : σ → Nat) (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  checkRmin C goal rew S y B rank q && S.contains s0 && decide (y s0 = v)

theorem rminReward_of_check {rew : σ → String → Rat} {S : List σ} {y : σ → Rat} {B : Rat}
    {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkRminAt C goal rew S y B rank q s0 v = true) : RminReward C goal rew s0 v := by
  simp only [checkRminAt, checkRmin, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact rminReward_of_all mem_of_contains h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

end Contains

/-! #### A table as the set

For a long `S`, a search tree keyed by a number of each state (`code`) tests membership in a few steps:
`memTab` finds the state's number in the tree and decodes it back to the state; `tabStates` lists the
tree's states. The same tree can carry each state's values (`Tab.get`). -/

/-- A binary search tree from numbers to values. -/
inductive Tab (α : Type) where
  | nil
  | node (l : Tab α) (k : Nat) (v : α) (r : Tab α)

/-- The value at number `i`. -/
def Tab.find? {α : Type} : Tab α → Nat → Option α
  | .nil, _ => none
  | .node l k v r, i => if i < k then l.find? i else if k < i then r.find? i else some v

/-- The value at number `i`, or `d`. -/
def Tab.get {α : Type} (t : Tab α) (i : Nat) (d : α) : α := (t.find? i).getD d

/-- The numbers in the tree. -/
def Tab.keys {α : Type} : Tab α → List Nat
  | .nil => []
  | .node l k _ r => l.keys ++ k :: r.keys

theorem Tab.mem_keys {α : Type} : ∀ (t : Tab α) (i : Nat) (v : α), t.find? i = some v → i ∈ t.keys
  | .nil, _, _, h => by simp [Tab.find?] at h
  | .node l k _ r, i, v, h => by
    simp only [Tab.find?] at h
    simp only [Tab.keys, List.mem_append, List.mem_cons]
    split at h
    · exact Or.inl (Tab.mem_keys l i v h)
    · split at h
      · exact Or.inr (Or.inr (Tab.mem_keys r i v h))
      · exact Or.inr (Or.inl (by omega))

/-- A tree from a list sorted by number, split at the middle at each level (`depth` levels at most:
the list's length is always enough). Structural recursion, so the kernel builds it. -/
def Tab.ofSorted {α : Type} : (depth : Nat) → List (Nat × α) → Tab α
  | 0, _ => .nil
  | d + 1, l =>
    match l.drop (l.length / 2) with
    | [] => .nil
    | (k, v) :: r => .node (Tab.ofSorted d (l.take (l.length / 2))) k v (Tab.ofSorted d r)

/-- A tree from a list sorted by number. -/
def Tab.ofList {α : Type} (l : List (Nat × α)) : Tab α := Tab.ofSorted l.length l

/-- The tree's states, decoded. -/
def tabStates {α : Type} (decode : Nat → σ) (t : Tab α) : List σ := t.keys.map decode

/-- `s`'s number is in the tree and decodes to `s`. -/
def memTab [DecidableEq σ] {α : Type} (code : σ → Nat) (decode : Nat → σ) (t : Tab α) (s : σ) : Bool :=
  (t.find? (code s)).isSome && decide (decode (code s) = s)

theorem mem_of_memTab [DecidableEq σ] {α : Type} {code : σ → Nat} {decode : Nat → σ} {t : Tab α} :
    ∀ s, memTab code decode t s = true → s ∈ tabStates decode t := by
  intro s h
  simp only [memTab, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨v, hv⟩, h2⟩ := h
  exact List.mem_map.mpr ⟨code s, Tab.mem_keys t _ v hv, h2⟩

/-! ### Checking values against a frame proved by hand

When the states, their closure and progress are proved by hand (an `MFrame` over `inv`, every state of
`inv` listed in `S`, and a bound on reaching the goal), only each state's values are left to the kernel:
no membership test, so a check costs about one pass over the choices. -/

/-- A state's value conditions in a Pmin certificate. -/
def valsMinState (C : ChainOf Rat σ) (goal : σ → Bool) (x : σ → Rat) (s : σ) : Bool :=
  decide (0 ≤ x s) && decide (x s ≤ 1) &&
  (if goal s then decide (x s = 1) else
    (choices C s).all (fun c => decide (x s ≤ wsum c.2 x)) && (choices C s).any (fun c => decide (wsum c.2 x ≤ x s)))

/-- A state's value conditions in an Rmax certificate. -/
def valsRmaxState (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (y : σ → Rat) (B : Rat)
    (s : σ) : Bool :=
  decide (0 ≤ y s) && decide (y s ≤ B) &&
  (if goal s then decide (y s = 0) else
    (choices C s).all (fun c => decide (rew s c.1 + wsum c.2 y ≤ y s)) &&
    (choices C s).any (fun c => decide (y s ≤ rew s c.1 + wsum c.2 y)))

/-- A state's value conditions in an Rmin certificate. -/
def valsRminState (C : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → String → Rat) (y : σ → Rat) (B : Rat)
    (s : σ) : Bool :=
  decide (0 ≤ y s) && decide (y s ≤ B) &&
  (if goal s then decide (y s = 0) else
    (choices C s).all (fun c => decide (y s ≤ rew s c.1 + wsum c.2 y)) &&
    (choices C s).any (fun c => decide (rew s c.1 + wsum c.2 y ≤ y s)))

theorem pminProb_of_vals (F : MFrame C goal inv) {S : List σ} (hS : ∀ s, inv s → s ∈ S) {steps : Nat}
    {δ : Rat} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {x : σ → Rat}
    (hp : ∀ s, inv s → 0 < x s → δ ≤ reachMin C goal steps s) (hall : S.all (valsMinState C goal x) = true)
    {s0 : σ} {v : Rat} (h0 : inv s0) (hv : x s0 = v) : PminProb C goal s0 v := by
  simp only [List.all_eq_true] at hall
  have hs : ∀ s, inv s → 0 ≤ x s ∧ x s ≤ 1 ∧ (goal s = true → x s = 1) ∧ (goal s = false →
      (∀ c ∈ choices C s, x s ≤ wsum c.2 x) ∧ ∃ c ∈ choices C s, wsum c.2 x ≤ x s) := by
    intro s hi
    have h := hall s (hS s hi)
    simp only [valsMinState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => by simpa [hg] using h2, fun hg => ?_⟩
    simpa [hg, List.all_eq_true, List.any_eq_true] using h2
  let c : MinCert C goal x :=
    { inv := inv, frame := F, lower := fun s hi => (hs s hi).1, upper := fun s hi => (hs s hi).2.1,
      onGoal := fun s hi hg => (hs s hi).2.2.1 hg, sub := fun s hi hg => ((hs s hi).2.2.2 hg).1,
      attain := fun s hi hg => ((hs s hi).2.2.2 hg).2, steps := steps, δ := δ, δpos := hδ0, δle := hδ1,
      progress := hp }
  have := c.pminProb (s := s0) h0
  rwa [hv] at this

theorem rmaxReward_of_vals (F : MFrame C goal inv) {S : List σ} (hS : ∀ s, inv s → s ∈ S) {steps : Nat}
    {δ : Rat} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp : ∀ s, inv s → δ ≤ reachMin C goal steps s)
    {rew : σ → String → Rat} {y : σ → Rat} {B : Rat} (hall : S.all (valsRmaxState C goal rew y B) = true)
    {s0 : σ} {v : Rat} (h0 : inv s0) (hv : y s0 = v) : RmaxReward C goal rew s0 v := by
  simp only [List.all_eq_true] at hall
  have hs : ∀ s, inv s → 0 ≤ y s ∧ y s ≤ B ∧ (goal s = true → y s = 0) ∧ (goal s = false →
      (∀ c ∈ choices C s, rew s c.1 + wsum c.2 y ≤ y s) ∧ ∃ c ∈ choices C s, y s ≤ rew s c.1 + wsum c.2 y) := by
    intro s hi
    have h := hall s (hS s hi)
    simp only [valsRmaxState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => by simpa [hg] using h2, fun hg => ?_⟩
    simpa [hg, List.all_eq_true, List.any_eq_true] using h2
  have hex : ∀ s, ∃ c : String × List (Rat × σ), inv s → goal s = false →
      c ∈ choices C s ∧ y s ≤ rew s c.1 + wsum c.2 y := by
    intro s
    by_cases h : inv s ∧ goal s = false
    · obtain ⟨c, hc, h1⟩ := ((hs s h.1).2.2.2 h.2).2
      exact ⟨c, fun _ _ => ⟨hc, h1⟩⟩
    · exact ⟨("", []), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨pol, hpol⟩ := Classical.axiomOfChoice hex
  let c : RmaxCert C goal rew y :=
    { inv := inv, frame := F, lower := fun s hi => (hs s hi).1, bound := B, upper := fun s hi => (hs s hi).2.1,
      onGoal := fun s hi hg => (hs s hi).2.2.1 hg, super := fun s hi hg => ((hs s hi).2.2.2 hg).1,
      pol := pol, polIn := fun s hi hg => (hpol s hi hg).1, polAttain := fun s hi hg => (hpol s hi hg).2,
      steps := steps, δ := δ, δpos := hδ0, δle := hδ1, progress := hp }
  have := c.rmaxReward (s := s0) h0
  rwa [hv] at this

theorem rminReward_of_vals (F : MFrame C goal inv) {S : List σ} (hS : ∀ s, inv s → s ∈ S) {steps : Nat}
    {δ : Rat} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp : ∀ s, inv s → δ ≤ reachMin C goal steps s)
    {rew : σ → String → Rat} {y : σ → Rat} {B : Rat} (hall : S.all (valsRminState C goal rew y B) = true)
    {s0 : σ} {v : Rat} (h0 : inv s0) (hv : y s0 = v) : RminReward C goal rew s0 v := by
  simp only [List.all_eq_true] at hall
  have hs : ∀ s, inv s → 0 ≤ y s ∧ y s ≤ B ∧ (goal s = true → y s = 0) ∧ (goal s = false →
      (∀ c ∈ choices C s, y s ≤ rew s c.1 + wsum c.2 y) ∧ ∃ c ∈ choices C s, rew s c.1 + wsum c.2 y ≤ y s) := by
    intro s hi
    have h := hall s (hS s hi)
    simp only [valsRminState, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => by simpa [hg] using h2, fun hg => ?_⟩
    simpa [hg, List.all_eq_true, List.any_eq_true] using h2
  let c : RminCert C goal rew y :=
    { inv := inv, frame := F, lower := fun s hi => (hs s hi).1, bound := B, upper := fun s hi => (hs s hi).2.1,
      onGoal := fun s hi hg => (hs s hi).2.2.1 hg, sub := fun s hi hg => ((hs s hi).2.2.2 hg).1,
      attain := fun s hi hg => ((hs s hi).2.2.2 hg).2, steps := steps, δ := δ, δpos := hδ0, δle := hδ1,
      progress := hp }
  have := c.rminReward (s := s0) h0
  rwa [hv] at this

/-! ### Finding a certificate

These only propose: what they find is accepted only if a checker accepts it. -/

/-- The DTMC with every choice's successors as one distribution: the same reachable states. -/
def union (C : ChainOf Rat σ) : ChainOf Rat σ :=
  { C with choices := fun s => [("", (choices C s).flatMap (·.2))] }

/-- The states reachable from `C.init` under any scheduler, at most `fuel` expanded. -/
def reachableAll [DecidableEq σ] (C : ChainOf Rat σ) (fuel : Nat := 1000000) : List σ :=
  Exact.reachable (union C) fuel

/-- One round of ranking for progress under every scheduler: a state with no rank yet takes one more than
the highest of its choices' best ranked successors (through weight above 0), when every choice has one. -/
def rankRoundAll [DecidableEq σ] (C : ChainOf Rat σ) (r : List (σ × Option Nat)) : List (σ × Option Nat) :=
  r.map fun (s, k) =>
    if k.isSome then (s, k) else
      let best := fun (c : String × List (Rat × σ)) => c.2.foldl (fun (b : Option Nat) (pt : Rat × σ) =>
        if pt.1 > 0 then match (r.lookup pt.2).join, b with
          | some m, none => some (m + 1)
          | some m, some b => some (min b (m + 1))
          | none, b => b else b) none
      (s, (choices C s).foldl (fun (acc : Option Nat) c => match acc, best c with
        | some a, some b => some (max a b)
        | _, _ => none) (some 0))

/-- Each state's rank towards `goal` under every scheduler (`none`: some scheduler avoids it). -/
def ranksAll [DecidableEq σ] (C : ChainOf Rat σ) (goal : σ → Bool) (S : List σ) : List (σ × Option Nat) :=
  (List.range S.length).foldl (fun r _ => rankRoundAll C r) (S.map fun s => (s, if goal s then some 0 else none))

end LeanFM.Probabilistic.Exact.Mdp
