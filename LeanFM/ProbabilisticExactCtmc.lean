import LeanFM.ProbabilisticExact

/-! Exact answers to a CTMC's untimed and long-run questions, and certificates that prove them
(clause selfhost.logic.probabilistic-proofs).

A CTMC is a `ChainOf Rat σ` whose weights are rates. `jumps C s` are a state's moves to other states,
every enabled command's rates together, as `build` adds them (a self-loop does not change the state and
is dropped); `exitRate C s` is their sum.

What is rational, and so stated and proved here:
- The embedded chain (`embedded C`): from `s`, each jump taken with its rate over `exitRate C s`; a state
  with no jump an absorbing self-loop. A CTMC's `P=? [F goal]` is the embedded chain's `ReachProb`
  (`CtmcReachProb`), its `P=? [a U b]` that of the embedded chain with every state satisfying neither `a`
  nor `b` made absorbing (`absorb`, `CtmcUntilProb`), and its `R=? [F goal]` for a state reward `r` (a rate
  earned per unit of time) the embedded chain's `ExpReward` with `r s / exitRate C s` earned on each visit,
  the expected reward of one sojourn (`CtmcExpReward`). The DTMC certificates (`Cert`, `RewardCert`,
  `checkReachAt`, `checkRewardAt`) prove them, run on `embedded C`.
- A stationary distribution over a list `S` of states (`Stationary`): no repeated state, rates at least 0,
  closed under jumps of positive rate, `pi ≥ 0`, `Σ pi = 1` and `pi Q = 0`, written as balance: each state's
  outflow `pi t · exitRate C t` equals its inflow `Σ_s pi s · rateTo C s t`. `Irreducible C S`: every state
  of `S` reaches every other by jumps of positive rate. `Stationary.unique` proves, in Lean, that an
  irreducible `S` has at most one stationary distribution: a stationary distribution of an irreducible
  chain is positive everywhere, and the difference of two, scaled to vanish at one state, is a nonnegative
  balanced vector with a zero, so zero everywhere.
- `SteadyReward C r v`: `S` is the set of states reachable from `C.init` (`ReachableSet`), it is
  irreducible, it has a stationary distribution, and every stationary distribution gives `Σ pi s · r s = v`.
  `SteadyProb C goal v` is the same with `r` the indicator of `goal`. PRISM's `S=? [goal]` and
  `R=? [S]` are the long-run fraction of time in `goal` and the long-run reward rate; that these equal the
  stationary distribution's for a finite irreducible CTMC is the textbook ergodic theorem, which is not
  proved in Lean: what is proved is irreducibility, existence and uniqueness of the stationary
  distribution, and its value.

Time-bounded properties (`F<=T`, `C<=T`, `I=T`) involve exponentials of the rate matrix, which are not
rational, and are not here.

`checkStationary`, `checkToward` and `checkFrom` decide a concrete certificate over a finite list of states
for the kernel to evaluate (`decide +kernel`); `checkSteady` decides them together with the value, and
`steadyReward_of_check` turns its acceptance into `SteadyReward`. `ctmcReachProb_of_check`,
`ctmcUntilProb_of_check` and `ctmcExpReward_of_check` do the same for the untimed properties, with the DTMC
checkers run on the embedded chain (`checkRewardAt` is `checkReward` at one initial state). Tables are read
with `tget`. The finders (`solveStationary`, `spanningTree`, and `reachable`, `ranks`, `solveReach`,
`solveReward` on `embedded C`) only propose.

The kernel shares a term it has evaluated, so each state's jumps are computed once however many checks ask
for them; what costs is evaluating the model's choices once per state and comparing states. A state type
whose `DecidableEq` the kernel evaluates slowly (`Array`'s) is best compared through a faster instance in
the proof, which decides the same equalities.

Self-loops are recognised by equality of states, where `build` compares keys: the two agree whenever the
key is injective, as every model's key, rendering all its variables, is. -/

namespace LeanFM.Probabilistic.Exact

variable {σ : Type}

/-! ### Finite sums -/

/-- `Σ_{s ∈ S} f s`. -/
def lsum (S : List σ) (f : σ → Rat) : Rat := S.foldr (fun s a => f s + a) 0

theorem lsum_nil (f : σ → Rat) : lsum [] f = 0 := rfl

theorem lsum_cons (s : σ) (S : List σ) (f : σ → Rat) : lsum (s :: S) f = f s + lsum S f := rfl

theorem lsum_congr {S : List σ} {f g : σ → Rat} (h : ∀ s ∈ S, f s = g s) : lsum S f = lsum S g := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    simp only [lsum_cons]; rw [h s (by simp), ih fun t ht => h t (by simp [ht])]

theorem lsum_lin (S : List σ) (a b : Rat) (f g : σ → Rat) :
    lsum S (fun s => a * f s - b * g s) = a * lsum S f - b * lsum S g := by
  induction S with
  | nil => simp only [lsum_nil]; grind
  | cons s S ih => simp only [lsum_cons]; rw [ih]; grind

theorem lsum_nonneg {S : List σ} {f : σ → Rat} (h : ∀ s ∈ S, 0 ≤ f s) : 0 ≤ lsum S f := by
  induction S with
  | nil => exact Rat.le_refl
  | cons s S ih =>
    simp only [lsum_cons]
    have := h s (by simp); have := ih fun t ht => h t (by simp [ht]); grind

theorem le_lsum {S : List σ} {f : σ → Rat} (h : ∀ s ∈ S, 0 ≤ f s) {s : σ} (hs : s ∈ S) : f s ≤ lsum S f := by
  induction S with
  | nil => simp at hs
  | cons u S ih =>
    simp only [lsum_cons]
    have hu := h u (by simp)
    have hr := lsum_nonneg (S := S) (f := f) fun t ht => h t (by simp [ht])
    rcases List.mem_cons.mp hs with rfl | hs
    · grind
    · have := ih (fun t ht => h t (by simp [ht])) hs; grind

theorem lsum_zero {S : List σ} {f : σ → Rat} (h : ∀ s ∈ S, f s = 0) : lsum S f = 0 := by
  induction S with
  | nil => rfl
  | cons s S ih => simp only [lsum_cons]; rw [h s (by simp), ih fun t ht => h t (by simp [ht])]; grind

/-- Some state of a nonempty list minimises `f`. -/
theorem exists_min (f : σ → Rat) : ∀ {S : List σ}, S ≠ [] → ∃ m ∈ S, ∀ s ∈ S, f m ≤ f s
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun s hs => by simp at hs; subst hs; exact Rat.le_refl⟩
  | a :: b :: S, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min f (S := b :: S) (by simp)
    by_cases hle : f a ≤ f m
    · refine ⟨a, by simp, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Rat.le_refl
      · exact Rat.le_trans hle (hmin s hs)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Rat.le_of_lt (Rat.not_le.mp hle)
      · exact hmin s hs

/-! ### The jumps of a CTMC and its embedded chain -/

section
variable [DecidableEq σ]

/-- A CTMC state's jumps, each a rate and a target: every enabled command's, self-loops dropped. -/
def jumps (C : ChainOf Rat σ) (s : σ) : List (Rat × σ) :=
  ((C.choices s).flatMap (·.2)).filter fun pt => decide (pt.2 ≠ s)

/-- The rate of leaving `s`. -/
def exitRate (C : ChainOf Rat σ) (s : σ) : Rat := wsum (jumps C s) fun _ => 1

/-- The embedded (jump) chain: each jump taken with its rate over the exit rate; a state with exit rate 0
has no choice, so `dist` gives it a self-loop. -/
def embedded (C : ChainOf Rat σ) : ChainOf Rat σ where
  kind := .dtmc
  init := C.init
  key := C.key
  choices s :=
    let e := exitRate C s
    if e = 0 then [] else [("jump", (jumps C s).map fun pt => (pt.1 / e, pt.2))]

end

/-- The same model with the states satisfying `stop` made absorbing. -/
def absorb {W : Type} (C : ChainOf W σ) (stop : σ → Bool) : ChainOf W σ :=
  { C with choices := fun s => if stop s then [] else C.choices s }

section
variable [DecidableEq σ]

/-- PRISM's `P=? [F goal]` on a CTMC from `s` is `v`. -/
def CtmcReachProb (C : ChainOf Rat σ) (goal : σ → Bool) (s : σ) (v : Rat) : Prop :=
  ReachProb (embedded C) goal s v

/-- PRISM's `P=? [a U b]` on a CTMC from `s` is `v`: reaching `b` through states satisfying `a`. -/
def CtmcUntilProb (C : ChainOf Rat σ) (a b : σ → Bool) (s : σ) (v : Rat) : Prop :=
  ReachProb (embedded (absorb C fun t => !a t && !b t)) b s v

/-- PRISM's `R=? [F goal]` on a CTMC from `s` is `v`, for the state reward `r` (earned per unit of time):
`goal` is reached with probability 1, and each visit to `s` earns `r s` times the expected sojourn,
`1 / exitRate C s`. -/
def CtmcExpReward (C : ChainOf Rat σ) (goal : σ → Bool) (r : σ → Rat) (s : σ) (v : Rat) : Prop :=
  ExpReward (embedded C) goal (fun t => r t / exitRate C t) s v

/-! ### Stationary distributions -/

/-- The rate from `s` to `t`, `t ≠ s`. -/
def rateTo (C : ChainOf Rat σ) (s t : σ) : Rat :=
  (jumps C s).foldr (fun pt a => (if pt.2 = t then pt.1 else 0) + a) 0

/-- `t` is reached from `s` by jumps of positive rate. -/
inductive Reaches (C : ChainOf Rat σ) : σ → σ → Prop
  | refl (s : σ) : Reaches C s s
  | step {s t u : σ} (pt : Rat × σ) : pt ∈ jumps C s → 0 < pt.1 → pt.2 = t → Reaches C t u → Reaches C s u

/-- `S` holds the states reachable from the initial states, and only those. -/
structure ReachableSet (C : ChainOf Rat σ) (S : List σ) : Prop where
  init : ∀ s ∈ C.init, s ∈ S
  closed : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 < pt.1 → pt.2 ∈ S
  reached : ∀ t ∈ S, ∃ s ∈ C.init, Reaches C s t

/-- Every state of `S` reaches every other. -/
def Irreducible (C : ChainOf Rat σ) (S : List σ) : Prop := ∀ s ∈ S, ∀ t ∈ S, Reaches C s t

/-- `pi` is a stationary distribution of the CTMC on the closed set `S`: `pi Q = 0` as balance. -/
structure Stationary (C : ChainOf Rat σ) (S : List σ) (pi : σ → Rat) : Prop where
  nodup : S.Nodup
  rates : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 ≤ pt.1
  closed : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 < pt.1 → pt.2 ∈ S
  nonneg : ∀ s ∈ S, 0 ≤ pi s
  total : lsum S pi = 1
  balance : ∀ t ∈ S, pi t * exitRate C t = lsum S fun s => pi s * rateTo C s t

/-- The long-run reward rate is `v` over `S`: `S` holds the reachable states, they are irreducible, have a
stationary distribution, and every stationary distribution gives `Σ pi s · r s = v` (it is unique:
`Stationary.unique`). -/
def SteadyRewardOn (C : ChainOf Rat σ) (S : List σ) (r : σ → Rat) (v : Rat) : Prop :=
  ReachableSet C S ∧ Irreducible C S ∧ (∃ pi, Stationary C S pi) ∧
    ∀ pi, Stationary C S pi → lsum S (fun s => pi s * r s) = v

/-- The long-run reward rate is `v`, over the list `S` of the reachable states: `SteadyRewardOn`. -/
def SteadyReward (C : ChainOf Rat σ) (r : σ → Rat) (v : Rat) : Prop :=
  ∃ S : List σ, SteadyRewardOn C S r v

/-- PRISM's `S=? [goal]` is `v`: `SteadyReward` of the indicator of `goal`. -/
def SteadyProb (C : ChainOf Rat σ) (goal : σ → Bool) (v : Rat) : Prop :=
  SteadyReward C (fun s => if goal s then 1 else 0) v

/-! ### Rates -/

theorem rateIn_nonneg {J : List (Rat × σ)} {t : σ} (h : ∀ pt ∈ J, 0 ≤ pt.1) :
    0 ≤ J.foldr (fun pt a => (if pt.2 = t then pt.1 else 0) + a) 0 := by
  induction J with
  | nil => exact Rat.le_refl
  | cons pt J ih =>
    simp only [List.foldr_cons]
    have h1 := h pt (by simp); have h2 := ih fun q hq => h q (by simp [hq])
    split <;> grind

theorem rateIn_pos {J : List (Rat × σ)} {t : σ} (h : ∀ pt ∈ J, 0 ≤ pt.1) {pt : Rat × σ}
    (hpt : pt ∈ J) (hp : 0 < pt.1) (ht : pt.2 = t) :
    0 < J.foldr (fun pt a => (if pt.2 = t then pt.1 else 0) + a) 0 := by
  induction J with
  | nil => simp at hpt
  | cons q J ih =>
    simp only [List.foldr_cons]
    have hJ := rateIn_nonneg (t := t) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hq := h q (by simp)
    rcases List.mem_cons.mp hpt with rfl | hpt
    · simp only [ht, ite_true]; grind
    · have := ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) hpt
      split <;> grind

theorem rateTo_nonneg {C : ChainOf Rat σ} {s t : σ} (h : ∀ pt ∈ jumps C s, 0 ≤ pt.1) : 0 ≤ rateTo C s t :=
  rateIn_nonneg h

theorem rateTo_pos {C : ChainOf Rat σ} {s t : σ} (h : ∀ pt ∈ jumps C s, 0 ≤ pt.1) {pt : Rat × σ}
    (hpt : pt ∈ jumps C s) (hp : 0 < pt.1) (ht : pt.2 = t) : 0 < rateTo C s t :=
  rateIn_pos h hpt hp ht

/-! ### Reaching -/

theorem Reaches.tail {C : ChainOf Rat σ} {s t u : σ} (h : Reaches C s t) (pt : Rat × σ)
    (hpt : pt ∈ jumps C t) (hp : 0 < pt.1) (hu : pt.2 = u) : Reaches C s u := by
  induction h with
  | refl s => exact .step pt hpt hp hu (.refl u)
  | step q hq hp' ht _ ih => exact .step q hq hp' ht (ih hpt)

theorem Reaches.trans {C : ChainOf Rat σ} {s t u : σ} (h1 : Reaches C s t) (h2 : Reaches C t u) :
    Reaches C s u := by
  induction h1 with
  | refl _ => exact h2
  | step q hq hp ht _ ih => exact .step q hq hp ht (ih h2)

/-! ### Uniqueness -/

variable {C : ChainOf Rat σ} {S : List σ}

/-- A nonnegative vector balanced on `S` that vanishes at `t` vanishes at every state of `S` reaching `t`. -/
theorem zero_back {mu : σ → Rat} (rates : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 ≤ pt.1)
    (closed : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 < pt.1 → pt.2 ∈ S) (nonneg : ∀ s ∈ S, 0 ≤ mu s)
    (balance : ∀ t ∈ S, mu t * exitRate C t = lsum S fun s => mu s * rateTo C s t)
    {s t : σ} (h : Reaches C s t) (hs : s ∈ S) (ht : mu t = 0) : mu s = 0 := by
  induction h with
  | refl _ => exact ht
  | @step s t' u pt hpt hp heq _ ih =>
    have ht' : t' ∈ S := heq ▸ closed s hs pt hpt hp
    have h0 := ih ht' ht
    have hb := balance t' ht'
    rw [h0, Rat.zero_mul] at hb
    have hterm := le_lsum (S := S) (f := fun s => mu s * rateTo C s t')
      (fun u hu => Rat.mul_nonneg (nonneg u hu) (rateTo_nonneg (rates u hu))) hs
    have hr := rateTo_pos (rates s hs) hpt hp heq
    have hm := nonneg s hs
    rcases Rat.le_iff_lt_or_eq.mp hm with hlt | heq'
    · have := Rat.mul_pos hlt hr; grind
    · exact heq'.symm

/-- A stationary distribution of an irreducible set is positive at every state. -/
theorem Stationary.pos {pi : σ → Rat} (h : Stationary C S pi) (hirr : Irreducible C S) :
    ∀ t ∈ S, 0 < pi t := by
  intro t ht
  rcases Rat.le_iff_lt_or_eq.mp (h.nonneg t ht) with hlt | heq
  · exact hlt
  · exfalso
    have hz : ∀ s ∈ S, pi s = 0 := fun s hs =>
      zero_back h.rates h.closed h.nonneg h.balance (hirr s hs t ht) hs heq.symm
    have := h.total; rw [lsum_zero hz] at this; grind

/-- An irreducible set has at most one stationary distribution. -/
theorem Stationary.unique {pi pi' : σ → Rat} (h1 : Stationary C S pi) (h2 : Stationary C S pi')
    (hirr : Irreducible C S) : ∀ s ∈ S, pi s = pi' s := by
  have hp1 := h1.pos hirr
  have hp2 := h2.pos hirr
  have hne : S ≠ [] := by intro h; have := h1.total; rw [h, lsum_nil] at this; grind
  obtain ⟨m, hm, hmin⟩ := exists_min (fun s => pi s / pi' s) hne
  have hm2 := hp2 m hm
  have hm1 := hp1 m hm
  -- mu s = pi s · pi' m - pi m · pi' s: at least 0, 0 at m, balanced
  let mu := fun s => pi' m * pi s - pi m * pi' s
  have hmu0 : ∀ s ∈ S, 0 ≤ mu s := by
    intro s hs
    have hs2 := hp2 s hs
    have hle := hmin s hs
    have a : pi m / pi' m * pi' m = pi m := Rat.div_mul_cancel (Rat.ne_of_gt hm2)
    have b : pi s / pi' s * pi' s = pi s := Rat.div_mul_cancel (Rat.ne_of_gt hs2)
    have c := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.mul_pos hm2 hs2))
    show 0 ≤ pi' m * pi s - pi m * pi' s
    have e1 : pi m / pi' m * (pi' m * pi' s) = pi m * pi' s := by
      rw [← Rat.mul_assoc, a]
    have e2 : pi s / pi' s * (pi' m * pi' s) = pi' m * pi s := by
      rw [Rat.mul_comm (pi' m), ← Rat.mul_assoc, b, Rat.mul_comm]
    rw [e1, e2] at c; grind
  have hbal : ∀ t ∈ S, mu t * exitRate C t = lsum S fun s => mu s * rateTo C s t := by
    intro t ht
    have e : (fun s => mu s * rateTo C s t) =
        fun s => pi' m * (pi s * rateTo C s t) - pi m * (pi' s * rateTo C s t) := by
      funext s; simp only [mu]; grind
    rw [e, lsum_lin, ← h1.balance t ht, ← h2.balance t ht]
    simp only [mu]; grind
  have hz : ∀ s ∈ S, mu s = 0 := fun s hs =>
    zero_back h1.rates h1.closed hmu0 hbal (hirr s hs m hm) hs (by simp only [mu]; grind)
  -- summing: pi' m = pi m
  have hsum : lsum S mu = pi' m * lsum S pi - pi m * lsum S pi' := lsum_lin S _ _ pi pi'
  rw [lsum_zero hz, h1.total, h2.total] at hsum
  have heq : pi' m = pi m := by grind
  intro s hs
  have := hz s hs
  simp only [mu] at this
  rw [heq] at this
  have h3 : pi m * (pi s - pi' s) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with h | h
  · grind
  · grind

/-! ### Checking a stationary distribution -/

/-- A value from a table, `d` when absent. -/
def tget {β : Type} (L : List (σ × β)) (d : β) (t : σ) : β :=
  match L with
  | [] => d
  | (u, w) :: L => if u = t then w else tget L d t

/-- The table with `v` added to `t`'s entry. -/
def addAt (t : σ) (v : Rat) : List (σ × Rat) → List (σ × Rat)
  | [] => [(t, v)]
  | (u, w) :: L => if u = t then (u, w + v) :: L else (u, w) :: addAt t v L

theorem tget_addAt (t : σ) (v : Rat) (u : σ) :
    ∀ L, tget (addAt t v L) 0 u = tget L 0 u + if t = u then v else 0
  | [] => by simp only [addAt, tget]; split <;> grind
  | (w, x) :: L => by
    simp only [addAt]
    by_cases hw : w = t
    · subst hw; simp only [ite_true, tget]; split <;> grind
    · simp only [hw, ite_false, tget]; rw [tget_addAt t v u L]; split <;> grind

/-- Each jump of `s` adds `pi s` times its rate to its target's inflow. -/
def inflowFrom (pi : σ → Rat) (s : σ) (J : List (Rat × σ)) (acc : List (σ × Rat)) : List (σ × Rat) :=
  J.foldr (fun pt acc => addAt pt.2 (pi s * pt.1) acc) acc

/-- Every state's inflow, `Σ_s pi s · rateTo C s t`, as a table. -/
def inflow (C : ChainOf Rat σ) (pi : σ → Rat) : List σ → List (σ × Rat)
  | [] => []
  | s :: S => inflowFrom pi s (jumps C s) (inflow C pi S)

theorem tget_inflowFrom (pi : σ → Rat) (s t : σ) (acc : List (σ × Rat)) :
    ∀ J : List (Rat × σ), tget (inflowFrom pi s J acc) 0 t =
      tget acc 0 t + pi s * J.foldr (fun pt a => (if pt.2 = t then pt.1 else 0) + a) 0
  | [] => by simp only [inflowFrom, List.foldr_nil]; grind
  | pt :: J => by
    have ih := tget_inflowFrom pi s t acc J
    simp only [inflowFrom, List.foldr_cons] at ih ⊢
    rw [tget_addAt, ih]; split <;> grind

theorem tget_inflow (C : ChainOf Rat σ) (pi : σ → Rat) (t : σ) :
    ∀ S : List σ, tget (inflow C pi S) 0 t = lsum S fun s => pi s * rateTo C s t
  | [] => rfl
  | s :: S => by
    simp only [inflow, lsum_cons]
    rw [tget_inflowFrom, tget_inflow C pi t S, rateTo]; grind

/-- No state twice. -/
def nodupB : List σ → Bool
  | [] => true
  | s :: S => !S.contains s && nodupB S

theorem nodup_of_nodupB : ∀ {S : List σ}, nodupB S = true → S.Nodup
  | [], _ => List.nodup_nil
  | s :: S, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_nodupB h.2⟩
    have := List.contains_iff_mem.mpr hm
    rw [h.1] at this; exact Bool.false_ne_true this

/-- The rates of `S` at least 0, and its jumps of positive rate staying in `S`. -/
def checkJumps (C : ChainOf Rat σ) (S : List σ) : Bool :=
  S.all fun s => (jumps C s).all fun pt => decide (0 ≤ pt.1) && (decide (pt.1 ≤ 0) || S.contains pt.2)

theorem of_checkJumps {S : List σ} (h : checkJumps C S = true) :
    (∀ s ∈ S, ∀ pt ∈ jumps C s, 0 ≤ pt.1) ∧ (∀ s ∈ S, ∀ pt ∈ jumps C s, 0 < pt.1 → pt.2 ∈ S) := by
  simp only [checkJumps, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem] at h
  refine ⟨fun s hs pt hpt => (h s hs pt hpt).1, fun s hs pt hpt hp => ?_⟩
  rcases (h s hs pt hpt).2 with h' | h'
  · exact absurd h' (Rat.not_le.mpr hp)
  · exact h'

/-- Balance at every state of `S`, given the inflow table `fl`. -/
def checkBalance (C : ChainOf Rat σ) (S : List σ) (pi : σ → Rat) (fl : List (σ × Rat)) : Bool :=
  S.all fun t => decide (pi t * exitRate C t = tget fl 0 t)

/-- A stationary distribution over the finite list `S`, decided: the kernel evaluates it. -/
def checkStationary (C : ChainOf Rat σ) (S : List σ) (pi : σ → Rat) : Bool :=
  nodupB S && checkJumps C S && S.all (fun s => decide (0 ≤ pi s)) && decide (lsum S pi = 1) &&
    checkBalance C S pi (inflow C pi S)

theorem stationary_of_check {pi : σ → Rat} (h : checkStationary C S pi = true) : Stationary C S pi := by
  simp only [checkStationary, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hj⟩, hp⟩, ht⟩, hb⟩ := h
  have hj' := of_checkJumps hj
  refine ⟨nodup_of_nodupB hn, hj'.1, hj'.2, hp, ht, fun t htS => ?_⟩
  simp only [checkBalance, List.all_eq_true, decide_eq_true_eq] at hb
  rw [hb t htS, tget_inflow]

/-! ### Checking irreducibility -/

/-- From each state of `S` other than `s0`, a jump of positive rate to a state of lower rank. -/
def checkToward (C : ChainOf Rat σ) (S : List σ) (s0 : σ) (rank : σ → Nat) : Bool :=
  S.all fun s => decide (s = s0) || (jumps C s).any fun pt => decide (0 < pt.1) && decide (rank pt.2 < rank s)

theorem reaches_of_checkToward {s0 : σ} {rank : σ → Nat}
    (closed : ∀ s ∈ S, ∀ pt ∈ jumps C s, 0 < pt.1 → pt.2 ∈ S) (h : checkToward C S s0 rank = true) :
    ∀ s ∈ S, Reaches C s s0 := by
  simp only [checkToward, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  intro s
  induction hr : rank s using Nat.strongRecOn generalizing s with
  | _ r ih =>
    intro hs
    rcases h s hs with rfl | ⟨pt, hpt, hp, hlt⟩
    · exact .refl _
    · exact .step pt hpt hp rfl (ih (rank pt.2) (hr ▸ hlt) pt.2 rfl (closed s hs pt hpt hp))

/-- Each state of `S` other than `s0` has a parent in `S` of lower depth with a jump of positive rate to it. -/
def checkFrom (C : ChainOf Rat σ) (S : List σ) (s0 : σ) (parent : σ → σ) (depth : σ → Nat) : Bool :=
  S.all fun t => decide (t = s0) || (S.contains (parent t) && decide (depth (parent t) < depth t) &&
    (jumps C (parent t)).any fun pt => decide (0 < pt.1) && decide (pt.2 = t))

theorem reaches_of_checkFrom {s0 : σ} {parent : σ → σ} {depth : σ → Nat}
    (h : checkFrom C S s0 parent depth = true) : ∀ t ∈ S, Reaches C s0 t := by
  simp only [checkFrom, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, List.contains_iff_mem] at h
  intro t
  induction hd : depth t using Nat.strongRecOn generalizing t with
  | _ d ih =>
    intro ht
    rcases h t ht with rfl | ⟨⟨hpS, hlt⟩, pt, hpt, hp, heq⟩
    · exact .refl _
    · exact (ih (depth (parent t)) (hd ▸ hlt) (parent t) rfl hpS).tail pt hpt hp heq

/-- A steady-state certificate: `pi` stationary on `S`, the initial states in `S`, `s0` one of them that
every state reaches (by `rank`) and reaches every state (by `parent`, `depth`), and the value `v`. -/
def checkSteady (C : ChainOf Rat σ) (S : List σ) (pi : σ → Rat) (s0 : σ) (rank : σ → Nat)
    (parent : σ → σ) (depth : σ → Nat) (r : σ → Rat) (v : Rat) : Bool :=
  checkStationary C S pi && C.init.contains s0 && C.init.all (S.contains ·) &&
    checkToward C S s0 rank && checkFrom C S s0 parent depth && decide (lsum S (fun s => pi s * r s) = v)

theorem steadyRewardOn_of_check {pi : σ → Rat} {s0 : σ} {rank : σ → Nat} {parent : σ → σ}
    {depth : σ → Nat} {r : σ → Rat} {v : Rat}
    (h : checkSteady C S pi s0 rank parent depth r v = true) : SteadyRewardOn C S r v := by
  simp only [checkSteady, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hst, h0⟩, hinit⟩, hto⟩, hfr⟩, hv⟩ := h
  have st := stationary_of_check hst
  have hs0 : s0 ∈ S := hinit s0 h0
  have to := reaches_of_checkToward st.closed hto
  have fr := reaches_of_checkFrom hfr
  have hirr : Irreducible C S := fun s hs t ht => (to s hs).trans (fr t ht)
  refine ⟨⟨hinit, st.closed, fun t ht => ⟨s0, h0, fr t ht⟩⟩, hirr, ⟨pi, st⟩, fun pi' st' => ?_⟩
  rw [← hv]
  exact lsum_congr fun s hs => by rw [st.unique st' hirr s hs]

/-- `checkSteady` proves the long-run reward. -/
theorem steadyReward_of_check {pi : σ → Rat} {s0 : σ} {rank : σ → Nat} {parent : σ → σ}
    {depth : σ → Nat} {r : σ → Rat} {v : Rat}
    (h : checkSteady C S pi s0 rank parent depth r v = true) : SteadyReward C r v :=
  ⟨S, steadyRewardOn_of_check h⟩

/-! ### Untimed reachability and rewards from a checked certificate -/

/-- `checkReachAt` run on the embedded chain proves `P=? [F goal]` of the CTMC at `s0`. -/
theorem ctmcReachProb_of_check {goal : σ → Bool} {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkReachAt (embedded C) goal S x rank q s0 v = true) : CtmcReachProb C goal s0 v :=
  reachProb_of_check h

/-- `checkReachAt` run on the embedded chain with the states satisfying neither `a` nor `b` absorbing
proves `P=? [a U b]` of the CTMC at `s0`. -/
theorem ctmcUntilProb_of_check {a b : σ → Bool} {x : σ → Rat} {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat}
    (h : checkReachAt (embedded (absorb C fun t => !a t && !b t)) b S x rank q s0 v = true) :
    CtmcUntilProb C a b s0 v :=
  reachProb_of_check h

/-- `checkReward` with `s0` covered and of value `v`, decided together. -/
def checkRewardAt (D : ChainOf Rat σ) (goal : σ → Bool) (rew : σ → Rat) (S : List σ) (y : σ → Rat) (B : Rat)
    (rank : σ → Nat) (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  checkReward D goal rew S y B rank q && S.contains s0 && decide (y s0 = v)

/-- `checkRewardAt` proves the expected reward of a DTMC at `s0`. -/
theorem expReward_of_check {D : ChainOf Rat σ} {goal : σ → Bool} {rew : σ → Rat} {y : σ → Rat} {B : Rat}
    {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat} (h : checkRewardAt D goal rew S y B rank q s0 v = true) :
    ExpReward D goal rew s0 v := by
  simp only [checkRewardAt, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hm⟩, hv⟩ := h
  have := (RewardCert.ofCheck hc).expReward (s := s0) hm
  rwa [hv] at this

/-- `checkRewardAt` run on the embedded chain, with the reward `r t / exitRate C t` per visit, proves
`R=? [F goal]` of the CTMC at `s0`. -/
theorem ctmcExpReward_of_check {goal : σ → Bool} {r : σ → Rat} {y : σ → Rat} {B : Rat} {rank : σ → Nat}
    {q : Rat} {s0 : σ} {v : Rat}
    (h : checkRewardAt (embedded C) goal (fun t => r t / exitRate C t) S y B rank q s0 v = true) :
    CtmcExpReward C goal r s0 v :=
  expReward_of_check h

/-! ### Finding a certificate

These only propose: what they find is accepted only if a checker accepts it. -/

/-- The stationary distribution over `S`, solved exactly: balance at every state but the last, and
`Σ pi = 1`; `none` if singular. -/
def solveStationary (C : ChainOf Rat σ) (S : List σ) : Option (List (σ × Rat)) :=
  let n := S.length
  let idx := fun (t : σ) => S.idxOf t
  -- row t: Σ_s pi s · rate(s, t) - pi t · exit t = 0, built from each s's jumps (columns are s)
  let zero := (List.range n).map fun _ => (List.range (n + 1)).map fun _ => (0 : Rat)
  let rows := S.foldl (fun (rows : List (List Rat)) s =>
    let j := idx s
    let rows := (jumps C s).foldl (fun rows pt =>
      rows.modify (idx pt.2) fun row => row.modify j (· + pt.1)) rows
    rows.modify j fun row => row.modify j (· - exitRate C s)) zero
  let rows := (rows.take (n - 1)) ++ [(List.range n).map (fun _ => (1 : Rat)) ++ [1]]
  (gauss rows).map fun z => S.zip z

/-- One breadth-first level: each new state with its parent and depth. -/
def treeLevel (C : ChainOf Rat σ) (d : Nat) (seen : List (σ × σ × Nat)) (frontier : List σ) :
    List (σ × σ × Nat) × List σ :=
  frontier.foldl (fun acc s => (jumps C s).foldl (fun (acc : List (σ × σ × Nat) × List σ) pt =>
    if decide (0 < pt.1) && !(acc.1.any fun e => decide (e.1 = pt.2)) then
      (acc.1 ++ [(pt.2, s, d + 1)], acc.2 ++ [pt.2]) else acc) acc) (seen, [])

/-- Breadth-first levels from `frontier`, at most `fuel` of them. -/
def treeFrom (C : ChainOf Rat σ) : Nat → Nat → List (σ × σ × Nat) → List σ → List (σ × σ × Nat)
  | 0, _, seen, _ => seen
  | _, _, seen, [] => seen
  | fuel + 1, d, seen, frontier =>
    let (seen, next) := treeLevel C d seen frontier
    treeFrom C fuel (d + 1) seen next

/-- A breadth-first spanning tree from `s0`: each state reached, its parent and its depth. -/
def spanningTree (C : ChainOf Rat σ) (s0 : σ) (fuel : Nat := 1000000) : List (σ × σ × Nat) :=
  treeFrom C fuel 0 [(s0, s0, 0)] [s0]

end

end LeanFM.Probabilistic.Exact
