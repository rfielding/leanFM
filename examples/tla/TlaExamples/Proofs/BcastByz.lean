import TlaExamples.BcastByz
import LeanFM.InductiveTactic

/-! # bcastByz: Byzantine reliable broadcast keeps its fault model, and without a broadcast nobody accepts

The two TLC configs fix N = 4, T = 1, F = 1 (`Spec`) and N = 10, T = 3, F = 2 (`SpecNoBcast`). Here
`TypeOK` and `FCConstraints` are proved for both specifications, and `Unforg` for `SpecNoBcast`, for
every N, T and F the specification's ASSUME allows (`N > 3T`, `T ≥ F`), with N ≤ 16 because the
transliteration's `card` counts 16 bits.

The specification's own TLAPS proof (in bcastByz.tla) uses the same invariants, and so does this one:

* `FCConstraints` is about `corr` and `faulty`, which no step changes, so it is the initial states'
  fact, kept; its arithmetic is that the correct and the faulty split the `N` processes
  (`card_xor`: `|faulty| + |corr| = N`).
* `TypeOK` needs one strengthening beyond its own conjuncts, which it already states: every
  received set is inside `sent ∪ faulty`. It is inductive because `sent` only grows.
* `Unforg` under `InitNoBcast` is TLAPS's `IndInv_Unforg_NoBcast`: nothing has been sent, every
  process is still in V0, nothing has been received. A correct process leaves V0 only on `N - 2T`
  echoes, and with nothing sent the only echoes it can receive are the `F` faulty ones, fewer than
  `N - 2T`. So the no-broadcast instance never leaves its initial states (TLC's 45 states are the
  45 ways to choose the 2 faulty of 10).

The proof is by hand: bit masks are sets, and `sub_iff` turns `a &&& b = a` (subset) into a
statement about each bit, which `Nat.testBit_*` lemmas decide. -/

namespace TlaExamples.Proofs.BcastByz
open LeanFM.Inductive TlaExamples.BcastByz

/-- `a ⊆ b` as bit masks, bit by bit. -/
theorem sub_iff {a b : Nat} : a &&& b = a ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  constructor
  · intro h i hi
    rw [← h, Nat.testBit_and] at hi
    simp at hi; exact hi.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

/-- A subset has no more members. -/
theorem card_mono {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = true) : card x ≤ card y :=
  List.countP_mono_left fun i _ hi => h i hi

/-- Removing a subset `c` from `m` leaves `|m| - |c|` members (counted over any list of bit positions). -/
theorem countP_xor (l : List Nat) (m c : Nat) (h : ∀ i, c.testBit i = true → m.testBit i = true) :
    l.countP (fun i => (m ^^^ c).testBit i) + l.countP (fun i => c.testBit i) =
      l.countP (fun i => m.testBit i) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.countP_cons, Nat.testBit_xor]
    have := h i
    cases hc : c.testBit i <;> cases hm : m.testBit i <;> simp_all <;> omega

/-- `|m \ c| + |c| = |m|` for `c ⊆ m`. -/
theorem card_xor (m c : Nat) (h : ∀ i, c.testBit i = true → m.testBit i = true) :
    card (m ^^^ c) + card c = card m := countP_xor _ m c h

/-- Of `0 … k-1`, `min N k` are below `N`. -/
theorem countP_lt (N k : Nat) : (List.range k).countP (fun i => decide (i < N)) = min N k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases hk : k < N <;> simp [hk] <;> omega

/-- The set of all `N` processes has `N` members (the model's `card` counts 16 bits). -/
theorem card_mask (N : Nat) (hN : N ≤ 16) : card (2 ^ N - 1) = N := by
  unfold card
  simp only [Nat.testBit_two_pow_sub_one]
  rw [countP_lt]; omega

/-- `subsets mask n` holds exactly the subsets of `mask` below `2^n`. -/
theorem mem_subsets {x mask n : Nat} : x ∈ subsets mask n ↔ x < 2 ^ n ∧ x &&& mask = x := by
  simp [subsets]

/-- `pcs k` holds lists of `k` values each 0 or 1 (V0 or V1). -/
theorem mem_pcs : ∀ k l, l ∈ pcs k → l.length = k ∧ ∀ x ∈ l, x ≤ 1 := by
  intro k
  induction k with
  | zero => simp [pcs]
  | succ k ih =>
    intro l h
    simp only [pcs, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨l', hl', x, hx, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih l' hl'
    refine ⟨by simp [h1], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · exact h2 y hy

/-- A property of every member, and of the default 0, holds of `l[i]!`. -/
theorem getElem!_of_all {l : List Nat} (P : Nat → Prop) (h : ∀ x ∈ l, P x) (h0 : P 0) (i : Nat) : P l[i]! := by
  rw [List.getElem!_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact h0
  | some x => exact h x (List.mem_of_getElem? hi)

/-- A property of every member holds after `set` with a value that has it. -/
theorem all_set {l : List Nat} (P : Nat → Prop) (h : ∀ x ∈ l, P x) (i v : Nat) (hv : P v) : ∀ x ∈ l.set i v, P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

/-- What a step of `self` can do: corr and faulty unchanged, `self`'s received set grown by a subset
`new` of the sent and faulty echoes, its pc set to 2 or 3, its own echo perhaps sent; and, from pc 0,
only when it has received at least `N - 2T` echoes. -/
theorem step_cases {N T self : Nat} {s t : St} (h : t ∈ step N T self s) :
    ∃ new, new < 2 ^ N ∧ new &&& (s.sent ||| s.faulty) = new ∧
      t.corr = s.corr ∧ t.faulty = s.faulty ∧
      t.rcvd = s.rcvd.set (self - 1) (s.rcvd[self - 1]! ||| new) ∧
      (t.pc = s.pc.set (self - 1) 2 ∨ t.pc = s.pc.set (self - 1) 3) ∧
      (t.sent = s.sent ∨ t.sent = s.sent ||| bit self) ∧
      (s.pc[self - 1]! = 0 → N - 2 * T ≤ card (s.rcvd[self - 1]! ||| new)) := by
  unfold step at h
  split at h
  · simp at h
  · simp only [List.mem_flatMap, mem_subsets, List.mem_append] at h
    obtain ⟨new, ⟨hlt, hsub⟩, h⟩ := h
    refine ⟨new, hlt, hsub, ?_⟩
    rcases h with ((h | h) | h) | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h <;>
      subst h <;> simp_all <;> omega

/-- The fault model: the correct processes are `N - F` of the `N`, and the faulty are the rest. -/
def FC (N F : Nat) (s : St) : Prop :=
  s.corr < 2 ^ N ∧ s.corr &&& (2 ^ N - 1) = s.corr ∧ s.faulty = (2 ^ N - 1) ^^^ s.corr ∧ card s.corr = N - F

/-- TypeOK, with the received echoes each a subset of those sent or faulty. -/
def Ty (N : Nat) (s : St) : Prop :=
  (∀ x ∈ s.pc, x ≤ 3) ∧ s.sent < 2 ^ N ∧ ∀ r ∈ s.rcvd, r &&& (s.sent ||| s.faulty) = r

/-- A process's bit is below `2^N`. -/
theorem bit_lt {N self : Nat} (h1 : 1 ≤ self) (h2 : self < 1 + N) : bit self < 2 ^ N := by
  unfold bit; exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- `Inv` holds initially. -/
theorem init_fc (N T F : Nat) (nb : Bool) : ∀ s ∈ (spec N T F nb).init, FC N F s ∧ Ty N s ∧
    (nb = true → s.sent = 0 ∧ s.pc = List.replicate N 0 ∧ s.rcvd = List.replicate N 0) := by
  intro s hs
  simp only [spec, List.mem_flatMap, List.mem_filter, mem_subsets, decide_eq_true_eq, List.mem_map] at hs
  obtain ⟨corr, ⟨⟨hlt, hsub⟩, hc⟩, pc, hpc, rfl⟩ := hs
  refine ⟨⟨hlt, hsub, rfl, hc⟩, ⟨?_, by simp; exact Nat.two_pow_pos _, ?_⟩, ?_⟩
  · cases nb
    · exact fun x hx => Nat.le_trans ((mem_pcs N pc (by simpa using hpc)).2 x hx) (by decide)
    · simp at hpc; subst hpc; intro x hx; simp [List.mem_replicate] at hx; omega
  · intro r hr; simp [List.mem_replicate] at hr; rw [hr.2]; simp
  · intro hnb; subst hnb; simp at hpc; exact ⟨rfl, hpc, rfl⟩

/-- A step keeps the type and leaves the fault model alone: `sent` only grows, so what was received
stays inside what was sent or faulty. -/
theorem step_ty (N T : Nat) (self : Nat) (h1 : 1 ≤ self) (h2 : self < 1 + N) (s t : St)
    (hs : Ty N s) (ht : t ∈ step N T self s) : Ty N t ∧ t.corr = s.corr ∧ t.faulty = s.faulty := by
  obtain ⟨hpc, hsent, hrcvd⟩ := hs
  obtain ⟨new, _, hnew, hc, hf, hr, hp, hsn⟩ := step_cases ht
  refine ⟨⟨?_, ?_, ?_⟩, hc, hf⟩
  · rcases hp with hp | hp <;> rw [hp] <;> exact all_set _ hpc _ _ (by decide)
  · rcases hsn with hsn | hsn <;> rw [hsn]
    · exact hsent
    · exact Nat.or_lt_two_pow hsent (bit_lt h1 h2)
  · -- what s received stays inside what t has sent, and the new echoes were sent or faulty
    have grow : ∀ i, (s.sent ||| s.faulty).testBit i = true → (t.sent ||| t.faulty).testBit i = true := by
      intro i hi
      rcases hsn with hsn | hsn <;> simp_all [Nat.testBit_or]
      rcases hi with hi | hi <;> simp [hi]
    rw [hr]
    apply all_set (fun r => r &&& (t.sent ||| t.faulty) = r)
    · intro r hr'
      exact sub_iff.mpr fun i hi => grow i (sub_iff.mp (hrcvd r hr') i hi)
    · rw [sub_iff]; intro i hi
      rw [Nat.testBit_or] at hi
      simp only [Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · have := getElem!_of_all (fun r => r &&& (s.sent ||| s.faulty) = r) hrcvd (by simp) (self - 1)
        exact grow i (sub_iff.mp this i hi)
      · exact grow i (sub_iff.mp hnew i hi)

/-- The invariant for both specifications: the fault model, the type, and, with no broadcast, that
nothing has happened at all (the noBcast instance never leaves its initial states). -/
def Inv (N F : Nat) (nb : Bool) (s : St) : Prop :=
  FC N F s ∧ Ty N s ∧ (nb = true → s.sent = 0 ∧ s.pc = List.replicate N 0 ∧ s.rcvd = List.replicate N 0)

/-- Every index of a list of zeros reads 0. -/
theorem replicate_get (N i : Nat) : (List.replicate N 0)[i]! = 0 :=
  getElem!_of_all (· = 0) (fun _ hx => (List.mem_replicate.mp hx).2) rfl i

/-- Each step keeps `Inv`. With no broadcast no correct process can move: from V0 it needs
`N - 2T` echoes, and with nothing sent the only echoes are the `F < N - 2T` faulty ones. -/
theorem inv_step (N T F : Nat) (nb : Bool) (hN : N ≤ 16) (hFT : F ≤ T) (hT : 3 * T < N) :
    ∀ a ∈ (spec N T F nb).actions, ∀ s, Inv N F nb s → ∀ t ∈ a.2 s, Inv N F nb t := by
  intro a ha s ⟨hfc, hty, hnb⟩ t ht
  simp only [spec, List.mem_append, List.mem_map, List.mem_range', List.mem_singleton] at ha
  rcases ha with ⟨p, ⟨i, hi, rfl⟩, rfl⟩ | rfl
  · simp only [Nat.one_mul] at ht
    obtain ⟨hty', hc, hf⟩ := step_ty N T (1 + i) (by omega) (by omega) s t hty ht
    obtain ⟨h1, h2, h3, h4⟩ := hfc
    refine ⟨⟨hc ▸ h1, hc ▸ h2, by rw [hc, hf]; exact h3, hc ▸ h4⟩, hty', ?_⟩
    intro hb
    obtain ⟨hs0, hp0, hr0⟩ := hnb hb
    exfalso
    obtain ⟨new, _, hnew, _, _, _, _, _, hguard⟩ := step_cases ht
    have hg := hguard (by rw [hp0]; exact replicate_get _ _)
    rw [hr0, replicate_get, Nat.zero_or] at hg
    rw [hs0, Nat.zero_or] at hnew
    have hle := card_mono (sub_iff.mp hnew)
    have hx := card_xor (2 ^ N - 1) s.corr (sub_iff.mp h2)
    rw [card_mask N hN, ← h3, h4] at hx
    omega
  · simp only [List.mem_singleton] at ht; subst ht; exact ⟨hfc, hty, hnb⟩

/-- `Inv` in every reachable state, under the specification's ASSUME. -/
theorem invariant_all (N T F : Nat) (nb : Bool) (hN : N ≤ 16) (hFT : F ≤ T) (hT : 3 * T < N) :
    ∀ s, (spec N T F nb).toSpec.Reachable s → Inv N F nb s :=
  LeanFM.Inductive.invariant _ _ (init_fc N T F nb) (inv_step N T F nb hN hFT hT)

/-- `TypeOK`, `FCConstraints` and, with no broadcast, `Unforg`, from `Inv`. -/
theorem props (N T F : Nat) (nb : Bool) (hN : N ≤ 16) (hFT : F ≤ T) (s : St) (h : Inv N F nb s) :
    typeOK N s = true ∧ fcConstraints N T s = true ∧ (nb = true → unforg N s = true) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨hpc, hsent, hrcvd⟩, hnb⟩ := h
  have hm : 2 ^ N - 1 < 2 ^ N := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hx := card_xor (2 ^ N - 1) s.corr (sub_iff.mp h2)
  rw [card_mask N hN, ← h3, h4] at hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [typeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hpc, h1⟩, h3 ▸ Nat.xor_lt_two_pow hm h1⟩, hsent⟩, fun r hr => hrcvd r hr⟩
  · simp only [fcConstraints, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    refine ⟨⟨⟨?_, h3⟩, by omega⟩, by omega⟩
    rw [h3]; apply Nat.eq_of_testBit_eq; intro i
    have := sub_iff.mp h2 i
    simp only [Nat.testBit_or, Nat.testBit_xor]
    cases hc : s.corr.testBit i <;> simp_all
  · intro hb
    obtain ⟨_, hp0, _⟩ := hnb hb
    simp only [unforg, hp0, replicate_get, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    intro x _; right; decide
/-- bcastByz.cfg (N = 4, T = 1, F = 1, `Spec`) and bcastByzNoBcast.cfg (N = 10, T = 3, F = 2,
`SpecNoBcast`) generalized: `TypeOK` and `FCConstraints` for every N ≤ 16, T and F with `3T < N` and
`F ≤ T`, and `Unforg` when no process broadcasts first (`nb`). -/
theorem invariants_hold (N T F : Nat) (nb : Bool) (hN : N ≤ 16) (hFT : F ≤ T) (hT : 3 * T < N) :
    ∀ s, (spec N T F nb).toSpec.Reachable s →
      typeOK N s = true ∧ fcConstraints N T s = true ∧ (nb = true → unforg N s = true) :=
  fun s hs => props N T F nb hN hFT s (invariant_all N T F nb hN hFT hT s hs)

/-- bcastByz.cfg: `TypeOK` and `FCConstraints`. -/
theorem bcastByz_invariants : ∀ s, (spec 4 1 1 false).toSpec.Reachable s →
    typeOK 4 s = true ∧ fcConstraints 4 1 s = true := fun s hs =>
  let h := invariants_hold 4 1 1 false (by decide) (by decide) (by decide) s hs; ⟨h.1, h.2.1⟩

/-- bcastByzNoBcast.cfg: `TypeOK`, `FCConstraints` and `Unforg`. -/
theorem bcastByzNoBcast_invariants : ∀ s, (spec 10 3 2 true).toSpec.Reachable s →
    typeOK 10 s = true ∧ fcConstraints 10 3 s = true ∧ unforg 10 s = true := fun s hs =>
  let h := invariants_hold 10 3 2 true (by decide) (by decide) (by decide) s hs; ⟨h.1, h.2.1, h.2.2 rfl⟩

/-- info: 'TlaExamples.Proofs.BcastByz.invariants_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms invariants_hold

end TlaExamples.Proofs.BcastByz
