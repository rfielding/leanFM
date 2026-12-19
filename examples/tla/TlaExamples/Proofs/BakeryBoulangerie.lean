import TlaExamples.BakeryBoulangerie
import LeanFM.Inductive

/-! # Bakery: mutual exclusion for every number of processes

MCBakery.cfg checks `MutualExclusion`, `TypeOK` and `Inv` for 2 processes with `Nat` as 0..2 (655,200
states, every state satisfying `Inv` initial). Here all three hold for every number of processes `N`
and every bound `maxNat`, the TLAPS proof of Bakery.tla carried out in Lean.

`MutualExclusion` is not inductive. The strengthening is Bakery.tla's own `IInv`, which says, for each
process `i`, what its label tells about it, and when `i` is "before" `j` (`Bef`): `i` holds a number,
and `j` either has none yet, or is still choosing with `i`'s number at most its running maximum (or
`i` not yet looked at), or holds a larger number (by `(num, id)`). A process waiting at `w1`/`w2` is
before every process it has already checked, and one in the critical section is before every other,
which no two can be at once (`mutex_of_inv`). Together with `TypeOK`'s bounds this is inductive
(`Inv`). The heart is the wait at `w2` (`step6`): `p` passes `n` only when `n` has no number or a
larger one; then `p` is before `n`, because a `n` still choosing has seen `p`'s number, and an `n`
with a smaller number would itself be before `p`, which `p`'s larger number rules out.

Each step of process `p` changes only `p`'s variables (`upd`); `frame` says once what that leaves of
the invariant for the other processes, so each label's step (`step0` … `step8`) proves only what it
does at `p` and how it changes "before `p`", each obligation closed by `grind` with the bit-mask
facts (`mem_xor`, `mem_allBut`, `mem_without`). The sets `unchecked` are bit masks; `mem_eq` reads a
member as a bit. Boulanger.tla (`boulanger`) is transliterated but has no compared model, and is not
proved here. -/

namespace TlaExamples.Proofs.BakeryBoulangerie
open LeanFM.Inductive TlaExamples.BakeryBoulangerie

theorem mem_eq (p m : Nat) : mem p m = m.testBit (p - 1) := by
  unfold mem bit
  by_cases h : m.testBit (p - 1) = true
  · simp only [h, decide_eq_true_eq]
    intro h0
    have := congrArg (fun x => x.testBit (p - 1)) h0
    simp [Nat.testBit_and, h] at this
  · simp only [Bool.not_eq_true] at h
    simp only [h, decide_eq_false_iff_not, Classical.not_not]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : p - 1 = i
    · subst hi; simp [h]
    · simp [hi]

theorem mem_xor (j i u : Nat) (hj : 1 ≤ j) (hi : 1 ≤ i) :
    mem j (u ^^^ bit i) = if j = i then !mem j u else mem j u := by
  simp only [mem_eq, bit, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : j = i
  · subst h; simp
  · have : ¬ (i - 1 = j - 1) := by omega
    simp [this, h]

theorem mem_zero (j : Nat) : mem j 0 = false := by simp [mem_eq]

theorem mem_allBut (j N self : Nat) (hj : 1 ≤ j) (hs : 1 ≤ self) (hsN : self ≤ N) :
    mem j (allBut N self) = (decide (j ≤ N) && j != self) := by
  simp only [allBut, mem_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, bit, Nat.testBit_two_pow]
  by_cases h : j = self
  · subst h; simp; omega
  · have : ¬ (self - 1 = j - 1) := by omega
    have h2 : (j - 1 < N) ↔ j ≤ N := by omega
    simp [this, h, h2]

theorem mem_without (j m p : Nat) (hj : 1 ≤ j) (hp : 1 ≤ p) : mem j (without m p) = (mem j m && j != p) := by
  unfold without
  split
  · rename_i h
    rw [mem_xor j p m hj hp]
    by_cases hjp : j = p
    · subst hjp; simp [h]
    · simp [hjp]
  · rename_i h
    by_cases hjp : j = p
    · subst hjp; simp at h; simp [h]
    · simp [hjp]

theorem get_st {α} [Inhabited α] (l : List α) (p i : Nat) (v : α) (hi : 1 ≤ i) (hp : 1 ≤ p) (hl : p ≤ l.length) :
    (st l p v)[i - 1]! = if i = p then v else l[i - 1]! := by
  unfold st
  simp only [getElem!_def, List.getElem?_set]
  by_cases h : i = p
  · subst h
    have : i - 1 < l.length := by omega
    simp [this]
  · have : ¬ (p - 1 = i - 1) := by omega
    simp [this, h]

theorem st_self {α} [Inhabited α] (l : List α) (p : Nat) (hp : 1 ≤ p) (hl : p ≤ l.length) :
    st l p l[p - 1]! = l := by
  unfold st
  have : p - 1 < l.length := by omega
  simp [getElem!_pos l (p - 1) this]

/-- `(a, i) ≪ (b, j)`. -/
def Prec (a i b j : Nat) : Prop := a < b ∨ (a = b ∧ i < j)

/-- `before(i, j)` from i's number and j's variables. -/
def BefV (ni i pj uj mj nj j : Nat) : Prop :=
  0 < ni ∧ (pj = 0 ∨ pj = 1 ∨ pj = 8 ∨ (pj = 2 ∧ (mem i uj = true ∨ ni ≤ mj)) ∨ (pj = 3 ∧ ni ≤ mj) ∨
    ((pj = 4 ∨ pj = 5 ∨ pj = 6) ∧ Prec ni i nj j ∧ ((pj = 5 ∨ pj = 6) → mem i uj = true)))

def Bef (s : St) (i j : Nat) : Prop :=
  BefV (g s.num i) i (g s.pc j) (g s.unchecked j) (g s.max j) (g s.num j) j

theorem before_iff (s : St) (i j : Nat) : before false s i j = true ↔ Bef s i j := by
  simp only [before, Bef, BefV, Prec, prec]
  generalize g s.pc j = pj, g s.num i = ni, g s.num j = nj, g s.max j = mj, mem i (g s.unchecked j) = m
  simp
  grind

/-- Process `i` of `1..N`. -/
def P (N i : Nat) : Prop := 1 ≤ i ∧ i ≤ N

structure Inv (N M : Nat) (s : St) : Prop where
  lnum : s.num.length = N
  lflag : s.flag.length = N
  lpc : s.pc.length = N
  lu : s.unchecked.length = N
  lmax : s.max.length = N
  lnxt : s.nxt.length = N
  pcLe : ∀ i, P N i → g s.pc i ≤ 8
  nxtP : ∀ i, P N i → P N (g s.nxt i)
  c1 : ∀ i, P N i → 4 ≤ g s.pc i → g s.pc i ≤ 7 → g s.num i ≠ 0
  c2 : ∀ i, P N i → (g s.pc i = 2 ∨ g s.pc i = 3) → s.flag[i - 1]! = true
  c3 : ∀ i, P N i → g s.pc i = 6 → g s.nxt i ≠ i
  c4 : ∀ i, P N i → (g s.pc i = 5 ∨ g s.pc i = 6) → mem i (g s.unchecked i) = false
  c5 : ∀ i, P N i → (g s.pc i = 5 ∨ g s.pc i = 6) → ∀ j, P N j → j ≠ i →
    mem j (g s.unchecked i) = true ∨ Bef s i j
  c6 : ∀ i, P N i → g s.pc i = 6 →
    ((g s.pc (g s.nxt i) = 2 ∧ mem i (g s.unchecked (g s.nxt i)) = false) ∨ g s.pc (g s.nxt i) = 3) →
    g s.num i ≤ g s.max (g s.nxt i)
  c7 : ∀ i, P N i → g s.pc i = 7 → ∀ j, P N j → j ≠ i → Bef s i j
  numLe : ∀ i, P N i → g s.num i ≤ M
  uLt : ∀ i, P N i → g s.unchecked i < 2 ^ N
  maxLe : ∀ i, P N i → g s.max i ≤ M
  prevLe : ∀ x ∈ s.previous, x ≤ M + 1

/-- Process `p`'s variables set to `a b c d e f`, every other process's kept. -/
def upd (s : St) (p a : Nat) (b : Bool) (c d e f : Nat) : St :=
  { s with num := st s.num p a, flag := st s.flag p b, pc := st s.pc p c, unchecked := st s.unchecked p d,
           max := st s.max p e, nxt := st s.nxt p f }

theorem frame {N M p a c d e f : Nat} {b : Bool} {s : St} (h : Inv N M s) (hp : P N p)
    (hc : c ≤ 8) (hf : P N f) (ha : a ≤ M) (hd : d < 2 ^ N) (he : e ≤ M)
    (A1 : 4 ≤ c → c ≤ 7 → a ≠ 0)
    (A2 : (c = 2 ∨ c = 3) → b = true)
    (A3 : c = 6 → f ≠ p)
    (A4 : (c = 5 ∨ c = 6) → mem p d = false)
    (A5 : (c = 5 ∨ c = 6) → ∀ j, P N j → j ≠ p →
      mem j d = true ∨ BefV a p (g s.pc j) (g s.unchecked j) (g s.max j) (g s.num j) j)
    (A6 : c = 6 → ((g s.pc f = 2 ∧ mem p (g s.unchecked f) = false) ∨ g s.pc f = 3) → a ≤ g s.max f)
    (A7 : c = 7 → ∀ j, P N j → j ≠ p → BefV a p (g s.pc j) (g s.unchecked j) (g s.max j) (g s.num j) j)
    (B : ∀ i, P N i → i ≠ p →
      (((g s.pc i = 5 ∨ g s.pc i = 6) ∧ mem p (g s.unchecked i) = false) ∨ g s.pc i = 7) →
      Bef s i p → BefV (g s.num i) i c d e a p)
    (C : ∀ i, P N i → i ≠ p → g s.pc i = 6 → g s.nxt i = p →
      ((c = 2 ∧ mem i d = false) ∨ c = 3) → g s.num i ≤ e) :
    Inv N M (upd s p a b c d e f) := by
  obtain ⟨hp1, hpN⟩ := hp
  have gs : ∀ (l : List Nat) (v i : Nat), l.length = N → 1 ≤ i → g (st l p v) i = if i = p then v else g l i :=
    fun l v i hl hi => get_st l p i v hi hp1 (by omega)
  have hnum := fun i => gs s.num a i h.lnum
  have hpc := fun i => gs s.pc c i h.lpc
  have hu := fun i => gs s.unchecked d i h.lu
  have hmax := fun i => gs s.max e i h.lmax
  have hnxt := fun i => gs s.nxt f i h.lnxt
  have hflag : ∀ i, 1 ≤ i → (st s.flag p b)[i - 1]! = if i = p then b else s.flag[i - 1]! :=
    fun i hi => get_st s.flag p i b hi hp1 (by have := h.lflag; omega)
  -- Bef between two processes other than p is unchanged
  have hbef : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ p → j ≠ p → (Bef (upd s p a b c d e f) i j ↔ Bef s i j) := by
    intro i j hi hj hip hjp
    simp only [Bef, upd, hnum i hi, hnum j hj, hpc j hj, hu j hj, hmax j hj, hip, hjp, ite_false]
  have hbefp : ∀ j, 1 ≤ j → j ≠ p → (Bef (upd s p a b c d e f) p j ↔
      BefV a p (g s.pc j) (g s.unchecked j) (g s.max j) (g s.num j) j) := by
    intro j hj hjp
    simp only [Bef, upd, hnum p hp1, hnum j hj, hpc j hj, hu j hj, hmax j hj, hjp, ite_false, ite_true]
  have hbefi : ∀ i, 1 ≤ i → i ≠ p → (Bef (upd s p a b c d e f) i p ↔ BefV (g s.num i) i c d e a p) := by
    intro i hi hip
    simp only [Bef, upd, hnum p hp1, hnum i hi, hpc p hp1, hu p hp1, hmax p hp1, hip, ite_false, ite_true]
  refine ⟨by simp [upd, st, h.lnum], by simp [upd, st, h.lflag], by simp [upd, st, h.lpc],
    by simp [upd, st, h.lu], by simp [upd, st, h.lmax], by simp [upd, st, h.lnxt], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, h.prevLe⟩
  · intro i hi; simp only [upd, hpc i hi.1]; split
    · exact hc
    · exact h.pcLe i hi
  · intro i hi; simp only [upd, hnxt i hi.1]; split
    · exact hf
    · exact h.nxtP i hi
  · intro i hi; simp only [upd, hpc i hi.1, hnum i hi.1]
    split
    · exact A1
    · exact h.c1 i hi
  · intro i hi; simp only [upd, hpc i hi.1, hflag i hi.1]
    split
    · exact A2
    · exact h.c2 i hi
  · intro i hi; simp only [upd, hpc i hi.1, hnxt i hi.1]
    split
    · rename_i e; subst e; exact A3
    · exact h.c3 i hi
  · intro i hi; simp only [upd, hpc i hi.1, hu i hi.1]
    split
    · (rename_i e; subst e; simpa using A4)
    · exact h.c4 i hi
  · intro i hi hpi j hj hji
    by_cases hip : i = p
    · subst hip
      simp only [upd, hpc i hi.1, hu i hi.1, ite_true] at hpi ⊢
      rcases A5 hpi j hj hji with h5 | h5
      · exact Or.inl h5
      · exact Or.inr ((hbefp j hj.1 hji).2 h5)
    · simp only [upd, hpc i hi.1, hu i hi.1, hip, ite_false] at hpi ⊢
      by_cases hjp : j = p
      · subst hjp
        rcases h.c5 i hi hpi j hj hji with h5 | h5
        · exact Or.inl h5
        · rcases hm : mem j (g s.unchecked i) with _ | _
          · exact Or.inr ((hbefi i hi.1 hip).2 (B i hi hip (Or.inl ⟨hpi, hm⟩) h5))
          · exact Or.inl rfl
      · rcases h.c5 i hi hpi j hj hji with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ((hbef i j hi.1 hj.1 hip hjp).2 h5)
  · intro i hi hpi
    by_cases hip : i = p
    · subst hip
      simp only [upd, hpc i hi.1, hnxt i hi.1, hnum i hi.1, ite_true] at hpi ⊢
      have hfi := A3 hpi
      simp only [hpc f hf.1, hu f hf.1, hmax f hf.1, hfi, ite_false]
      exact A6 hpi
    · simp only [upd, hpc i hi.1, hnxt i hi.1, hnum i hi.1, hip, ite_false] at hpi ⊢
      have hn := h.nxtP i hi
      simp only [hpc _ hn.1, hu _ hn.1, hmax _ hn.1]
      by_cases hnp : g s.nxt i = p
      · simp only [hnp, ite_true]
        intro hh; exact C i hi hip hpi hnp hh
      · simp only [hnp, ite_false]; exact h.c6 i hi hpi
  · intro i hi hpi j hj hji
    by_cases hip : i = p
    · subst hip
      simp only [upd, hpc i hi.1, ite_true] at hpi
      exact (hbefp j hj.1 hji).2 (A7 hpi j hj hji)
    · simp only [upd, hpc i hi.1, hip, ite_false] at hpi
      by_cases hjp : j = p
      · subst hjp; exact (hbefi i hi.1 hip).2 (B i hi hip (Or.inr hpi) (h.c7 i hi hpi j hj hji))
      · exact (hbef i j hi.1 hj.1 hip hjp).2 (h.c7 i hi hpi j hj hji)
  · intro i hi; simp only [upd, hnum i hi.1]
    split
    · exact ha
    · exact h.numLe i hi
  · intro i hi; simp only [upd, hu i hi.1]
    split
    · exact hd
    · exact h.uLt i hi
  · intro i hi; simp only [upd, hmax i hi.1]
    split
    · exact he
    · exact h.maxLe i hi

theorem upd_of {p a c d e f : Nat} {b : Bool} {s t : St}
    (h1 : t.num = st s.num p a) (h2 : t.flag = st s.flag p b) (h3 : t.pc = st s.pc p c)
    (h4 : t.unchecked = st s.unchecked p d) (h5 : t.max = st s.max p e) (h6 : t.nxt = st s.nxt p f)
    (h7 : t.previous = s.previous) : t = upd s p a b c d e f := by
  cases t; cases s; simp_all [upd]

theorem keep {α} [Inhabited α] {N p : Nat} (l : List α) (hl : l.length = N) (hp : P N p) :
    l = st l p l[p - 1]! := (st_self l p hp.1 (by have := hp.2; omega)).symm

theorem inv_of {N M : Nat} {s t : St} (e : t = s) (h : Inv N M s) : Inv N M t := e ▸ h

theorem bit_lt {N i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ N) : bit i < 2 ^ N := by
  unfold bit; exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem xor_bit_lt {N u i : Nat} (hu : u < 2 ^ N) (h1 : 1 ≤ i) (h2 : i ≤ N) : u ^^^ bit i < 2 ^ N :=
  Nat.xor_lt_two_pow hu (bit_lt h1 h2)

theorem allBut_lt {N p : Nat} (h1 : 1 ≤ p) (h2 : p ≤ N) : allBut N p < 2 ^ N :=
  Nat.xor_lt_two_pow (by have := Nat.one_le_two_pow (n := N); omega) (bit_lt h1 h2)

theorem without_lt {N m p : Nat} (hm : m < 2 ^ N) (h1 : 1 ≤ p) (h2 : p ≤ N) : without m p < 2 ^ N := by
  unfold without; split
  · exact xor_bit_lt hm h1 h2
  · exact hm

/-- The bounds of TypeOK at `p`: kept, or set from a bounded value. -/
macro "bk_bound" : tactic => `(tactic| first
  | exact $(Lean.mkIdent `h).numLe _ $(Lean.mkIdent `hp)
  | exact $(Lean.mkIdent `h).maxLe _ $(Lean.mkIdent `hp)
  | exact $(Lean.mkIdent `h).uLt _ $(Lean.mkIdent `hp)
  | exact allBut_lt $(Lean.mkIdent `hp).1 $(Lean.mkIdent `hp).2
  | exact without_lt ($(Lean.mkIdent `h).uLt _ $(Lean.mkIdent `hp)) $(Lean.mkIdent `hn).1 $(Lean.mkIdent `hn).2
  | exact xor_bit_lt ($(Lean.mkIdent `h).uLt _ $(Lean.mkIdent `hp)) $(Lean.mkIdent `hi).1 $(Lean.mkIdent `hi).2
  | (split <;> first | exact $(Lean.mkIdent `h).numLe _ $(Lean.mkIdent `hi) | exact $(Lean.mkIdent `h).maxLe _ $(Lean.mkIdent `hp))
  | omega
  | (simp only [List.mem_range] at *; omega))

macro "bk_close" : tactic => `(tactic| first
  | bk_bound
  | (intros
     first
      | omega
      | ((simp only [Bef, BefV, Prec, P] at *) <;>
          grind [mem_xor, mem_without, mem_allBut, mem_zero])))

/-- The successor where `p` keeps its variables except those given. -/
macro "bk_upd" a:term:max b:term:max c:term:max d:term:max e:term:max f:term:max
    pa:term:max pb:term:max pd:term:max pe:term:max pf:term:max : tactic =>
  `(tactic| refine inv_of (upd_of (s := $(Lean.mkIdent `s)) (a := $a) (b := $b) (c := $c) (d := $d) (e := $e) (f := $f)
    $pa $pb rfl $pd $pe $pf rfl) ?_)

theorem step0 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 0)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk] at ht
  simp at ht; subst ht
  refine inv_of (upd_of (s := s) (a := g s.num p) (b := s.flag[p - 1]!) (c := 1) (d := g s.unchecked p) (e := g s.max p)
    (f := g s.nxt p) (keep _ h.lnum hp) (keep _ h.lflag hp) rfl (keep _ h.lu hp) (keep _ h.lmax hp)
    (keep _ h.lnxt hp) rfl) ?_
  apply frame h hp (by omega) (h.nxtP p hp)
  all_goals bk_close

theorem step1 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 1)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · bk_upd (g s.num p) (!s.flag[p - 1]!) 1 (g s.unchecked p) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) rfl (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · bk_upd (g s.num p) true 2 (allBut N p) 0 (g s.nxt p)
      (keep _ h.lnum hp) rfl rfl rfl (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close

theorem mem_procs (N i : Nat) : i ∈ procs N ↔ P N i := by
  simp only [procs, List.mem_range'_1, P]; omega

theorem step2 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 2)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk] at ht
  have c6 := h.c6
  by_cases hu : g s.unchecked p = 0
  · simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have c2 := h.c2 p hp (Or.inl hk)
    bk_upd (g s.num p) (s.flag[p - 1]!) 3 (g s.unchecked p) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, mem_procs] at ht
    obtain ⟨i, ⟨hi, hm⟩, rfl⟩ := ht
    have c2 := h.c2 p hp (Or.inl hk)
    bk_upd (g s.num p) (s.flag[p - 1]!) 2 (g s.unchecked p ^^^ bit i)
      (if g s.num i > g s.max p then g s.num i else g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) (keep _ h.lflag hp) rfl
      (by by_cases hc : g s.num i > g s.max p <;> simp only [hc, ↓reduceIte] <;> first | rfl | exact keep _ h.lmax hp)
      (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close

theorem step3 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 3)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, List.mem_append, List.mem_map, List.mem_filter, Bool.false_eq_true, ↓reduceIte] at ht
  have c6 := h.c6
  have c2 := h.c2 p hp (Or.inr hk)
  rcases ht with ⟨k, hkM, rfl⟩ | ⟨k, ⟨hkM, hk'⟩, rfl⟩
  · bk_upd k (s.flag[p - 1]!) 3 (g s.unchecked p) (g s.max p) (g s.nxt p)
      rfl (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · bk_upd k (s.flag[p - 1]!) 4 (g s.unchecked p) (g s.max p) (g s.nxt p)
      rfl (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    simp only [gt_iff_lt, decide_eq_true_eq] at hk'
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close

theorem step4 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 4)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, false_and,
    ↓reduceIte] at ht
  have c1 := h.c1 p hp (by omega) (by omega)
  rcases ht with rfl | rfl
  · bk_upd (g s.num p) (!s.flag[p - 1]!) 4 (g s.unchecked p) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) rfl (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · bk_upd (g s.num p) false 5 (allBut N p) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) rfl rfl (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close

theorem step5 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 5)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk] at ht
  have c1 := h.c1 p hp (by omega) (by omega)
  have c4 := h.c4 p hp (Or.inl hk)
  have c5 := h.c5 p hp (Or.inl hk)
  by_cases hu : g s.unchecked p = 0
  · simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    bk_upd (g s.num p) (s.flag[p - 1]!) 7 (g s.unchecked p) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, mem_procs,
      Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at ht
    obtain ⟨i, ⟨hi, hm, hf⟩, rfl⟩ := ht
    have c2 := h.c2 i hi
    bk_upd (g s.num p) (s.flag[p - 1]!) 6 (g s.unchecked p) (g s.max p) i
      (keep _ h.lnum hp) (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) rfl
    apply frame h hp (by omega) hi
    all_goals bk_close

theorem step7 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 7)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  bk_upd (g s.num p) (s.flag[p - 1]!) 8 (g s.unchecked p) (g s.max p) (g s.nxt p)
    (keep _ h.lnum hp) (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
  apply frame h hp (by omega) (h.nxtP p hp)
  all_goals bk_close

theorem step8 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 8)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨k, hkM, rfl⟩ | rfl
  · bk_upd k (s.flag[p - 1]!) 8 (g s.unchecked p) (g s.max p) (g s.nxt p)
      rfl (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close
  · bk_upd 0 (s.flag[p - 1]!) 0 (g s.unchecked p) (g s.max p) (g s.nxt p)
      rfl (keep _ h.lflag hp) (keep _ h.lu hp) (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) (h.nxtP p hp)
    all_goals bk_close

theorem step6 {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (hk : g s.pc p = 6)
    (ht : t ∈ step false N M p s) : Inv N M t := by
  simp only [step, hk, Bool.not_false, ↓reduceIte] at ht
  have hn := h.nxtP p hp
  have c1 := h.c1 p hp (by omega) (by omega)
  have c3 := h.c3 p hp hk
  have c4 := h.c4 p hp (Or.inr hk)
  have c5 := h.c5 p hp (Or.inr hk)
  have c6 := h.c6 p hp hk
  have c1n := h.c1 _ hn
  have c5n := h.c5 _ hn
  have c7n := h.c7 _ hn
  have pcn := h.pcLe _ hn
  split at ht
  · rename_i hpass
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp only [Bool.or_eq_true, prec, decide_eq_true_eq, Bool.and_eq_true] at hpass
    bk_upd (g s.num p) (s.flag[p - 1]!) 5 (without (g s.unchecked p) (g s.nxt p)) (g s.max p) (g s.nxt p)
      (keep _ h.lnum hp) (keep _ h.lflag hp) rfl (keep _ h.lmax hp) (keep _ h.lnxt hp)
    apply frame h hp (by omega) hn
    all_goals bk_close
  · simp at ht

theorem inv_step {N M p : Nat} {s t : St} (h : Inv N M s) (hp : P N p) (ht : t ∈ step false N M p s) :
    Inv N M t := by
  have := h.pcLe p hp
  rcases (by omega : g s.pc p = 0 ∨ g s.pc p = 1 ∨ g s.pc p = 2 ∨ g s.pc p = 3 ∨ g s.pc p = 4 ∨
    g s.pc p = 5 ∨ g s.pc p = 6 ∨ g s.pc p = 7 ∨ g s.pc p = 8) with hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact step0 h hp hk ht
  · exact step1 h hp hk ht
  · exact step2 h hp hk ht
  · exact step3 h hp hk ht
  · exact step4 h hp hk ht
  · exact step5 h hp hk ht
  · exact step6 h hp hk ht
  · exact step7 h hp hk ht
  · exact step8 h hp hk ht

theorem inv_of_iinv {N M : Nat} {s : St} (l1 : s.num.length = N) (l2 : s.flag.length = N)
    (l3 : s.pc.length = N) (l4 : s.unchecked.length = N) (l5 : s.max.length = N) (l6 : s.nxt.length = N)
    (hpc : ∀ i, P N i → g s.pc i ≤ 8) (hnxt : ∀ i, P N i → P N (g s.nxt i))
    (hnum : ∀ i, P N i → g s.num i ≤ M) (hu : ∀ i, P N i → g s.unchecked i < 2 ^ N)
    (hmax : ∀ i, P N i → g s.max i ≤ M) (hprev : ∀ x ∈ s.previous, x ≤ M + 1)
    (hI : iinv false N s = true) : Inv N M s := by
  simp only [iinv, List.all_eq_true, mem_procs] at hI
  refine ⟨l1, l2, l3, l4, l5, l6, hpc, hnxt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnum, hu, hmax, hprev⟩
  · intro i hi h4 h7; have := hI i hi; simp at this; grind
  · intro i hi h23; have := hI i hi; simp at this; grind
  · intro i hi h6; have := hI i hi; simp at this; grind
  · intro i hi h56; have := hI i hi; simp at this; grind
  · intro i hi h56 j hj hji; have := hI i hi; simp [mem_procs, before_iff] at this; grind
  · intro i hi h6; have := hI i hi; simp at this; grind
  · intro i hi h7 j hj hji; have := hI i hi; simp [mem_procs, before_iff] at this; grind

theorem mutex_of_inv {N M : Nat} {s : St} (h : Inv N M s) : mutualExclusion N s = true := by
  simp only [mutualExclusion, List.all_eq_true, mem_procs, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  intro i hi j hj
  by_cases hij : i = j
  · exact Or.inl hij
  · refine Or.inr ?_
    by_cases h7 : g s.pc i = 7
    · have := h.c7 i hi h7 j hj (Ne.symm hij)
      simp only [Bef, BefV] at this
      simp [h7]; omega
    · simp [h7]

theorem mem_tuples {α} : ∀ (k : Nat) (xs : List α) (l : List α), l ∈ tuples k xs → l.length = k ∧ ∀ x ∈ l, x ∈ xs
  | 0, _, l, h => by simp [tuples] at h; subst h; simp
  | k + 1, xs, l, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨l', hl', x, hx, rfl⟩ := h
    have := mem_tuples k xs l' hl'
    refine ⟨by simp [this.1], ?_⟩
    intro y hy; simp at hy; rcases hy with rfl | hy
    · exact hx
    · exact this.2 y hy

theorem g_map {β} (l : List β) (f : β → Nat) (i : Nat) (hi : 1 ≤ i) (hl : i ≤ l.length) :
    g (l.map f) i = f (l[i - 1]'(by omega)) := by
  simp [g, getElem!_def]; rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem init_inv {N M : Nat} (s : St) (hs : s ∈ (bakery N M).init) : Inv N M s := by
  simp only [bakery, List.mem_filterMap] at hs
  obtain ⟨l, hl, hs⟩ := hs
  split at hs
  · rename_i hI
    simp only [Option.some.injEq] at hs
    subst hs
    obtain ⟨hlen, hmem⟩ := mem_tuples _ _ l hl
    have hloc : ∀ i (hi : P N i), (l[i - 1]'(by have := hi.1; have := hi.2; omega)) ∈ locals N M := by
      intro i hi; exact hmem _ (List.getElem_mem _)
    refine inv_of_iinv (M := M) (by simp [hlen]) (by simp [hlen]) (by simp [hlen]) (by simp [hlen])
      (by simp [hlen]) (by simp [hlen]) ?_ ?_ ?_ ?_ ?_ ?_ hI
    all_goals first
      | (intro i hi
         have := hloc i hi
         rw [g_map _ _ _ hi.1 (by have := hi.2; omega)]
         simp only [locals, List.mem_flatMap, List.mem_map, List.mem_range, mem_procs] at this
         grind)
      | (intro x hx; simp at hx; omega)
  · simp at hs

theorem all_of_g {N : Nat} (l : List Nat) (q : Nat → Bool) (hl : l.length = N)
    (h : ∀ i, P N i → q (g l i) = true) : l.all q = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have := h (k + 1) ⟨by omega, by omega⟩
  simp only [g, Nat.add_sub_cancel, getElem!_pos l k hk] at this
  exact this

theorem typeOK_of_inv {N M : Nat} {s : St} (h : Inv N M s) : typeOK N M s = true := by
  simp only [typeOK, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨all_of_g _ _ h.lnum fun i hi => by simpa using h.numLe i hi,
    all_of_g _ _ h.lu fun i hi => by simpa using h.uLt i hi⟩,
    all_of_g _ _ h.lmax fun i hi => by simpa using h.maxLe i hi⟩,
    all_of_g _ _ h.lnxt fun i hi => by simpa [P] using h.nxtP i hi⟩,
    all_of_g _ _ h.lpc fun i hi => by simpa using h.pcLe i hi⟩, ?_⟩
  rw [List.all_eq_true]; intro x hx; simpa using h.prevLe x hx

theorem iinv_of_inv {N M : Nat} {s : St} (h : Inv N M s) : iinv false N s = true := by
  simp only [iinv, List.all_eq_true, mem_procs]
  intro i hi
  have c1 := h.c1 i hi
  have c2 := h.c2 i hi
  have c3 := h.c3 i hi
  have c4 := h.c4 i hi
  have c5 := h.c5 i hi
  have c6 := h.c6 i hi
  have c7 := h.c7 i hi
  have lf := h.lflag
  have hi' := hi
  simp only [P] at hi'
  simp [mem_procs, before_iff]
  grind

#guard_msgs (drop info) in
/-- MCBakery.cfg (N = 2, Nat as 0..2), for every `N` and every bound `maxNat`: `MutualExclusion`,
`TypeOK` and `Inv` (`TypeOK ∧ IInv`) in every reachable state. -/
theorem MCBakery_invariants (N maxNat : Nat) :
    ∀ s, (bakery N maxNat).toSpec.Reachable s →
      mutualExclusion N s = true ∧ typeOK N maxNat s = true ∧ (typeOK N maxNat s && iinv false N s) = true := by
  intro s hs
  have h := LeanFM.Inductive.invariant (bakery N maxNat) (Inv N maxNat) init_inv (by
    intro a ha x hx y hy
    simp only [bakery, List.mem_map, mem_procs] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact inv_step hx hp hy) s hs
  exact ⟨mutex_of_inv h, typeOK_of_inv h, by simp [typeOK_of_inv h, iinv_of_inv h]⟩

/-- info: 'TlaExamples.Proofs.BakeryBoulangerie.MCBakery_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCBakery_invariants
end TlaExamples.Proofs.BakeryBoulangerie
