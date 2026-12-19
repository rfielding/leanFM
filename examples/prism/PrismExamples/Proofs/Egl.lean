import PrismExamples.Egl
import LeanFM.ProbabilisticExact

/-! # egl: who knows a pair first, for every number of pairs and every secret length

For every number of pairs N from 2 to 20 and every secret length L ≥ 1, over `chainOf Rat N L`, the
definition the check runs over floats:
* `unfairA`: `P=? [ F !"knowA" & "knowB" ]` is 1/2 + 2^-(N+1);
* `unfairB`: `P=? [ F !"knowB" & "knowA" ]` is 1/2 - 2^-(N+1).
PRISM checks one N and L at a time, and the suite's models from N=10 on (66 million states and up, 6.6·10^14
at N=20) are beyond an explicit-state build; QVBS's values for N=5 (33/64, 31/64) and N=10 (1025/2048, from
Storm's decision diagrams) are instances (`unfairA_5`, `unfairB_5`, `unfairA_10`).

Why. After the oblivious transfer (2N fair coins) the protocol is deterministic, and one party comes to know
a pair first. B is first exactly when B's coin gave it pair 0's second half, or A's coins gave it no second
half: in phase 2's last round B receives pair 0's last bit before A's turn, and A learns a pair in its turn
only through a second half it holds; with none, nobody knows before phase 3, where B again goes first. That
is 1/2 + 1/2 · 2^-N.

How. A certificate (`Cert.ofRanks`) whose value (`xA`, `xB`) is a formula of the state's fields: in phase 1
the coins still to flip, in phase 2 whether B holds pair 0's second half (`b0`) and A some second half
(`a2`), 1 or 0 once someone knows. The strengthening is `Inv`: every counter of both parties is given
exactly by the coins and the position (phase, round b, party, n) (`fstV`, `sndV`, `rA`, `rB`), which makes
who knows a pair a matter of arithmetic (`learnA`, `learnB`, `knowsA_late`). The ranking is the number of
steps left until phase 4, each step of probability at least 1/2. The chain's step is computed once from the
PRISM-style composition of its three modules (`step_next`).

N = 1 is left out: with one pair, two of the counter's commands are enabled at once in phase 2 (n = 0 =
N-1), which PRISM resolves uniformly, and the values differ (3/4 and 1/8 for L=1). N above 20 is outside the
PRISM file, whose parties have commands for 20 pairs. The expected messages (`messagesA`, `messagesB`) are
not proved here; for N=2 and L from 1 to 3 the float check gives (3L+5)/8 and (3L-1)/8. -/

set_option linter.unusedSimpArgs false

namespace PrismExamples.Proofs.Egl
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples PrismExamples.Egl

def setA (n : St) (v : Array Nat) : St := { n with bA := v }
def setB (n : St) (v : Array Nat) : St := { n with aB := v }
abbrev pA (L : Nat) := party Rat L "receiveA" (·.bA) setA
abbrev pB (L : Nat) := party Rat L "receiveB" (·.aB) setB

def mods (N L : Nat) : List (List (Cmd Rat St)) := [counter Rat N L, pA L, pB L]

theorem choices_eq (N L : Nat) : (chainOf Rat N L).choices = step (mods N L) := rfl

theorem acts_eq (N L : Nat) :
    (((mods N L).flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups)
      = ["receiveB", "receiveA"] := by rfl
theorem aloneA (L : Nat) (s : St) : (pA L).filter (fun c => c.act == "" && c.guard s) = [] := by rfl
theorem aloneB (L : Nat) (s : St) : (pB L).filter (fun c => c.act == "" && c.guard s) = [] := by rfl

def sync (a : String) (parts : List (List (Cmd Rat St))) (s : St) : List (String × List (Rat × St)) :=
  (cartesian parts).map fun cs => (a, (product (cs.map (·.upd s))).map fun (p, fs) => (p, fs.foldl (fun t f => f t) s))

def en (a : String) (s : St) (m : List (Cmd Rat St)) : List (Cmd Rat St) := m.filter fun c => c.act == a && c.guard s

theorem step_split (N L : Nat) (s : St) : step (mods N L) s =
    (((counter Rat N L).filter fun c => c.act == "" && c.guard s).map fun c => ("", (c.upd s).map fun (p, f) => (p, f s)))
    ++ (sync "receiveB" [en "receiveB" s (counter Rat N L), en "receiveB" s (pB L)] s
    ++ sync "receiveA" [en "receiveA" s (counter Rat N L), en "receiveA" s (pA L)] s) := by
  simp only [step, acts_eq]
  simp only [mods, List.flatMap_cons, List.flatMap_nil, aloneA, aloneB, List.map_nil, List.append_nil, List.map_cons, sync, en]
  rfl

theorem flatMap_range_single {α : Type} (f : Nat → List α) (k : Nat) :
    ∀ m, k < m → (∀ i, i ≠ k → f i = []) → (List.range m).flatMap f = f k := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hk h
    rw [List.range_succ, List.flatMap_append]
    by_cases hm : k = m
    · subst hm
      have : (List.range k).flatMap f = [] := by
        simp only [List.flatMap_eq_nil_iff, List.mem_range]
        intro i hi; exact h i (by omega)
      simp [this]
    · rw [ih (by omega) h]; simp [h m (Ne.symm hm)]

def pcmds (L : Nat) (act : String) (get : St → Array Nat) (set : St → Array Nat → St) (i : Nat) : List (Cmd Rat St) :=
  [{ act, guard := fun x => x.phase == 1 && x.n == i,
     upd := fun _ => [(0.5, fun n => set n ((get n).set! i L)), (0.5, fun n => set n ((get n).set! (20 + i) L))] },
   cmd act (fun x => x.phase == 2 && x.n == i) fun o n => set n ((get n).set! i (min ((get o)[i]! + 1) L)),
   cmd act (fun x => x.phase == 3 && x.n == i) fun o n =>
     set n ((get n).set! (20 + i) (min ((get o)[20 + i]! + 1) L))]

theorem party_eq (L : Nat) (act : String) (get : St → Array Nat) (set : St → Array Nat → St) :
    party Rat L act get set = (List.range 20).flatMap (pcmds L act get set) := rfl

theorem en_party (L : Nat) (act a : String) (get : St → Array Nat) (set : St → Array Nat → St) (s : St)
    (hn : s.n < 20) : en a s (party Rat L act get set) = en a s (pcmds L act get set s.n) := by
  unfold en
  rw [party_eq, List.filter_flatMap]
  apply flatMap_range_single _ _ _ hn
  intro i hi
  simp [pcmds, cmd, List.filter_cons]
  grind

theorem ite_t {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_f {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem one_r : (1.0 : Rat) = 1 := by decide +kernel
theorem half_r : (0.5 : Rat) = 1 / 2 := by decide +kernel


def bump (L : Nat) (v : Array Nat) (k : Nat) : Array Nat := v.set! k (min (v[k]! + 1) L)

/-- Where a receive in phase 2 or 3 writes: the first half (index n) or the second (20 + n). -/
def half (s : St) : Nat := if s.phase = 2 then 0 else 20

/-- The counter's move on a receive in phase 2 or 3. -/
def adv (N L : Nat) (s : St) : St :=
  if s.party = 2 then
    (if s.n + 1 < N then { s with n := s.n + 1 } else { s with party := 1, n := 1 })
  else if s.n + 1 < N then
    (if s.n = 0 then { s with party := 2 } else { s with n := s.n + 1 })
  else if s.b < L then { s with n := 0, b := s.b + 1 }
  else if s.phase = 2 then { s with phase := 3, n := 0, b := 1 }
  else { s with phase := 4 }

/-- The chain's step, written out. -/
def next (N L : Nat) (s : St) : List (Rat × St) :=
  if s.phase = 1 then
    if s.party = 1 then
      [(1 / 2, { s with party := 2, aB := s.aB.set! s.n L }),
       (1 / 2, { s with party := 2, aB := s.aB.set! (20 + s.n) L })]
    else
      let c : St := if s.n + 1 < N then { s with party := 1, n := s.n + 1 }
        else { s with party := 1, phase := 2, n := 0 }
      [(1 / 2, { c with bA := s.bA.set! s.n L }), (1 / 2, { c with bA := s.bA.set! (20 + s.n) L })]
  else if s.phase = 4 then [(1, s)]
  else if s.party = 2 then [(1, { adv N L s with bA := bump L s.bA (half s + s.n) })]
  else [(1, { adv N L s with aB := bump L s.aB (half s + s.n) })]

/-- What a state must satisfy for `next` to be the chain's step. -/
def Wf (N L : Nat) (s : St) : Prop :=
  2 ≤ N ∧ N ≤ 20 ∧ s.n < N ∧ (s.party = 1 ∨ s.party = 2) ∧
  (s.phase = 1 ∨ ((s.phase = 2 ∨ s.phase = 3) ∧ s.b ≤ L) ∨ s.phase = 4)

macro "stepsimp" : tactic => `(tactic| simp [en, counter, pcmds, cmd, List.filter_cons, sync, cartesian,
  product, one_r, half_r, setA, setB, next, adv, half, bump, *])

theorem step_next (N L : Nat) (s : St) (h : Wf N L s) :
    ∃ a, step (mods N L) s = [(a, next N L s)] := by
  obtain ⟨hN2, hN, hn, hp, hph⟩ := h
  have f1 : 1 < N := by omega
  have f2 : ¬ (0 = N - 1) := by omega
  have f3 : ¬ (N - 1 + 1 < N) := by omega
  have f4 : N - 1 + 1 = N := by omega
  have f5 : ¬ (N - 1 < N - 1) := by omega
  rw [step_split, en_party _ _ _ _ _ _ (by omega), en_party _ _ _ _ _ _ (by omega)]
  rcases hph with h1 | ⟨h23, hb⟩ | h4
  · rcases hp with hp | hp
    · refine ⟨"receiveB", ?_⟩
      simp [en, counter, pcmds, cmd, List.filter_cons, h1, hp, sync, cartesian, product, one_r, half_r, setA, setB, next]
    · refine ⟨"receiveA", ?_⟩
      by_cases hl : s.n + 1 < N
      · have a1 : s.n < N - 1 := by omega
        have a2 : s.n ≠ N - 1 := by omega
        simp [a1, a2, hl, en, counter, pcmds, cmd, List.filter_cons, h1, hp, sync, cartesian, product, one_r, half_r,
          setA, setB, next]
      · have a1 : ¬ s.n < N - 1 := by omega
        have a2 : s.n = N - 1 := by omega
        have a3 : N - 1 + 1 = N := by omega
        simp [a1, a2, a3, hl, en, counter, pcmds, cmd, List.filter_cons, h1, hp, sync, cartesian, product, one_r, half_r,
          setA, setB, next]
  · have hn2 : s.phase ≠ 1 := by omega
    have hn4 : s.phase ≠ 4 := by omega
    rcases hp with hp | hp
    · refine ⟨"receiveB", ?_⟩
      by_cases h0 : s.n = 0
      · have a1 : s.n < N - 1 := by omega
        rcases h23 with h | h <;> stepsimp
      by_cases hl : s.n + 1 < N
      · have a1 : s.n < N - 1 := by omega
        have a2 : 0 < s.n := by omega
        have a3 : s.n ≠ N - 1 := by omega
        rcases h23 with h | h <;> stepsimp
      have a1 : ¬ s.n < N - 1 := by omega
      have a2 : s.n = N - 1 := by omega
      have a3 : N - 1 ≠ 0 := by omega
      by_cases hbl : s.b < L
      · have hbl' : s.b ≠ L := by omega
        rcases h23 with h | h <;> stepsimp
      · have hb' : s.b = L := by omega
        rcases h23 with h | h <;> stepsimp
    · refine ⟨"receiveA", ?_⟩
      by_cases hl : s.n + 1 < N
      · have a1 : s.n < N - 1 := by omega
        have a2 : s.n ≠ N - 1 := by omega
        rcases h23 with h | h <;> stepsimp
      · have a1 : ¬ s.n < N - 1 := by omega
        have a2 : s.n = N - 1 := by omega
        rcases h23 with h | h <;> stepsimp
  · refine ⟨"", ?_⟩
    stepsimp
    cases s; simp_all

theorem dist_eq (N L : Nat) (s : St) (h : Wf N L s) : dist (chainOf Rat N L) s = next N L s := by
  obtain ⟨a, ha⟩ := step_next N L s h
  unfold dist; rw [choices_eq, ha]

/-! ## The arrays -/

theorem get_set (v : Array Nat) (k j a : Nat) (hj : j < v.size) :
    (v.set! k a)[j]! = if k = j then a else v[j]! := by
  have hj' : j < (v.set! k a).size := by simp [hj]
  rw [getElem!_pos (v.set! k a) j hj', getElem!_pos v j hj]
  simp only [Array.set!]
  rw [Array.getElem_setIfInBounds]

/-- Whether a party has flipped its coin for pair i. -/
def dA (N : Nat) (s : St) (i : Nat) : Bool := decide (2 ≤ s.phase ∧ i < N ∨ s.phase = 1 ∧ i < s.n)
def dB (N : Nat) (s : St) (i : Nat) : Bool :=
  decide (2 ≤ s.phase ∧ i < N ∨ s.phase = 1 ∧ (i < s.n ∨ i = s.n ∧ s.party = 2))

/-- How many bits of each secret a party has received in this phase. -/
def rA (s : St) (i : Nat) : Nat := s.b - 1 + (if s.party = 2 ∧ i < s.n ∨ s.party = 1 ∧ 1 ≤ s.n then 1 else 0)
def rB (s : St) (i : Nat) : Nat :=
  s.b - 1 + (if i = 0 ∧ (s.party = 2 ∨ 1 ≤ s.n) ∨ 1 ≤ i ∧ s.party = 1 ∧ i < s.n then 1 else 0)

/-- A counter of a secret's first half: `c` says the coin gave this half. -/
def fstV (L : Nat) (d c : Bool) (ph r : Nat) : Nat :=
  if d then (if c then L else if ph = 2 then r else if ph = 1 then 0 else L) else 0
def sndV (L : Nat) (d c : Bool) (ph r : Nat) : Nat :=
  if d then (if c then (if ph = 3 then r else if 4 ≤ ph then L else 0) else L) else 0

def Arr (v : Array Nat) (F S : Nat → Nat) : Prop := v.size = 40 ∧ ∀ i, i < 20 → v[i]! = F i ∧ v[20 + i]! = S i

def ArrA (N L : Nat) (s : St) (c : Nat → Bool) : Prop :=
  Arr s.bA (fun i => fstV L (dA N s i) (c i) s.phase (rA s i)) (fun i => sndV L (dA N s i) (c i) s.phase (rA s i))
def ArrB (N L : Nat) (s : St) (c : Nat → Bool) : Prop :=
  Arr s.aB (fun i => fstV L (dB N s i) (c i) s.phase (rB s i)) (fun i => sndV L (dB N s i) (c i) s.phase (rB s i))

/-- The reachable states: the coins flipped so far are `cA` and `cB` (true: the first half). -/
def Inv (N L : Nat) (s : St) : Prop :=
  Wf N L s ∧ 1 ≤ L ∧ 1 ≤ s.b ∧ (s.phase = 1 → s.b = 1) ∧ ∃ cA cB, ArrA N L s cA ∧ ArrB N L s cB

theorem arr_get {v : Array Nat} {F S : Nat → Nat} (h : Arr v F S) {i : Nat} (hi : i < 20) :
    v[i]! = F i ∧ v[20 + i]! = S i := h.2 i hi

/-- Setting index `k` of an array described by `F`, `S` gives one described by `F'`, `S'`. -/
theorem arr_set {v : Array Nat} {F S F' S' : Nat → Nat} (h : Arr v F S) (k a : Nat)
    (hF : ∀ i, i < 20 → F' i = if k = i then a else F i)
    (hS : ∀ i, i < 20 → S' i = if k = 20 + i then a else S i) : Arr (v.set! k a) F' S' := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [get_set _ _ _ _ (by rw [h.1]; omega), get_set _ _ _ _ (by rw [h.1]; omega), hF i hi, hS i hi,
    (h.2 i hi).1, (h.2 i hi).2]
  exact ⟨rfl, rfl⟩

theorem arr_same {v : Array Nat} {F S F' S' : Nat → Nat} (h : Arr v F S)
    (hF : ∀ i, i < 20 → F' i = F i) (hS : ∀ i, i < 20 → S' i = S i) : Arr v F' S' :=
  ⟨h.1, fun i hi => by rw [hF i hi, hS i hi]; exact h.2 i hi⟩

set_option hygiene false in
macro "arrtac" : tactic => `(tactic| (intro i hi; simp only [fstV, sndV, dA, dB, rA, rB] at *; grind))

/-- A receive by party A in phase 2 or 3 keeps the invariant. -/
theorem inv_recvA (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 2) :
    Inv N L { adv N L s with bA := bump L s.bA (half s + s.n) } := by
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  have hbL : s.b ≤ L := by omega
  have hk := arr_get hA (i := s.n) (by omega)
  refine ⟨?_, hL, ?_, ?_, cA, cB, ?_, ?_⟩
  · unfold Wf adv; by_cases hl : s.n + 1 < N <;> simp [hp, hl] <;> omega
  · unfold adv; by_cases hl : s.n + 1 < N <;> simp [hp, hl] <;> omega
  · unfold adv; by_cases hl : s.n + 1 < N <;> simp [hp, hl] <;> omega
  · unfold ArrA bump
    apply arr_set hA
    · unfold adv half; by_cases hl : s.n + 1 < N <;> rcases h23 with h | h <;> simp [hp, hl, h] at hk ⊢ <;> arrtac
    · unfold adv half; by_cases hl : s.n + 1 < N <;> rcases h23 with h | h <;> simp [hp, hl, h] at hk ⊢ <;> arrtac
  · unfold ArrB
    simp only [adv]
    by_cases hl : s.n + 1 < N <;> simp [hp, hl] <;> apply arr_same hB <;> arrtac

set_option hygiene false in
macro "advcases" : tactic => `(tactic| (simp only [adv, half]
                                        by_cases hl : s.n + 1 < N <;> by_cases h0 : s.n = 0 <;> by_cases hbl : s.b < L <;> rcases h23 with h | h <;>
    simp [hp, hl, h0, hbl, h, f1, f2, f3, f4] at hk ⊢))

/-- A receive by party B in phase 2 or 3 keeps the invariant. -/
theorem inv_recvB (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 1) :
    Inv N L { adv N L s with aB := bump L s.aB (half s + s.n) } := by
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  have hbL : s.b ≤ L := by omega
  have hk := arr_get hB (i := s.n) (by omega)
  have f1 : 1 < N := by omega
  have f2 : ¬ (0 = N - 1) := by omega
  have f3 : ¬ (N - 1 + 1 < N) := by omega
  have f4 : N - 1 + 1 = N := by omega
  refine ⟨?_, hL, ?_, ?_, cA, cB, ?_, ?_⟩
  · unfold Wf; advcases <;> omega
  · advcases <;> omega
  · advcases <;> omega
  · unfold ArrA
    advcases <;> apply arr_same hA <;> arrtac
  · unfold ArrB bump
    advcases <;> apply arr_set hB <;> arrtac

/-- Party B's coin for pair n in phase 1 keeps the invariant. -/
theorem inv_coinB (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 1) (c : Bool) :
    Inv N L { s with party := 2, aB := s.aB.set! (if c then s.n else 20 + s.n) L } := by
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, hb1, hb, cA, cB, hA, hB⟩ := h
  refine ⟨⟨hN2, hN, hn, by simp, by simp [h1]⟩, hL, hb1, fun _ => hb h1, cA, fun i => if i = s.n then c else cB i,
    ?_, ?_⟩
  · unfold ArrA; apply arr_same hA <;> arrtac
  · unfold ArrB; apply arr_set hB <;> cases c <;> arrtac

/-- Party A's coin for pair n in phase 1 keeps the invariant. -/
theorem inv_coinA (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 2) (c : Bool) :
    Inv N L { (if s.n + 1 < N then { s with party := 1, n := s.n + 1 } else { s with party := 1, phase := 2, n := 0 } : St)
      with bA := s.bA.set! (if c then s.n else 20 + s.n) L } := by
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, hb1, hb, cA, cB, hA, hB⟩ := h
  have hb' := hb h1
  by_cases hl : s.n + 1 < N
  · simp only [hl, ite_true]
    refine ⟨⟨hN2, hN, hl, by simp, by simp [h1]⟩, hL, hb1, fun _ => hb', fun i => if i = s.n then c else cA i, cB,
      ?_, ?_⟩
    · unfold ArrA; apply arr_set hA <;> cases c <;> arrtac
    · unfold ArrB; apply arr_same hB <;> arrtac
  · simp only [hl, ite_false]
    refine ⟨⟨hN2, hN, by simp; omega, by simp, by simp; omega⟩, hL, by simp; omega, by simp,
      fun i => if i = s.n then c else cA i, cB, ?_, ?_⟩
    · unfold ArrA; apply arr_set hA <;> cases c <;> arrtac
    · unfold ArrB; apply arr_same hB <;> arrtac

theorem inv_next (N L : Nat) (s : St) (h : Inv N L s) : ∀ pt ∈ next N L s, Inv N L pt.2 := by
  have hw := h.1
  obtain ⟨-, -, -, hp, hph⟩ := hw
  intro pt hpt
  unfold next at hpt
  by_cases h1 : s.phase = 1
  · rw [ite_t h1] at hpt
    rcases hp with hp | hp
    · rw [ite_t hp] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      rcases hpt with rfl | rfl
      · exact inv_coinB N L s h h1 hp true
      · exact inv_coinB N L s h h1 hp false
    · rw [ite_f (by omega)] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      rcases hpt with rfl | rfl
      · exact inv_coinA N L s h h1 hp true
      · exact inv_coinA N L s h h1 hp false
  rw [ite_f h1] at hpt
  by_cases h4 : s.phase = 4
  · rw [ite_t h4] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt; exact h
  rw [ite_f h4] at hpt
  have h23 : s.phase = 2 ∨ s.phase = 3 := by omega
  rcases hp with hp | hp
  · rw [ite_f (by omega)] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt; exact inv_recvB N L s h h23 hp
  · rw [ite_t hp] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt; exact inv_recvA N L s h h23 hp

theorem init_inv (N L : Nat) (hN2 : 2 ≤ N) (hN : N ≤ 20) (hL : 1 ≤ L) : Inv N L {} := by
  refine ⟨⟨hN2, hN, by simp; omega, by simp, by simp⟩, hL, by simp, by simp, fun _ => true, fun _ => true, ?_, ?_⟩
  all_goals
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [fstV, sndV, dA, dB, rA, rB]
    have : (Array.replicate 40 0)[i]! = 0 := by
      rw [getElem!_pos _ _ (by simp; omega)]; simp
    have h2 : (Array.replicate 40 0)[20 + i]! = 0 := by
      rw [getElem!_pos _ _ (by simp; omega)]; simp
    simp [this, h2]

/-! ## Who knows a pair -/

theorem knows_iff (L : Nat) (v : Array Nat) : knows L v = true ↔ ∃ i, i < 20 ∧ v[i]! = L ∧ v[20 + i]! = L := by
  simp [knows, List.any_eq_true]

theorem knows_of {L : Nat} {v : Array Nat} {j : Nat} (hj : j < 20) (h1 : v[j]! = L) (h2 : v[20 + j]! = L) :
    knows L v = true := (knows_iff L v).2 ⟨j, hj, h1, h2⟩

theorem not_knows {L : Nat} {v : Array Nat} (h : knows L v = false) {j : Nat} (hj : j < 20) :
    ¬ (v[j]! = L ∧ v[20 + j]! = L) := fun h' => by
  rw [knows_of hj h'.1 h'.2] at h; exact Bool.noConfusion h

/-- B knows A's secret of pair 0's second half: B's coin gave it the second half of pair 0. -/
def b0 (L : Nat) (v : Array Nat) : Bool := v[20]! == L
/-- A got a second half from its coins. -/
def a2 (N L : Nat) (v : Array Nat) : Bool := (List.range N).any fun i => v[20 + i]! == L

theorem a2_iff (N L : Nat) (v : Array Nat) : a2 N L v = true ↔ ∃ i, i < N ∧ v[20 + i]! = L := by
  simp [a2, List.any_eq_true]

theorem adv_bA (N L : Nat) (s : St) : (adv N L s).bA = s.bA := by
  unfold adv; split <;> (try split) <;> (try split) <;> (try split) <;> rfl
theorem adv_aB (N L : Nat) (s : St) : (adv N L s).aB = s.aB := by
  unfold adv; split <;> (try split) <;> (try split) <;> (try split) <;> rfl

theorem get_bump (L : Nat) (v : Array Nat) (k j : Nat) (hj : j < v.size) :
    (bump L v k)[j]! = if k = j then min (v[k]! + 1) L else v[j]! := get_set _ _ _ _ hj

set_option hygiene false in
macro "gather" : tactic => `(tactic| (
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  have fAn := arr_get hA (i := s.n) (by omega)
  have fBn := arr_get hB (i := s.n) (by omega)
  have fB0 := arr_get hB (i := 0) (by omega)
  have fA0 := arr_get hA (i := 0) (by omega)
  have nAn := not_knows nA (j := s.n) (by omega)
  have nBn := not_knows nB (j := s.n) (by omega)
  have nB0 := not_knows nB (j := 0) (by omega)
  have nA0 := not_knows nA (j := 0) (by omega)))

/-- When A comes to know a pair before B, it is in phase 2, B's coin gave it pair 0's first half, and A's
coins gave it a second half. -/
theorem learnA (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 2)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false)
    (hA' : knows L (bump L s.bA (half s + s.n)) = true) : s.phase = 2 ∧ b0 L s.aB = false ∧ a2 N L s.bA = true := by
  gather
  obtain ⟨i, hi, e1, e2⟩ := (knows_iff _ _).1 hA'
  rw [get_bump _ _ _ _ (by rw [hA.1]; omega)] at e1 e2
  have fAi := arr_get hA hi
  have nAi := not_knows nA hi
  have hbL : s.b ≤ L := by omega
  clear hA hB hA' hph
  rcases h23 with h2 | h3
  · refine ⟨h2, ?_, (a2_iff _ _ _).2 ⟨s.n, hn, ?_⟩⟩
    · simp only [b0, beq_eq_false_iff_ne]
      simp only [fstV, sndV, dA, dB, rA, rB, half, h2, hp] at *
      by_cases hin : s.n = i
      · subst hin; simp at *; grind
      · simp [hin] at *; grind
    · simp only [fstV, sndV, dA, dB, rA, rB, half, h2, hp] at *
      by_cases hin : s.n = i
      · subst hin; simp at *; grind
      · simp [hin] at *; grind
  · exfalso
    simp only [fstV, sndV, dA, dB, rA, rB, half, h3, hp] at *
    by_cases hin : s.n = i
    · subst hin; simp at *; grind
    · simp [hin] at *; grind

/-- Late in phase 2's last round, after A's turn, A knows a pair if its coins gave it a second half. -/
theorem knowsA_late (N L : Nat) (s : St) (h : Inv N L s) (h2 : s.phase = 2) (hp : s.party = 1) (hn1 : 1 ≤ s.n)
    (hbL : s.b = L) (ha : a2 N L s.bA = true) : knows L s.bA = true := by
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  obtain ⟨j, hj, ej⟩ := (a2_iff _ _ _).1 ha
  have fAj := arr_get hA (i := j) (by omega)
  refine knows_of (j := j) (by omega) ?_ ej
  simp only [fstV, sndV, dA, rA, h2, hp] at fAj
  grind

/-- When B comes to know a pair before A in phase 2, B's coin gave it pair 0's second half, or A's coins gave it
no second half. -/
theorem learnB (N L : Nat) (s : St) (h : Inv N L s) (h2 : s.phase = 2) (hp : s.party = 1)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false)
    (hB' : knows L (bump L s.aB (half s + s.n)) = true) (hb0 : b0 L s.aB = false) (ha : a2 N L s.bA = true) : False := by
  have late := knowsA_late N L s h h2 hp
  gather
  obtain ⟨i, hi, e1, e2⟩ := (knows_iff _ _).1 hB'
  rw [get_bump _ _ _ _ (by rw [hB.1]; omega)] at e1 e2
  have fBi := arr_get hB hi
  have nBi := not_knows nB hi
  have hbL : s.b ≤ L := by omega
  simp only [b0, beq_eq_false_iff_ne] at hb0
  clear hA hB hB' hph
  simp only [fstV, sndV, dA, dB, rA, rB, half, h2, hp] at *
  by_cases hin : s.n = i
  · subst hin; simp at *
    by_cases hn0 : s.n = 0
    · simp [hn0] at *; grind
    · have := late (by omega); grind
  · simp [hin] at *; grind

theorem get_set' (v : Array Nat) (k j a : Nat) (hk : k < v.size) :
    (v.set! k a)[j]! = if k = j then a else v[j]! := by
  by_cases hj : j < v.size
  · exact get_set v k j a hj
  · have hj' : ¬ j < (v.set! k a).size := by simpa using hj
    rw [getElem!_neg (v.set! k a) j hj', getElem!_neg v j hj, ite_f (by omega)]

theorem a2_set_lo (N L : Nat) (v : Array Nat) (k a : Nat) (hk : k < 20) (hv : v.size = 40) :
    a2 N L (v.set! k a) = a2 N L v := by
  simp only [a2]; congr 1; funext i; rw [get_set' _ _ _ _ (by omega), ite_f (by omega)]

theorem a2_bump_lo (N L : Nat) (v : Array Nat) (k : Nat) (hk : k < 20) (hv : v.size = 40) :
    a2 N L (bump L v k) = a2 N L v := a2_set_lo N L v k _ hk hv

theorem a2_set_hi (N L : Nat) (v : Array Nat) (n : Nat) (hn : n < N) (hN : N ≤ 20) (hv : v.size = 40) :
    a2 N L (v.set! (20 + n) L) = true :=
  (a2_iff _ _ _).2 ⟨n, hn, by rw [get_set' _ _ _ _ (by omega), ite_t rfl]⟩

theorem b0_set (L : Nat) (v : Array Nat) (k a : Nat) (hk : k ≠ 20) (hk' : k < 40) (hv : v.size = 40) :
    b0 L (v.set! k a) = b0 L v := by
  simp only [b0]; rw [get_set' _ _ _ _ (by omega), ite_f hk]

theorem b0_set20 (L : Nat) (v : Array Nat) (hv : v.size = 40) : b0 L (v.set! 20 L) = true := by
  simp only [b0]; rw [get_set' _ _ _ _ (by omega), ite_t rfl]; simp

theorem knows_set (L : Nat) (v : Array Nat) (k : Nat) (hk : k < v.size) (h : knows L v = true) :
    knows L (v.set! k L) = true := by
  obtain ⟨i, hi, e1, e2⟩ := (knows_iff _ _).1 h
  refine (knows_iff _ _).2 ⟨i, hi, ?_, ?_⟩ <;> rw [get_set' _ _ _ _ hk] <;> split <;> simp_all

theorem knows_bump (L : Nat) (v : Array Nat) (k : Nat) (hk : k < v.size) (h : knows L v = true) :
    knows L (bump L v k) = true := by
  obtain ⟨i, hi, e1, e2⟩ := (knows_iff _ _).1 h
  refine (knows_iff _ _).2 ⟨i, hi, ?_, ?_⟩ <;> unfold bump <;> rw [get_set' _ _ _ _ hk] <;> split <;>
    simp_all <;> omega

/-- No one knows a pair in phase 1, nor when phase 2 starts. -/
theorem nobody (N L : Nat) (s : St) (h : Inv N L s)
    (hs : s.phase = 1 ∨ s.phase = 2 ∧ s.party = 1 ∧ s.n = 0 ∧ s.b = 1) :
    knows L s.bA = false ∧ knows L s.aB = false := by
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  constructor <;> rw [Bool.eq_false_iff] <;> intro hk <;> obtain ⟨i, hi, e1, e2⟩ := (knows_iff _ _).1 hk
  · have := arr_get hA hi; simp only [fstV, sndV, dA, rA] at this; grind
  · have := arr_get hB hi; simp only [fstV, sndV, dB, rB] at this; grind

/-- Both know a pair in phase 4. -/
theorem everybody (N L : Nat) (s : St) (h : Inv N L s) (h4 : s.phase = 4) :
    knows L s.bA = true ∧ knows L s.aB = true := by
  obtain ⟨⟨hN2, hN, hn, -, hph⟩, hL, hb1, -, cA, cB, hA, hB⟩ := h
  have fA := arr_get hA (i := 0) (by omega)
  have fB := arr_get hB (i := 0) (by omega)
  simp only [fstV, sndV, dA, dB, h4] at fA fB
  exact ⟨knows_of (j := 0) (by omega) (by grind) (by grind), knows_of (j := 0) (by omega) (by grind) (by grind)⟩

/-! ## unfairA: the value of each state -/

def qA (N L : Nat) (s : St) : Rat := if a2 N L s.bA then 0 else (1 / 2) ^ (N - s.n)

/-- `P=? [ F !"knowA" & "knowB" ]` from each reachable state. -/
def xA (N L : Nat) (s : St) : Rat :=
  if (!knows L s.bA && knows L s.aB) then 1
  else if knows L s.bA || knows L s.aB then 0
  else if s.phase = 1 then
    (if 0 < s.n ∨ s.party = 2 then (if b0 L s.aB then 1 else qA N L s) else 1 / 2 + 1 / 2 * qA N L s)
  else if s.phase = 2 then (if b0 L s.aB || !a2 N L s.bA then 1 else 0)
  else 1

theorem xA_coinB (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 1) :
    xA N L s = 1 / 2 * xA N L { s with party := 2, aB := s.aB.set! s.n L }
      + (1 / 2 * xA N L { s with party := 2, aB := s.aB.set! (20 + s.n) L } + 0) := by
  have i1 : Inv N L { s with party := 2, aB := s.aB.set! s.n L } := inv_coinB N L s h h1 hp true
  have i2 : Inv N L { s with party := 2, aB := s.aB.set! (20 + s.n) L } := inv_coinB N L s h h1 hp false
  have k0 := nobody N L s h (Or.inl h1)
  have k1 := nobody N L _ i1 (Or.inl h1)
  have k2 := nobody N L _ i2 (Or.inl h1)
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, -, -, cA, cB, hA, hB⟩ := h
  simp only at k1 k2
  have e1 : b0 L (s.aB.set! s.n L) = b0 L s.aB := b0_set _ _ _ _ (by omega) (by omega) hB.1
  simp only [xA, qA, k0, k1, k2, e1, h1, hp]
  by_cases hn0 : s.n = 0
  · have e2 : b0 L (s.aB.set! (20 + s.n) L) = true := by rw [hn0]; exact b0_set20 _ _ hB.1
    have e3 : b0 L s.aB = false := by
      have := arr_get hB (i := 0) (by omega)
      simp only [sndV, dB, h1, hp, hn0] at this
      simp only [b0, beq_eq_false_iff_ne]; simp at this; omega
    simp [e2, e3, hn0]; grind
  · have e2 : b0 L (s.aB.set! (20 + s.n) L) = b0 L s.aB := b0_set _ _ _ _ (by omega) (by omega) hB.1
    have : 0 < s.n := by omega
    simp [e2, this]; grind

theorem half_pow (k : Nat) : (1 / 2 : Rat) ^ (k + 1) = 1 / 2 * (1 / 2) ^ k := by
  rw [Rat.pow_succ, Rat.mul_comm]

theorem xA_coinA (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 2) :
    let c : St := if s.n + 1 < N then { s with party := 1, n := s.n + 1 }
      else { s with party := 1, phase := 2, n := 0 }
    xA N L s = 1 / 2 * xA N L { c with bA := s.bA.set! s.n L }
      + (1 / 2 * xA N L { c with bA := s.bA.set! (20 + s.n) L } + 0) := by
  intro c
  have i1 : Inv N L { c with bA := s.bA.set! s.n L } := inv_coinA N L s h h1 hp true
  have i2 : Inv N L { c with bA := s.bA.set! (20 + s.n) L } := inv_coinA N L s h h1 hp false
  have k0 := nobody N L s h (Or.inl h1)
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, -, hb, cA, cB, hA, hB⟩ := h
  have hb1 := hb h1
  have e1 : a2 N L (s.bA.set! s.n L) = a2 N L s.bA := a2_set_lo _ _ _ _ _ (by omega) hA.1
  have e2 : a2 N L (s.bA.set! (20 + s.n) L) = true := a2_set_hi _ _ _ _ hn hN hA.1
  by_cases hl : s.n + 1 < N
  · have hc : c = { s with party := 1, n := s.n + 1 } := ite_t hl
    rw [hc] at i1 i2 ⊢
    have k1 := nobody N L _ i1 (Or.inl h1)
    have k2 := nobody N L _ i2 (Or.inl h1)
    simp only at k1 k2
    have hpow : (1 / 2 : Rat) ^ (N - s.n) = 1 / 2 * (1 / 2) ^ (N - (s.n + 1)) := by
      rw [show N - s.n = (N - (s.n + 1)) + 1 by omega, half_pow]
    simp only [xA, qA, k0, k1, k2, e1, e2, h1, hp]
    simp [hpow]
    cases b0 L s.aB <;> cases a2 N L s.bA <;> simp <;> grind
  · have hc : c = { s with party := 1, phase := 2, n := 0 } := ite_f hl
    rw [hc] at i1 i2 ⊢
    have k1 := nobody N L _ i1 (Or.inr ⟨rfl, rfl, rfl, hb1⟩)
    have k2 := nobody N L _ i2 (Or.inr ⟨rfl, rfl, rfl, hb1⟩)
    simp only at k1 k2
    have hpow : N - s.n = 1 := by omega
    simp only [xA, qA, k0, k1, k2, e1, e2, h1, hp, hpow]
    cases b0 L s.aB <;> cases a2 N L s.bA <;> simp <;> grind

theorem adv_phase_A (N L : Nat) (s : St) (hp : s.party = 2) : (adv N L s).phase = s.phase := by
  unfold adv; simp only [hp, ite_true]; split <;> rfl

theorem adv_phase_B (N L : Nat) (s : St) (hp : s.party = 1) :
    (adv N L s).phase = if s.n + 1 < N ∨ s.b < L then s.phase else if s.phase = 2 then 3 else 4 := by
  unfold adv
  by_cases a : s.n + 1 < N <;> by_cases b : s.b < L <;> by_cases c : s.phase = 2 <;> by_cases d : s.n = 0 <;>
    simp [hp, a, b, c, d] <;> (split <;> simp_all <;> omega)

theorem xA_recvA (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 2)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false) :
    xA N L s = 1 * xA N L { adv N L s with bA := bump L s.bA (half s + s.n) } + 0 := by
  have hn : s.n < 20 := by have := h.1; unfold Wf at this; omega
  have hv : s.bA.size = 40 := by obtain ⟨-, -, -, -, cA, cB, hA, hB⟩ := h; exact hA.1
  simp only [Rat.one_mul, Rat.add_zero]
  have eB := adv_aB N L s
  have eP := adv_phase_A N L s hp
  cases hk : knows L (bump L s.bA (half s + s.n))
  · rcases h23 with h2 | h3
    · have ea : a2 N L (bump L s.bA (half s + s.n)) = a2 N L s.bA :=
        a2_bump_lo _ _ _ _ (by simp [half, h2]; omega) hv
      simp [xA, nA, nB, hk, eB, eP, h2, ea]
    · simp [xA, nA, nB, hk, eB, eP, h3]
  · obtain ⟨h2, hb0, ha⟩ := learnA N L s h h23 hp nA nB hk
    simp [xA, nA, nB, hk, eB, h2, hb0, ha]

theorem xA_recvB (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 1)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false) :
    xA N L s = 1 * xA N L { adv N L s with aB := bump L s.aB (half s + s.n) } + 0 := by
  have i' := inv_recvB N L s h h23 hp
  have late := knowsA_late N L s h
  have hw := h.1
  obtain ⟨hN2, hN, hn, -, hph⟩ := hw
  have hv : s.aB.size = 40 := by obtain ⟨-, -, -, -, cA, cB, hA, hB⟩ := h; exact hB.1
  simp only [Rat.one_mul, Rat.add_zero]
  have eA := adv_bA N L s
  have eP := adv_phase_B N L s hp
  cases hk : knows L (bump L s.aB (half s + s.n))
  · by_cases hl : s.n + 1 < N ∨ s.b < L
    · rw [ite_t hl] at eP
      rcases h23 with h2 | h3
      · have eb : b0 L (bump L s.aB (half s + s.n)) = b0 L s.aB :=
          b0_set _ _ _ _ (by simp [half, h2]; omega) (by simp [half, h2]; omega) hv
        simp [xA, nA, nB, hk, eA, eP, h2, eb]
      · simp [xA, nA, nB, hk, eA, eP, h3]
    · rw [ite_f hl] at eP
      rcases h23 with h2 | h3
      · have ha : a2 N L s.bA = false := by
          cases ha : a2 N L s.bA
          · rfl
          · have := late h2 hp (by omega) (by omega) ha; rw [nA] at this; exact this.symm
        simp [xA, nA, nB, hk, eA, eP, h2, ha]
      · rw [ite_f (by omega)] at eP
        have := (everybody N L _ i' eP).2
        simp only at this; rw [this] at hk; exact Bool.noConfusion hk
  · rcases h23 with h2 | h3
    · have hor : (b0 L s.aB || !a2 N L s.bA) = true := by
        cases hb : b0 L s.aB <;> cases ha : a2 N L s.bA <;> simp
        exact learnB N L s h h2 hp nA nB hk hb ha
      simp [xA, nA, nB, hk, eA, h2, hor]
    · simp [xA, nA, nB, hk, eA, h3]

/-- Knowing a pair is never forgotten. -/
theorem mono (N L : Nat) (s : St) (h : Inv N L s) :
    ∀ pt ∈ next N L s, (knows L s.bA = true → knows L pt.2.bA = true) ∧
      (knows L s.aB = true → knows L pt.2.aB = true) := by
  have hw := h.1
  obtain ⟨-, hN, hn, hp, hph⟩ := hw
  obtain ⟨-, -, -, -, cA, cB, hA, hB⟩ := h
  have sA := hA.1
  have sB := hB.1
  intro pt hpt
  unfold next at hpt
  by_cases h1 : s.phase = 1
  · rw [ite_t h1] at hpt
    rcases hp with hp | hp
    · rw [ite_t hp] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      rcases hpt with rfl | rfl <;> exact ⟨id, knows_set _ _ _ (by omega)⟩
    · rw [ite_f (by omega)] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      by_cases hl : s.n + 1 < N
      · simp only [hl, ite_true] at hpt
        rcases hpt with rfl | rfl <;> exact ⟨knows_set _ _ _ (by omega), id⟩
      · simp only [hl, ite_false] at hpt
        rcases hpt with rfl | rfl <;> exact ⟨knows_set _ _ _ (by omega), id⟩
  rw [ite_f h1] at hpt
  by_cases h4 : s.phase = 4
  · rw [ite_t h4] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt; exact ⟨id, id⟩
  rw [ite_f h4] at hpt
  have hk : half s + s.n < 40 := by unfold half; split <;> omega
  rcases hp with hp | hp
  · rw [ite_f (by omega)] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt
    exact ⟨fun k => by simpa [adv_bA] using k, knows_bump _ _ _ (by omega)⟩
  · rw [ite_t hp] at hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    subst hpt
    exact ⟨knows_bump _ _ _ (by omega), fun k => by simpa [adv_aB] using k⟩

theorem wsum_zero (d : List (Rat × St)) (f : St → Rat) (h : ∀ pt ∈ d, f pt.2 = 0) : wsum d f = 0 := by
  induction d with
  | nil => rfl
  | cons pt d ih =>
    rw [wsum_cons, h pt (by simp), ih (fun q hq => h q (by simp [hq]))]; simp; exact Rat.add_zero 0

theorem fixedA (N L : Nat) (s : St) (h : Inv N L s) (hg : (!knows L s.bA && knows L s.aB) = false) :
    xA N L s = wsum (next N L s) (xA N L) := by
  have hm := mono N L s h
  have hw := h.1
  obtain ⟨-, -, -, hp, hph⟩ := hw
  by_cases hk : (knows L s.bA || knows L s.aB) = true
  · have kA : knows L s.bA = true := by
      cases ha : knows L s.bA <;> cases hb : knows L s.aB <;> simp_all
    have x0 : xA N L s = 0 := by simp [xA, hg, hk]
    rw [x0, wsum_zero]
    intro pt hpt
    have := (hm pt hpt).1 kA
    simp [xA, this]
  have nA : knows L s.bA = false := by cases ha : knows L s.bA <;> simp_all
  have nB : knows L s.aB = false := by cases ha : knows L s.aB <;> simp_all
  unfold next
  by_cases h1 : s.phase = 1
  · rw [ite_t h1]
    rcases hp with hp | hp
    · rw [ite_t hp]; exact xA_coinB N L s h h1 hp
    · rw [ite_f (by omega)]; exact xA_coinA N L s h h1 hp
  rw [ite_f h1]
  by_cases h4 : s.phase = 4
  · rw [ite_t h4]; simp [wsum]; exact (Rat.add_zero _).symm
  rw [ite_f h4]
  have h23 : s.phase = 2 ∨ s.phase = 3 := by omega
  rcases hp with hp | hp
  · rw [ite_f (by omega)]; exact xA_recvB N L s h h23 hp nA nB
  · rw [ite_t hp]; exact xA_recvA N L s h h23 hp nA nB

/-! ## The chain's frame and a ranking -/

theorem hh : (1 / 2 : Rat) ≤ 1 / 2 := by decide +kernel
theorem h1le : (1 / 2 : Rat) ≤ 1 := by decide +kernel
theorem hsum : (1 / 2 : Rat) + (1 / 2 + 0) = 1 := by decide +kernel

theorem weights (N L : Nat) (s : St) : ∀ pt ∈ next N L s, 1 / 2 ≤ pt.1 := by
  intro pt hpt
  unfold next at hpt
  split at hpt
  · split at hpt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt <;>
      rcases hpt with rfl | rfl <;> first | exact hh | exact h1le
  · split at hpt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt; subst hpt; first | exact hh | exact h1le
    · split at hpt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt <;> subst hpt <;> first | exact hh | exact h1le

theorem total (N L : Nat) (s : St) : wsum (next N L s) (fun _ => 1) = 1 := by
  unfold next
  split
  · split <;> simp [wsum] <;> exact hsum
  · split
    · simp [wsum]; exact Rat.add_zero 1
    · split <;> simp [wsum] <;> exact Rat.add_zero 1

theorem frame (N L : Nat) (goal : St → Bool) : Frame (chainOf Rat N L) goal (Inv N L) where
  closed := fun s hs _ => by rw [dist_eq N L s hs.1]; exact inv_next N L s hs
  nonneg := fun s hs _ pt hpt => by
    rw [dist_eq N L s hs.1] at hpt
    exact Rat.le_trans (by decide +kernel) (weights N L s pt hpt)
  total := fun s hs _ => by rw [dist_eq N L s hs.1]; exact total N L s

def pos (N : Nat) (s : St) : Nat := if s.party = 2 then 1 + s.n else if s.n = 0 then 0 else N + s.n

/-- The steps left until phase 4. -/
def rank (N L : Nat) (s : St) : Nat :=
  if s.phase = 1 then 2 * (L * (2 * N)) + (2 * N - (2 * s.n + (if s.party = 2 then 1 else 0)))
  else if s.phase = 4 then 0
  else (if s.phase = 2 then L * (2 * N) else 0) + (L - s.b) * (2 * N) + (2 * N - pos N s)

theorem rank_le (N L : Nat) (s : St) (_h : Inv N L s) : rank N L s ≤ 2 * (L * (2 * N)) + 2 * N := by
  have hm : (L - s.b) * (2 * N) ≤ L * (2 * N) := Nat.mul_le_mul_right _ (by omega)
  unfold rank; split <;> (try split) <;> (try split) <;> omega

theorem rank_lt (N L : Nat) (s : St) (h : Inv N L s) (h4 : s.phase ≠ 4) :
    ∀ pt ∈ next N L s, rank N L pt.2 < rank N L s := by
  obtain ⟨⟨hN2, hN, hn, hp, hph⟩, hL, hb1, hb, -⟩ := h
  have m1 : (L - 1) * (2 * N) + 2 * N = L * (2 * N) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have m0 : (L - L) * (2 * N) = 0 := by simp
  intro pt hpt
  unfold next at hpt
  by_cases h1 : s.phase = 1
  · rw [ite_t h1] at hpt
    have hb' := hb h1
    rcases hp with hp | hp
    · rw [ite_t hp] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      rcases hpt with rfl | rfl <;> simp [rank, h1, hp] <;> omega
    · rw [ite_f (by omega)] at hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
      by_cases hl : s.n + 1 < N
      · simp only [hl, ite_true] at hpt
        rcases hpt with rfl | rfl <;> simp [rank, h1, hp] <;> omega
      · simp only [hl, ite_false] at hpt
        rcases hpt with rfl | rfl <;> simp [rank, h1, hp, pos, hb'] <;> omega
  rw [ite_f h1, ite_f h4] at hpt
  have h23 : s.phase = 2 ∨ s.phase = 3 := by omega
  have hbL : s.b ≤ L := by omega
  have f1 : 1 < N := by omega
  have f2 : ¬ (0 = N - 1) := by omega
  have f3 : ¬ (N - 1 + 1 < N) := by omega
  have f4 : N - 1 + 1 = N := by omega
  split at hpt <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt <;> subst hpt <;>
    simp only [rank, adv, pos] <;>
    by_cases hl : s.n + 1 < N <;> by_cases h0 : s.n = 0 <;> by_cases hbl : s.b < L <;> rcases h23 with h | h <;>
    simp [hl, h0, hbl, h, f1, f2, f3, f4, *] <;>
    first
    | omega
    | (have : (L - s.b) * (2 * N) = (L - (s.b + 1)) * (2 * N) + 2 * N := by
         rw [← Nat.succ_mul]; congr 1; omega
       omega)

theorem exists_pos (d : List (Rat × St)) (f : St → Rat) (hw : ∀ pt ∈ d, 0 ≤ pt.1) (h : 0 < wsum d f) :
    ∃ pt ∈ d, 0 < f pt.2 := by
  induction d with
  | nil => exact absurd h (Rat.lt_irrefl)
  | cons pt d ih =>
    rw [wsum_cons] at h
    by_cases hp : 0 < f pt.2
    · exact ⟨pt, by simp, hp⟩
    · have hle : f pt.2 ≤ 0 := Rat.not_lt.mp hp
      have hm : pt.1 * f pt.2 ≤ pt.1 * 0 := Rat.mul_le_mul_of_nonneg_left hle (hw pt (by simp))
      rw [Rat.mul_zero] at hm
      obtain ⟨q, hq, hq'⟩ := ih (fun q hq => hw q (by simp [hq])) (by grind)
      exact ⟨q, by simp [hq], hq'⟩

theorem half_pow_bounds (k : Nat) : 0 ≤ (1 / 2 : Rat) ^ k ∧ (1 / 2 : Rat) ^ k ≤ 1 :=
  ⟨Rat.pow_nonneg (by decide +kernel), pow_le_one' (by decide +kernel) (by decide +kernel) k⟩

theorem init_a2 (N L : Nat) (hL : 1 ≤ L) : a2 N L (Array.replicate 40 0) = false := by
  cases h : a2 N L (Array.replicate 40 0)
  · rfl
  · obtain ⟨i, hi, e⟩ := (a2_iff _ _ _).1 h
    by_cases hj : 20 + i < 40
    · rw [getElem!_pos (Array.replicate 40 0) (20 + i) (by simpa using hj)] at e; simp at e; omega
    · rw [getElem!_neg (Array.replicate 40 0) (20 + i) (by simpa using hj)] at e; simp at e; omega

/-! ## unfairA for every N and L -/

abbrev goalA (L : Nat) : St → Bool := fun x => !kA L x && kB L x

theorem xA_bounds (N L : Nat) (s : St) : 0 ≤ xA N L s ∧ xA N L s ≤ 1 := by
  have hq : 0 ≤ qA N L s ∧ qA N L s ≤ 1 := by
    unfold qA; split
    · exact ⟨Rat.le_refl, by decide +kernel⟩
    · exact half_pow_bounds _
  unfold xA
  split
  · exact ⟨by decide +kernel, Rat.le_refl⟩
  split
  · exact ⟨Rat.le_refl, by decide +kernel⟩
  split
  · split
    · split
      · exact ⟨by decide +kernel, Rat.le_refl⟩
      · exact hq
    · constructor <;> grind
  split
  · split
    · exact ⟨by decide +kernel, Rat.le_refl⟩
    · exact ⟨Rat.le_refl, by decide +kernel⟩
  · exact ⟨by decide +kernel, Rat.le_refl⟩

def certA (N L : Nat) : Cert (chainOf Rat N L) (goalA L) (xA N L) :=
  Cert.ofRanks (Inv N L) (frame N L (goalA L))
    (fun s _ => (xA_bounds N L s).1) (fun s _ => (xA_bounds N L s).2)
    (fun s _ hg => by
      have hg' : (!knows L s.bA && knows L s.aB) = true := hg
      simp only [xA]; rw [ite_t hg'])
    (fun s hs hg => by rw [dist_eq N L s hs.1]; exact fixedA N L s hs hg)
    (rank N L) _ (rank_le N L) (1 / 2) (by decide +kernel) h1le
    (fun s hs hg hx => by
      rw [dist_eq N L s hs.1]
      have h4 : s.phase ≠ 4 := by
        intro h4
        have k := everybody N L s hs h4
        have : xA N L s = 0 := by simp [xA, k.1]
        rw [this] at hx; exact absurd hx (by decide +kernel)
      rw [fixedA N L s hs hg] at hx
      obtain ⟨pt, hpt, hpos⟩ := exists_pos _ _ (fun pt hpt => Rat.le_trans (by decide +kernel) (weights N L s pt hpt)) hx
      exact ⟨pt, hpt, weights N L s pt hpt, rank_lt N L s hs h4 pt hpt, Or.inr hpos⟩)

/-- `unfairA`, `P=? [ F !"knowA" & "knowB" ]`: B knows a pair while A does not with probability 1/2 + 2^-(N+1),
for every number of pairs N from 2 to 20 (the PRISM file's 20 commands per party) and every L. -/
theorem unfairA (N L : Nat) (hN2 : 2 ≤ N) (hN : N ≤ 20) (hL : 1 ≤ L) :
    ReachProb (chainOf Rat N L) (fun x => !kA L x && kB L x) {} (1 / 2 + (1 / 2) ^ (N + 1)) := by
  have hi := init_inv N L hN2 hN hL
  have := (certA N L).reachProb (s := {}) hi
  have k := nobody N L {} hi (Or.inl rfl)
  have e : xA N L {} = 1 / 2 + (1 / 2) ^ (N + 1) := by
    simp only at k
    simp only [xA, qA, k, init_a2 N L hL]
    simp
    rw [half_pow]
  rw [e] at this; exact this

/-! ## unfairB: the value of each state -/

def qB (N L : Nat) (s : St) : Rat := if a2 N L s.bA then 1 else 1 - (1 / 2) ^ (N - s.n)

/-- `P=? [ F !"knowB" & "knowA" ]` from each reachable state. -/
def xB (N L : Nat) (s : St) : Rat :=
  if (!knows L s.aB && knows L s.bA) then 1
  else if knows L s.bA || knows L s.aB then 0
  else if s.phase = 1 then
    (if 0 < s.n ∨ s.party = 2 then (if b0 L s.aB then 0 else qB N L s) else 1 / 2 * qB N L s)
  else if s.phase = 2 then (if !b0 L s.aB && a2 N L s.bA then 1 else 0)
  else 0

theorem xB_coinB (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 1) :
    xB N L s = 1 / 2 * xB N L { s with party := 2, aB := s.aB.set! s.n L }
      + (1 / 2 * xB N L { s with party := 2, aB := s.aB.set! (20 + s.n) L } + 0) := by
  have i1 : Inv N L { s with party := 2, aB := s.aB.set! s.n L } := inv_coinB N L s h h1 hp true
  have i2 : Inv N L { s with party := 2, aB := s.aB.set! (20 + s.n) L } := inv_coinB N L s h h1 hp false
  have k0 := nobody N L s h (Or.inl h1)
  have k1 := nobody N L _ i1 (Or.inl h1)
  have k2 := nobody N L _ i2 (Or.inl h1)
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, -, -, cA, cB, hA, hB⟩ := h
  simp only at k1 k2
  have e1 : b0 L (s.aB.set! s.n L) = b0 L s.aB := b0_set _ _ _ _ (by omega) (by omega) hB.1
  simp only [xB, qB, k0, k1, k2, e1, h1, hp]
  by_cases hn0 : s.n = 0
  · have e2 : b0 L (s.aB.set! (20 + s.n) L) = true := by rw [hn0]; exact b0_set20 _ _ hB.1
    have e3 : b0 L s.aB = false := by
      have := arr_get hB (i := 0) (by omega)
      simp only [sndV, dB, h1, hp, hn0] at this
      simp only [b0, beq_eq_false_iff_ne]; simp at this; omega
    simp [e2, e3, hn0]; grind
  · have e2 : b0 L (s.aB.set! (20 + s.n) L) = b0 L s.aB := b0_set _ _ _ _ (by omega) (by omega) hB.1
    have : 0 < s.n := by omega
    simp [e2, this]; grind

theorem xB_coinA (N L : Nat) (s : St) (h : Inv N L s) (h1 : s.phase = 1) (hp : s.party = 2) :
    let c : St := if s.n + 1 < N then { s with party := 1, n := s.n + 1 }
      else { s with party := 1, phase := 2, n := 0 }
    xB N L s = 1 / 2 * xB N L { c with bA := s.bA.set! s.n L }
      + (1 / 2 * xB N L { c with bA := s.bA.set! (20 + s.n) L } + 0) := by
  intro c
  have i1 : Inv N L { c with bA := s.bA.set! s.n L } := inv_coinA N L s h h1 hp true
  have i2 : Inv N L { c with bA := s.bA.set! (20 + s.n) L } := inv_coinA N L s h h1 hp false
  have k0 := nobody N L s h (Or.inl h1)
  obtain ⟨⟨hN2, hN, hn, -, -⟩, hL, -, hb, cA, cB, hA, hB⟩ := h
  have hb1 := hb h1
  have e1 : a2 N L (s.bA.set! s.n L) = a2 N L s.bA := a2_set_lo _ _ _ _ _ (by omega) hA.1
  have e2 : a2 N L (s.bA.set! (20 + s.n) L) = true := a2_set_hi _ _ _ _ hn hN hA.1
  by_cases hl : s.n + 1 < N
  · have hc : c = { s with party := 1, n := s.n + 1 } := ite_t hl
    rw [hc] at i1 i2 ⊢
    have k1 := nobody N L _ i1 (Or.inl h1)
    have k2 := nobody N L _ i2 (Or.inl h1)
    simp only at k1 k2
    have hpow : (1 / 2 : Rat) ^ (N - s.n) = 1 / 2 * (1 / 2) ^ (N - (s.n + 1)) := by
      rw [show N - s.n = (N - (s.n + 1)) + 1 by omega, half_pow]
    simp only [xB, qB, k0, k1, k2, e1, e2, h1, hp]
    simp [hpow]
    cases b0 L s.aB <;> cases a2 N L s.bA <;> simp <;> grind
  · have hc : c = { s with party := 1, phase := 2, n := 0 } := ite_f hl
    rw [hc] at i1 i2 ⊢
    have k1 := nobody N L _ i1 (Or.inr ⟨rfl, rfl, rfl, hb1⟩)
    have k2 := nobody N L _ i2 (Or.inr ⟨rfl, rfl, rfl, hb1⟩)
    simp only at k1 k2
    have hpow : N - s.n = 1 := by omega
    simp only [xB, qB, k0, k1, k2, e1, e2, h1, hp, hpow]
    cases b0 L s.aB <;> cases a2 N L s.bA <;> simp <;> grind

theorem xB_recvA (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 2)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false) :
    xB N L s = 1 * xB N L { adv N L s with bA := bump L s.bA (half s + s.n) } + 0 := by
  have hn : s.n < 20 := by have := h.1; unfold Wf at this; omega
  have hv : s.bA.size = 40 := by obtain ⟨-, -, -, -, cA, cB, hA, hB⟩ := h; exact hA.1
  simp only [Rat.one_mul, Rat.add_zero]
  have eB := adv_aB N L s
  have eP := adv_phase_A N L s hp
  cases hk : knows L (bump L s.bA (half s + s.n))
  · rcases h23 with h2 | h3
    · have ea : a2 N L (bump L s.bA (half s + s.n)) = a2 N L s.bA :=
        a2_bump_lo _ _ _ _ (by simp [half, h2]; omega) hv
      simp [xB, nA, nB, hk, eB, eP, h2, ea]
    · simp [xB, nA, nB, hk, eB, eP, h3]
  · obtain ⟨h2, hb0, ha⟩ := learnA N L s h h23 hp nA nB hk
    simp [xB, nA, nB, hk, eB, h2, hb0, ha]

theorem xB_recvB (N L : Nat) (s : St) (h : Inv N L s) (h23 : s.phase = 2 ∨ s.phase = 3) (hp : s.party = 1)
    (nA : knows L s.bA = false) (nB : knows L s.aB = false) :
    xB N L s = 1 * xB N L { adv N L s with aB := bump L s.aB (half s + s.n) } + 0 := by
  have i' := inv_recvB N L s h h23 hp
  have late := knowsA_late N L s h
  have hw := h.1
  obtain ⟨hN2, hN, hn, -, hph⟩ := hw
  have hv : s.aB.size = 40 := by obtain ⟨-, -, -, -, cA, cB, hA, hB⟩ := h; exact hB.1
  simp only [Rat.one_mul, Rat.add_zero]
  have eA := adv_bA N L s
  have eP := adv_phase_B N L s hp
  cases hk : knows L (bump L s.aB (half s + s.n))
  · by_cases hl : s.n + 1 < N ∨ s.b < L
    · rw [ite_t hl] at eP
      rcases h23 with h2 | h3
      · have eb : b0 L (bump L s.aB (half s + s.n)) = b0 L s.aB :=
          b0_set _ _ _ _ (by simp [half, h2]; omega) (by simp [half, h2]; omega) hv
        simp [xB, nA, nB, hk, eA, eP, h2, eb]
      · simp [xB, nA, nB, hk, eA, eP, h3]
    · rw [ite_f hl] at eP
      rcases h23 with h2 | h3
      · have ha : a2 N L s.bA = false := by
          cases ha : a2 N L s.bA
          · rfl
          · have := late h2 hp (by omega) (by omega) ha; rw [nA] at this; exact this.symm
        simp [xB, nA, nB, hk, eA, eP, h2, ha]
      · rw [ite_f (by omega)] at eP
        have := (everybody N L _ i' eP).2
        simp only at this; rw [this] at hk; exact Bool.noConfusion hk
  · rcases h23 with h2 | h3
    · have hand : (!b0 L s.aB && a2 N L s.bA) = false := by
        cases hb : b0 L s.aB <;> cases ha : a2 N L s.bA <;> simp
        exact learnB N L s h h2 hp nA nB hk hb ha
      simp [xB, nA, nB, hk, eA, h2, hand]
    · simp [xB, nA, nB, hk, eA, h3]

theorem fixedB (N L : Nat) (s : St) (h : Inv N L s) (hg : (!knows L s.aB && knows L s.bA) = false) :
    xB N L s = wsum (next N L s) (xB N L) := by
  have hm := mono N L s h
  have hw := h.1
  obtain ⟨-, -, -, hp, hph⟩ := hw
  by_cases hk : (knows L s.bA || knows L s.aB) = true
  · have kB : knows L s.aB = true := by
      cases ha : knows L s.bA <;> cases hb : knows L s.aB <;> simp_all
    have x0 : xB N L s = 0 := by simp [xB, hg, hk]
    rw [x0, wsum_zero]
    intro pt hpt
    have := (hm pt hpt).2 kB
    simp [xB, this]
  have nA : knows L s.bA = false := by cases ha : knows L s.bA <;> simp_all
  have nB : knows L s.aB = false := by cases ha : knows L s.aB <;> simp_all
  unfold next
  by_cases h1 : s.phase = 1
  · rw [ite_t h1]
    rcases hp with hp | hp
    · rw [ite_t hp]; exact xB_coinB N L s h h1 hp
    · rw [ite_f (by omega)]; exact xB_coinA N L s h h1 hp
  rw [ite_f h1]
  by_cases h4 : s.phase = 4
  · rw [ite_t h4]; simp [wsum]; exact (Rat.add_zero _).symm
  rw [ite_f h4]
  have h23 : s.phase = 2 ∨ s.phase = 3 := by omega
  rcases hp with hp | hp
  · rw [ite_f (by omega)]; exact xB_recvB N L s h h23 hp nA nB
  · rw [ite_t hp]; exact xB_recvA N L s h h23 hp nA nB

abbrev goalB (L : Nat) : St → Bool := fun x => !kB L x && kA L x

theorem xB_bounds (N L : Nat) (s : St) : 0 ≤ xB N L s ∧ xB N L s ≤ 1 := by
  have hq : 0 ≤ qB N L s ∧ qB N L s ≤ 1 := by
    unfold qB; split
    · exact ⟨by decide +kernel, Rat.le_refl⟩
    · have := half_pow_bounds (N - s.n); constructor <;> grind
  unfold xB
  split
  · exact ⟨by decide +kernel, Rat.le_refl⟩
  split
  · exact ⟨Rat.le_refl, by decide +kernel⟩
  split
  · split
    · split
      · exact ⟨Rat.le_refl, by decide +kernel⟩
      · exact hq
    · constructor <;> grind
  split
  · split
    · exact ⟨by decide +kernel, Rat.le_refl⟩
    · exact ⟨Rat.le_refl, by decide +kernel⟩
  · exact ⟨Rat.le_refl, by decide +kernel⟩

def certB (N L : Nat) : Cert (chainOf Rat N L) (goalB L) (xB N L) :=
  Cert.ofRanks (Inv N L) (frame N L (goalB L))
    (fun s _ => (xB_bounds N L s).1) (fun s _ => (xB_bounds N L s).2)
    (fun s _ hg => by
      have hg' : (!knows L s.aB && knows L s.bA) = true := hg
      simp only [xB]; rw [ite_t hg'])
    (fun s hs hg => by rw [dist_eq N L s hs.1]; exact fixedB N L s hs hg)
    (rank N L) _ (rank_le N L) (1 / 2) (by decide +kernel) h1le
    (fun s hs hg hx => by
      rw [dist_eq N L s hs.1]
      have h4 : s.phase ≠ 4 := by
        intro h4
        have k := everybody N L s hs h4
        have : xB N L s = 0 := by simp [xB, k.1, k.2]
        rw [this] at hx; exact absurd hx (by decide +kernel)
      rw [fixedB N L s hs hg] at hx
      obtain ⟨pt, hpt, hpos⟩ := exists_pos _ _ (fun pt hpt => Rat.le_trans (by decide +kernel) (weights N L s pt hpt)) hx
      exact ⟨pt, hpt, weights N L s pt hpt, rank_lt N L s hs h4 pt hpt, Or.inr hpos⟩)

/-- `unfairB`, `P=? [ F !"knowB" & "knowA" ]`: A knows a pair while B does not with probability 1/2 - 2^-(N+1),
for every number of pairs N from 2 to 20 and every L. -/
theorem unfairB (N L : Nat) (hN2 : 2 ≤ N) (hN : N ≤ 20) (hL : 1 ≤ L) :
    ReachProb (chainOf Rat N L) (fun x => !kB L x && kA L x) {} (1 / 2 - (1 / 2) ^ (N + 1)) := by
  have hi := init_inv N L hN2 hN hL
  have := (certB N L).reachProb (s := {}) hi
  have k := nobody N L {} hi (Or.inl rfl)
  have e : xB N L {} = 1 / 2 - (1 / 2) ^ (N + 1) := by
    simp only at k
    simp only [xB, qB, k, init_a2 N L hL]
    simp
    rw [half_pow]; grind
  rw [e] at this; exact this

/-- QVBS's values for N=5 (every L), and for N=10, beyond an explicit-state build. -/
theorem unfairA_5 (L : Nat) (hL : 1 ≤ L) :
    ReachProb (chainOf Rat 5 L) (fun x => !kA L x && kB L x) {} (33 / 64) := by
  have := unfairA 5 L (by decide) (by decide) hL
  rwa [show (1 / 2 + (1 / 2) ^ (5 + 1) : Rat) = 33 / 64 by decide +kernel] at this

theorem unfairB_5 (L : Nat) (hL : 1 ≤ L) :
    ReachProb (chainOf Rat 5 L) (fun x => !kB L x && kA L x) {} (31 / 64) := by
  have := unfairB 5 L (by decide) (by decide) hL
  rwa [show (1 / 2 - (1 / 2) ^ (5 + 1) : Rat) = 31 / 64 by decide +kernel] at this

theorem unfairA_10 (L : Nat) (hL : 1 ≤ L) :
    ReachProb (chainOf Rat 10 L) (fun x => !kA L x && kB L x) {} (1025 / 2048) := by
  have := unfairA 10 L (by decide) (by decide) hL
  rwa [show (1 / 2 + (1 / 2) ^ (10 + 1) : Rat) = 1025 / 2048 by decide +kernel] at this

/-- info: 'PrismExamples.Proofs.Egl.unfairA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unfairA
/-- info: 'PrismExamples.Proofs.Egl.unfairB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unfairB
/-- info: 'PrismExamples.Proofs.Egl.unfairA_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unfairA_5
/-- info: 'PrismExamples.Proofs.Egl.unfairB_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unfairB_5
/-- info: 'PrismExamples.Proofs.Egl.unfairA_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unfairA_10

end PrismExamples.Proofs.Egl
