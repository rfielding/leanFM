import LeanFM.ProbabilisticExact
import Lean.Meta.Eval
import Lean.Elab.Term

/-! # Table: a certificate checked over numbered states, in parts

`check` over a list of states compares whole states in every lookup, which runs the kernel out of memory
for a few hundred states. Here a family numbers its states (`Enc`: `code`, and `decode` undoing it) and the
reachable set is a search tree of numbers (`Tr`), found while elaborating (`tree%`) and needing no trust,
since a state missing from it fails the check of its predecessor; the check runs in parts (`checkPart`), so
the kernel holds one part's work at a time, and `reachProb_of_parts` joins them. Proofs/Brp.lean and
Proofs/Crowds.lean use it. -/


namespace PrismExamples.Proofs.Table
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact

/-- A set of numbers as a binary search tree: the kernel finds one with a few comparisons of numbers, where
a list of states compares whole states. -/
inductive Tr where
  | leaf
  | node (l : Tr) (k : Nat) (r : Tr)

namespace Tr

def contains : Tr → Nat → Bool
  | leaf, _ => false
  | node l k r, c => if c < k then l.contains c else if k < c then r.contains c else true

def insert : Tr → Nat → Tr
  | leaf, c => node leaf c leaf
  | node l k r, c => if c < k then node (l.insert c) k r else if k < c then node l k (r.insert c) else node l k r

def toList : Tr → List Nat
  | leaf => []
  | node l k r => l.toList ++ k :: r.toList

theorem contains_mem : ∀ {t : Tr} {c : Nat}, t.contains c = true → c ∈ t.toList
  | leaf, _, h => by simp [contains] at h
  | node l k r, c, h => by
    simp only [contains] at h
    simp only [toList, List.mem_append, List.mem_cons]
    split at h
    · exact Or.inl (contains_mem h)
    · split at h
      · exact Or.inr (Or.inr (contains_mem h))
      · exact Or.inr (Or.inl (by omega))

end Tr

/-- A numbering of states: `decode` undoes `code` on every state `ok` admits. -/
structure Enc (σ : Type) where
  code : σ → Nat
  decode : Nat → σ
  ok : σ → Bool
  dec : ∀ s, ok s = true → decode (code s) = s

variable {σ : Type}

/-- The numbering given by `code` and `decode`, admitting the states `decode` gives back: one comparison
of states per lookup. -/
def Enc.of [DecidableEq σ] (code : σ → Nat) (decode : Nat → σ) : Enc σ where
  code := code
  decode := decode
  ok := fun s => decide (decode (code s) = s)
  dec := fun _ h => of_decide_eq_true h

/-- The states a set of numbers covers: admitted, and their number in the set. -/
def Enc.mem (E : Enc σ) (T : Tr) (s : σ) : Bool := E.ok s && T.contains (E.code s)

/-- The states reached from the queue, by number, expanding at most `fuel` states and none of `goal`. It
only proposes, and runs while elaborating (`tree%`): `checkPart` accepts or rejects what it finds. -/
def explore (C : ChainOf Rat σ) (goal : σ → Bool) (E : Enc σ) : Nat → List Nat → Tr → Tr
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, c :: queue, seen =>
    let s := E.decode c
    if goal s then explore C goal E fuel queue seen else
    let (new, seen) := (dist C s).foldl (fun (acc : List Nat × Tr) pt =>
      let k := E.code pt.2
      if acc.2.contains k then acc else (acc.1 ++ [k], acc.2.insert k)) ([], seen)
    explore C goal E fuel (queue ++ new) seen

/-- The states reached from `s0`, by number. -/
def reached (C : ChainOf Rat σ) (goal : σ → Bool) (E : Enc σ) (s0 : σ) (fuel : Nat := 1000000) : Tr :=
  explore C goal E fuel [E.code s0] (Tr.leaf.insert (E.code s0))

/-- `checkState` over a set of numbers: successors are looked up by number. -/
def checkStateT (C : ChainOf Rat σ) (goal : σ → Bool) (E : Enc σ) (T : Tr) (x : σ → Rat) (rank : σ → Nat)
    (q : Rat) (s : σ) : Bool :=
  let d := dist C s
  let xs := x s
  decide (0 ≤ xs) && decide (xs ≤ 1) &&
  (if goal s then decide (xs = 1) else
    d.all (fun pt => E.mem T pt.2 && decide (0 ≤ pt.1)) &&
    decide (wsum d (fun _ => 1) = 1) && decide (xs = wsum d x) &&
    (!decide (0 < xs) || d.any fun pt =>
      decide (q ≤ pt.1) && decide (rank pt.2 < rank s) && (goal pt.2 || decide (0 < x pt.2))))

/-- The states of the set whose number leaves `j` modulo `k`, checked: one of `k` parts, each its own
`decide +kernel`, so that the kernel holds one part's work at a time. -/
def checkPart (C : ChainOf Rat σ) (goal : σ → Bool) (E : Enc σ) (T : Tr) (x : σ → Rat) (rank : σ → Nat)
    (q : Rat) (k j : Nat) : Bool :=
  (T.toList.filter (· % k == j)).all fun c => checkStateT C goal E T x rank q (E.decode c)

/-- `q` a probability, `s0` in the set, and its value `v`. -/
def checkInit (E : Enc σ) (T : Tr) (x : σ → Rat) (q : Rat) (s0 : σ) (v : Rat) : Bool :=
  decide (0 < q) && decide (q ≤ 1) && E.mem T s0 && decide (x s0 = v)

theorem rank_le (E : Enc σ) (T : Tr) (rank : σ → Nat) (s : σ) (h : E.mem T s = true) :
    rank s ≤ maxRank (fun c => rank (E.decode c)) T.toList := by
  simp only [Enc.mem, Bool.and_eq_true] at h
  have := le_maxRank (fun c => rank (E.decode c)) (Tr.contains_mem h.2)
  rwa [E.dec s h.1] at this

/-- A set of states every part of which `checkPart` accepted, with values `x` and ranks, proves PRISM's
`P=? [F goal]` from `s0`. -/
theorem reachProb_of_parts {C : ChainOf Rat σ} {goal : σ → Bool} {E : Enc σ} {T : Tr} {x : σ → Rat}
    {rank : σ → Nat} {q : Rat} {s0 : σ} {v : Rat} (k : Nat) (hk : 0 < k)
    (hparts : ∀ j, j < k → checkPart C goal E T x rank q k j = true)
    (hinit : checkInit E T x q s0 v = true) : ReachProb C goal s0 v := by
  simp only [checkInit, Bool.and_eq_true, decide_eq_true_eq] at hinit
  obtain ⟨⟨⟨hq0, hq1⟩, hm0⟩, hv⟩ := hinit
  have hall : ∀ c ∈ T.toList, checkStateT C goal E T x rank q (E.decode c) = true := by
    intro c hc
    have h := hparts (c % k) (Nat.mod_lt _ hk)
    simp only [checkPart, List.all_eq_true, List.mem_filter, beq_iff_eq] at h
    exact h c ⟨hc, rfl⟩
  have hst : ∀ s, E.mem T s = true → checkStateT C goal E T x rank q s = true := by
    intro s hs
    simp only [Enc.mem, Bool.and_eq_true] at hs
    have := hall _ (Tr.contains_mem hs.2)
    rwa [E.dec s hs.1] at this
  have hs : ∀ s, E.mem T s = true → 0 ≤ x s ∧ x s ≤ 1 ∧ (goal s = true → x s = 1) ∧
      (goal s = false → (∀ pt ∈ dist C s, E.mem T pt.2 = true ∧ 0 ≤ pt.1) ∧
        wsum (dist C s) (fun _ => 1) = 1 ∧ x s = wsum (dist C s) x ∧
        (0 < x s → ∃ pt ∈ dist C s, q ≤ pt.1 ∧ rank pt.2 < rank s ∧ (goal pt.2 = true ∨ 0 < x pt.2))) := by
    intro s hS
    have h := hst s hS
    simp only [checkStateT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    refine ⟨h0, h1, fun hg => ?_, fun hg => ?_⟩
    · simpa [hg] using h2
    · simp only [hg, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.any_eq_true] at h2
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
      refine ⟨fun pt hpt => h3 pt hpt, h4, h5, fun hx => ?_⟩
      rcases h6 with h6 | ⟨pt, hpt, ⟨hqp, hr⟩, hgt⟩
      · exact absurd hx h6
      · exact ⟨pt, hpt, hqp, hr, hgt⟩
  let c := Cert.ofRanks (C := C) (goal := goal) (x := x) (fun s => E.mem T s = true)
    ⟨fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.1,
     fun s hS hg pt h => ((hs s hS).2.2.2 hg).1 pt h |>.2,
     fun s hS hg => ((hs s hS).2.2.2 hg).2.1⟩
    (fun s hS => (hs s hS).1) (fun s hS => (hs s hS).2.1) (fun s hS hg => (hs s hS).2.2.1 hg)
    (fun s hS hg => ((hs s hS).2.2.2 hg).2.2.1) rank _ (rank_le E T rank) q hq0 hq1
    (fun s hS hg hx => ((hs s hS).2.2.2 hg).2.2.2 hx)
  have := c.reachProb (s := s0) hm0
  rwa [hv] at this

/-- The numbers in increasing order as a balanced tree. -/
def Tr.ofSorted (l : List Nat) : Tr :=
  go l.length l.toArray 0 l.length
where
  go : Nat → Array Nat → Nat → Nat → Tr
    | 0, _, _, _ => .leaf
    | fuel + 1, a, lo, hi =>
      if lo < hi then
        let m := (lo + hi) / 2
        .node (go fuel a lo m) a[m]! (go fuel a (m + 1) hi)
      else .leaf

open Lean in
/-- A tree as a term: its numbers are literals. -/
def Tr.toExpr : Tr → Expr
  | .leaf => mkConst ``Tr.leaf
  | .node l k r => mkApp3 (mkConst ``Tr.node) l.toExpr (mkRawNatLit k) r.toExpr

open Lean Elab Term Meta in
/-- `tree% t` runs `t : Tr` while elaborating and puts the tree it gives, balanced, in its place, as
literals: the kernel then reads the set instead of searching for it. What the set contains needs no trust:
`checkPart` accepts or rejects it. -/
elab "tree% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Tr)
  let e ← instantiateMVars e
  let v ← unsafe evalExpr Tr (mkConst ``Tr) e
  return (Tr.ofSorted v.toList).toExpr

end PrismExamples.Proofs.Table
