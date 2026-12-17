import TlaExamples.Model

/-! Transliterated from specifications/spanning of github.com/tlaplus/Examples (MIT licence):
spanning.tla as MC_spanning.tla instantiates it: Proc = {1, 2, 3}, root = 1, nbrs = {⟨1,2⟩, ⟨1,3⟩};
NoPrnt is 0. Next's stuttering disjunct is the action Stutter (a self-loop, so TLC finds no
deadlock). -/

namespace TlaExamples.Spanning
open LeanFM.Inductive

def procs : List Nat := [1, 2, 3]
def root := 1
def nbrs : List (Nat × Nat) := [(1, 2), (1, 3)]

structure St where
  prnt : List Nat
  rpt : List Bool
  /-- A sorted set of pairs. -/
  msg : List (Nat × Nat)

def insP (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) then x :: y :: ys else if x = y then y :: ys else y :: insP x ys

def prnt (s : St) (i : Nat) : Nat := s.prnt[i - 1]!
def canSend (s : St) (i j : Nat) : Bool := (i, j) ∈ nbrs && (i = root || prnt s i ≠ 0)

def step (i j : Nat) (s : St) : List St :=
  if i ≠ root ∧ prnt s i = 0 ∧ (j, i) ∈ s.msg then [{ s with prnt := s.prnt.set (i - 1) j }]
  else
    (procs.filterMap fun k =>
      if canSend s i k && (i, k) ∉ s.msg then some { s with msg := insP (i, k) s.msg } else none) ++
    (if prnt s i ≠ 0 ∧ !s.rpt[i - 1]! then [{ s with rpt := s.rpt.set (i - 1) true }] else []) ++
    [s]

def spec : Search St where
  init := [⟨procs.map fun _ => 0, procs.map fun _ => false, []⟩]
  actions := procs.flatMap fun i => procs.map fun j => (s!"Next({i},{j})", step i j)
  key := fun s => s!"{s.prnt}|{s.rpt}|{s.msg}"

def typeOK (s : St) : Bool :=
  procs.all fun i => prnt s i = 0 || (i, prnt s i) ∈ nbrs

def sntMsg (s : St) : Bool :=
  procs.all fun i => !(i ≠ root && prnt s i = 0) || procs.all fun j => (i, j) ∉ s.msg

def models : List Model :=
  [Model.ofSearch "spanning" "MC_spanning.tla" "MC_spanning.cfg" (result := "TypeOK") spec
    [("TypeOK", typeOK), ("SntMsg", sntMsg)]]

end TlaExamples.Spanning
-- not included: APspanning.cfg: a symbolic (Apalache) model
