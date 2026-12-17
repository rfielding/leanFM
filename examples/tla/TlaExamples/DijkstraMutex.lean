import TlaExamples.Model

/-! Transliterated from specifications/dijkstra-mutex of github.com/tlaplus/Examples (MIT licence):
DijkstraMutex.tla (the PlusCal translation) as its toolbox's LSpec-model/MC.tla instantiates it
(Proc = {p1, p2, p3}, model values, numbered 0 … 2 here). -/

namespace TlaExamples.DijkstraMutex
open LeanFM.Inductive

inductive Pc where
  | li0 | li1 | li2 | li3a | li3b | li3c | li3d | li4a | li4b | cs | li5 | li6 | ncs
  deriving DecidableEq, Repr

/-- A process's `temp`: defaultInitValue, a process (Li3a), or a set of processes (Li4a). -/
inductive Temp where
  | dflt
  | proc (p : Nat)
  | set (ps : List Nat)
  deriving DecidableEq, Repr

structure St where
  b : List Bool
  c : List Bool
  k : Nat
  pc : List Pc
  temp : List Temp

def spec (n : Nat) : Search St :=
  let pcOf (s : St) (p : Nat) := s.pc.getD p .ncs
  let go (s : St) (p : Nat) (l : Pc) : St := { s with pc := s.pc.set p l }
  let step (p : Nat) (s : St) : List St :=
    match pcOf s p with
    | .li0 => [go { s with b := s.b.set p false } p .li1]
    | .li1 => [go s p (if s.k ≠ p then .li2 else .li4a)]
    | .li2 => [go { s with c := s.c.set p true } p .li3a]
    | .li3a => [go { s with temp := s.temp.set p (.proc s.k) } p .li3b]
    | .li3b =>
      let t := match s.temp.getD p .dflt with | .proc q => q | _ => 0
      [go s p (if s.b.getD t false then .li3c else .li3d)]
    | .li3c => [go { s with k := p } p .li3d]
    | .li3d => [go s p .li1]
    | .li4a =>
      let others := (List.range n).filter (· ≠ p)
      [go { s with c := s.c.set p false, temp := s.temp.set p (.set others) } p .li4b]
    | .li4b =>
      let t := match s.temp.getD p .dflt with | .set ps => ps | _ => []
      if t.isEmpty then [go s p .cs]
      else t.map fun j =>
        go { s with temp := s.temp.set p (.set (t.erase j)) } p (if !s.c.getD j true then .li1 else .li4b)
    | .cs => [go s p .li5]
    | .li5 => [go { s with c := s.c.set p true } p .li6]
    | .li6 => [go { s with b := s.b.set p true } p .ncs]
    | .ncs => [go s p .li0]
  { init := (List.range n).map fun k =>
      ⟨List.replicate n true, List.replicate n true, k, List.replicate n .li0, List.replicate n .dflt⟩
    actions := (List.range n).map fun p => (s!"P({p})", step p)
    key := fun s => s!"{s.b}|{s.c}|{s.k}|{repr s.pc}|{repr s.temp}" }

def invariants (n : Nat) : List (String × (St → Bool)) :=
  [("inv_1293897152959430000", fun s =>
      (List.range n).all fun i => (List.range n).all fun j =>
        i = j || !(s.pc.getD i .ncs = .cs && s.pc.getD j .ncs = .cs))]

def models : List Model :=
  [Model.ofSearch "dijkstra-mutex" "DijkstraMutex.toolbox/LSpec-model/MC.tla"
    "DijkstraMutex.toolbox/LSpec-model/MC.cfg" (tlc := some 90882) (spec 3) (invariants 3)
    (note := "inv_1293897152959430000 is MutualExclusion, as MC.tla names it; PROPERTY DeadlockFreedom (temporal) is not checked by explore")]

end TlaExamples.DijkstraMutex

-- not included: DijkstraMutex.toolbox/Safety-4-processors/MC.cfg: 33,288,512 distinct states (its MC.out), too large for explore
