import TlaExamples.Model

/-! Transliterated from specifications/barriers of github.com/tlaplus/Examples (MIT licence):
Barrier.tla and the PlusCal translation in Barriers.tla, both with N = 6. Processes are numbered
from 0; a Barriers label `aK` is the number `K`, a Barrier label `b0`/`b1` is `false`/`true`. -/

namespace TlaExamples.Barriers
open LeanFM.Inductive

def n : Nat := 6
def procs : List Nat := List.range n

/-! ## Barrier -/

def barrier : Search (List Bool) where
  init := [procs.map fun _ => false]
  actions :=
    [("b0", fun pc => procs.filterMap fun p => if !pc[p]! then some (pc.set p true) else none),
     ("b1", fun pc => if pc.all id then [procs.map fun _ => false] else [])]
  key := fun pc => s!"{pc}"

/-! ## Barriers -/

structure St where
  pc : List Nat
  lock : Nat
  gate1 : Nat
  gate2 : Nat
  rdv : Int

/-- Process `p` at label `a{l}` steps; `f` gives the new state with pc unchanged, or none. -/
def step (l : Nat) (f : St → Nat → Option (St × Nat)) : St → List St := fun s =>
  procs.filterMap fun p =>
    if s.pc[p]! = l then (f s p).map fun (t, l') => { t with pc := s.pc.set p l' } else none

def spec : Search St where
  init := [⟨procs.map fun _ => 0, 1, 0, 0, 0⟩]
  actions :=
    [("a0", step 0 fun s _ => some (s, 1)),
     ("a1", step 1 fun s _ => if s.lock = 1 then some ({ s with lock := 0 }, 2) else none),
     ("a2", step 2 fun s _ => some ({ s with rdv := s.rdv + 1 }, 3)),
     ("a3", step 3 fun s _ => some (s, if s.rdv = n then 4 else 5)),
     ("a4", step 4 fun s _ => some ({ s with gate1 := s.gate1 + n }, 5)),
     ("a5", step 5 fun s _ => some ({ s with lock := 1 }, 6)),
     ("a6", step 6 fun s _ => if s.gate1 > 0 then some ({ s with gate1 := s.gate1 - 1 }, 7) else none),
     ("a7", step 7 fun s _ => if s.lock = 1 then some ({ s with lock := 0 }, 8) else none),
     ("a8", step 8 fun s _ => some ({ s with rdv := s.rdv - 1 }, 9)),
     ("a9", step 9 fun s _ => some (s, if s.rdv = 0 then 10 else 11)),
     ("a10", step 10 fun s _ => some ({ s with gate2 := s.gate2 + n }, 11)),
     ("a11", step 11 fun s _ => some ({ s with lock := 1 }, 12)),
     ("a12", step 12 fun s _ => if s.gate2 > 0 then some ({ s with gate2 := s.gate2 - 1 }, 0) else none)]
  key := fun s => s!"{s.pc}|{s.lock}|{s.gate1}|{s.gate2}|{s.rdv}"

def atL (s : St) (p : Nat) (ls : List Nat) : Bool := ls.contains s.pc[p]!
def count (s : St) (ls : List Nat) : Nat := (procs.filter fun p => atL s p ls).length
def some' (s : St) (ls : List Nat) : Bool := procs.any fun p => atL s p ls

def typeOK (s : St) : Bool := (s.lock == 0 || s.lock == 1) && s.pc.all (· ≤ 12)

def lockcs : List Nat := [2, 3, 4, 5, 8, 9, 10, 11]

def lockInv (s : St) : Bool :=
  count s lockcs ≤ 1 && (!some' s lockcs || s.lock == 0)

def inv (s : St) : Bool :=
  s.gate1 ≤ n && s.gate2 ≤ n &&
  s.rdv == (count s [3, 4, 5, 6, 7, 8] : Int) &&
  (s.gate1 == 0 || some' s [5, 6]) &&
  (s.gate2 == 0 || some' s [11, 12]) &&
  (s.gate1 == 0 || s.gate2 == 0) &&
  (!some' s [0, 1, 2, 3, 4] || !some' s [7, 8, 9, 10]) &&
  (!some' s [7, 8, 9, 10] || !some' s [0, 1, 2, 3, 4]) &&
  s.gate1 ≤ count s [0, 1, 2, 3, 4, 5, 6] &&
  (!some' s [0, 1, 2, 3, 4] || s.gate1 == 0) &&
  (procs.all fun p => !atL s p [4] || (s.rdv == (n : Int) && procs.all fun q => p == q || atL s q [6])) &&
  s.gate2 ≤ count s [7, 8, 9, 10, 11, 12] &&
  (!some' s [7, 8, 9, 10] || s.gate2 == 0) &&
  (procs.all fun p => !atL s p [10] || (s.rdv == 0 && procs.all fun q => p == q || atL s q [12]))

def flushInv (s : St) : Bool :=
  (s.gate1 == 0 || s.gate1 == count s [0, 1, 2, 3, 4, 5, 6]) &&
  (s.gate2 == 0 || s.gate2 == count s [7, 8, 9, 10, 11, 12])

def models : List Model :=
  [Model.ofSearch "barriers" "Barrier.tla" "Barrier.cfg" barrier
      [("TypeOK", fun pc => pc.length == n)] (manifest := some 64)
      (note := "PROPERTY BarrierProperty (temporal) is not checked"),
   Model.ofSearch "barriers" "Barriers.tla" "Barriers.cfg" spec
      [("TypeOK", typeOK), ("LockInv", lockInv), ("Inv", inv), ("FlushInv", flushInv)] (manifest := some 29279)
      (note := "PROPERTY BSpec (refinement of Barrier, temporal) is not checked")]

end TlaExamples.Barriers
