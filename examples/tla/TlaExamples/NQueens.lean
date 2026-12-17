import TlaExamples.Model

/-! Transliterated from specifications/N-Queens of github.com/tlaplus/Examples (MIT licence):
Queens.tla and QueensPluscal.tla (its PlusCal translation), each as its toolbox's FourQueens/MC.tla
instantiates it (N = 4, the invariant NoSolutions added so that TLC shows a solution). A
placement is a list of columns; a set of placements is a sorted, duplicate-free list. -/

namespace TlaExamples.NQueens
open LeanFM.Inductive

abbrev Placement := List Nat

def norm (l : List Placement) : List Placement :=
  (l.eraseDups).mergeSort fun a b => toString a ≤ toString b

/-- `queens[i]`, rows counted from 1. -/
def at? (q : Placement) (i : Nat) : Int := (q.getD (i - 1) 0 : Int)

def attacks (q : Placement) (i j : Nat) : Bool :=
  at? q i = at? q j || at? q i - at? q j = (i : Int) - j || at? q j - at? q i = (i : Int) - j

def isSolution (q : Placement) : Bool :=
  (List.range' 1 (q.length - 1)).all fun i => (List.range' (i + 1) (q.length - i)).all fun j => !attacks q i j

/-- Every list of `len` values in 1 … n. -/
def allSeqs (n : Nat) : Nat → List Placement
  | 0 => [[]]
  | len + 1 => (allSeqs n len).flatMap fun q => (List.range' 1 n).map fun c => q ++ [c]

def solutions (n : Nat) : List Placement := norm ((allSeqs n n).filter isSolution)

/-- The extensions of `queens` by a queen that attacks none placed. -/
def exts (n : Nat) (queens : Placement) : List Placement :=
  let nxt := queens.length + 1
  let cols := (List.range' 1 n).filter fun c =>
    !(List.range' 1 queens.length).any fun i => attacks (queens ++ [c]) i nxt
  cols.map fun c => queens ++ [c]

/-- PlaceQueen's step for one partial solution `queens` of `todo`. -/
def place (n : Nat) (todo sols : List Placement) (queens : Placement) : List Placement × List Placement :=
  if queens.length + 1 = n then (todo.erase queens, norm (sols ++ exts n queens))
  else (norm (todo.erase queens ++ exts n queens), sols)

/-! ## Queens.tla -/

structure St where
  todo : List Placement
  sols : List Placement

def spec (n : Nat) : Search St where
  init := [⟨[[]], []⟩]
  actions := [("PlaceQueen", fun s => s.todo.map fun q => let (t, so) := place n s.todo s.sols q; ⟨t, so⟩)]
  key := fun s => s!"{s.todo}|{s.sols}"

def typeInvariant (n : Nat) (todo sols : List Placement) : Bool :=
  (todo ++ sols).all (·.all fun c => 1 ≤ c && c ≤ n) && todo.all (·.length < n) && sols.all (·.length = n)

def invariant (n : Nat) (todo sols : List Placement) : Bool :=
  let all := solutions n
  sols.all all.contains && (!todo.isEmpty || all.all sols.contains)

def invariants (n : Nat) : List (String × (St → Bool)) :=
  [("inv_129269484700018000", fun s => typeInvariant n s.todo s.sols),
   ("inv_129269484701019000", fun s => invariant n s.todo s.sols),
   ("NoSolutions", fun s => s.sols.isEmpty)]

/-! ## QueensPluscal.tla -/

structure PSt where
  todo : List Placement
  sols : List Placement
  done : Bool

def pcalSpec (n : Nat) : Search PSt where
  init := [⟨[[]], [], false⟩]
  actions :=
    [("nxtQ", fun s =>
        if s.done then []
        else if s.todo.isEmpty then [{ s with done := true }]
        else s.todo.map fun q => let (t, so) := place n s.todo s.sols q; ⟨t, so, false⟩),
     ("Terminating", fun s => if s.done then [s] else [])]
  key := fun s => s!"{s.todo}|{s.sols}|{if s.done then "Done" else "nxtQ"}"

def pcalInvariants (n : Nat) : List (String × (PSt → Bool)) :=
  [("inv_129269506135535000", fun s => typeInvariant n s.todo s.sols),
   ("inv_129269506136536000", fun s => invariant n s.todo s.sols),
   ("NoSolutions", fun s => s.sols.isEmpty)]

def models : List Model :=
  [Model.ofSearch "N-Queens" "Queens.toolbox/FourQueens/MC.tla" "Queens.toolbox/FourQueens/MC.cfg" (result := "NoSolutions")
    (spec 4) (invariants 4) (deadlock := false)
    (note := "inv_129269484700018000 is TypeInvariant and inv_129269484701019000 is Invariant, as MC.tla names them"),
   Model.ofSearch "N-Queens" "QueensPluscal.toolbox/FourQueens/MC.tla" "QueensPluscal.toolbox/FourQueens/MC.cfg" (result := "NoSolutions")
    (pcalSpec 4) (pcalInvariants 4)
    (note := "inv_129269506135535000 is TypeInvariant and inv_129269506136536000 is Invariant, as MC.tla names them; PROPERTY Termination (temporal) is not checked by explore")]

end TlaExamples.NQueens
