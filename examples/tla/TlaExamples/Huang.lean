import TlaExamples.Model

/-! Transliterated from specifications/Huang of github.com/tlaplus/Examples (MIT licence):
Huang.tla with Procs = {P1, P2, P3, P4, L} (0 to 3 here, the leader L is 4). A dyadic rational of the
community module DyadicRationals is a reduced pair ⟨num, den⟩, Zero ⟨0, 1⟩ and One ⟨1, 1⟩; its Add and
Half reduce as that module does. -/

namespace TlaExamples.Huang
open LeanFM.Inductive

def procs : List Nat := [0, 1, 2, 3, 4]
def leader : Nat := 4

abbrev Dy := Nat × Nat

def reduce (p : Dy) : Dy := let g := Nat.gcd p.1 p.2; if g ≤ 1 then p else (p.1 / g, p.2 / g)
def zero : Dy := (0, 1)
def one : Dy := (1, 1)
def add (p q : Dy) : Dy :=
  if p = zero then q else
  let l := max p.2 q.2
  reduce (q.1 * (l / q.2) + p.1 * (l / p.2), l)
def half (p : Dy) : Dy := reduce (p.1, p.2 * 2)

structure St where
  active : List Bool
  weight : List Dy
  msgs : List (List Dy)

def removeAt (l : List α) (i : Nat) : List α := l.take i ++ l.drop (i + 1)

def rcv (s : St) (p : Nat) (activate : Bool) : List St :=
  (List.range s.msgs[p]!.length).map fun i =>
    { s with active := if activate then s.active.set p true else s.active,
             weight := s.weight.set p (add s.weight[p]! s.msgs[p]![i]!),
             msgs := s.msgs.set p (removeAt s.msgs[p]! i) }

def others : List Nat := procs.filter (· ≠ leader)

def spec : Search St where
  init := [⟨procs.map (· == leader), procs.map fun p => if p = leader then one else zero, procs.map fun _ => []⟩]
  actions :=
    [("SendMsg", fun s => procs.flatMap fun p => if !s.active[p]! then [] else
        procs.map fun q =>
          let w := half s.weight[p]!
          { s with weight := s.weight.set p w, msgs := s.msgs.set q (s.msgs[q]! ++ [w]) }),
     ("RcvMsg", fun s => others.flatMap fun p => rcv s p true),
     ("Idle", fun s => others.flatMap fun p => if !s.active[p]! then [] else
        [{ s with active := s.active.set p false, msgs := s.msgs.set leader (s.msgs[leader]! ++ [s.weight[p]!]),
                  weight := s.weight.set p zero }]),
     ("RcvLdr", fun s => rcv s leader false),
     ("IdleLdr", fun s => if s.active[leader]! then [{ s with active := s.active.set leader false }] else [])]
  key := fun s => s!"{s.active}|{s.weight}|{s.msgs}"

def isDyadic (r : Dy) : Bool := (List.range (r.2 + 1)).any fun i => 2 ^ i == r.2

def typeOK (s : St) : Bool :=
  s.msgs.all (·.all isDyadic) && s.weight.all isDyadic &&
    add (s.weight.foldl add zero) (s.msgs.foldl (fun acc m => add (m.foldl add zero) acc) zero) == one

def models : List Model :=
  [Model.ofSearch "Huang" "Huang.tla" "Huang.cfg" (tlc := some 81256) spec [("TypeOK", typeOK)]
    (constraint := fun s => s.weight.all (·.2 ≤ 8)) (deadlock := false)
    (note := "PROPERTIES Safe and Live (temporal) are not checked; ALIAS only prints traces")]

end TlaExamples.Huang
