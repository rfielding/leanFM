import TlaExamples.Model

/-! Transliterated from specifications/chang_roberts of github.com/tlaplus/Examples (MIT licence):
ChangRoberts.tla (its PlusCal translation) as MCChangRoberts.tla instantiates it, N = 3 and
Id = [i ∈ 1..3 ↦ i]. Nodes are 1..N; pc is 0 (n0) or 1 (n1); state is 0 (cand), 1 (lost), 2 (won). -/

namespace TlaExamples.ChangRoberts
open LeanFM.Inductive

def N := 3
def nodes : List Nat := List.range' 1 N
def id (n : Nat) : Nat := n
def succ (n : Nat) : Nat := if n = N then 1 else n + 1

structure St where
  /-- Indexed by node - 1; each a sorted set. -/
  msgs : List (List Nat)
  pc : List Nat
  initiator : List Bool
  state : List Nat

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: ins x ys

def get (l : List α) (n : Nat) [Inhabited α] : α := l[n - 1]!
def upd (l : List α) (n : Nat) (f : α → α) [Inhabited α] : List α := l.set (n - 1) (f l[n - 1]!)

def n0 (self : Nat) (s : St) : List St :=
  if get s.pc self = 0 then
    let msgs := if get s.initiator self then upd s.msgs (succ self) (ins (id self)) else s.msgs
    [{ s with msgs, pc := s.pc.set (self - 1) 1 }]
  else []

def n1 (self : Nat) (s : St) : List St :=
  if get s.pc self = 1 then
    (get s.msgs self).map fun i =>
      let m' := upd s.msgs self (·.erase i)
      if get s.state self = 1 then { s with msgs := upd m' (succ self) (ins i) }
      else if i < id self then
        { s with state := s.state.set (self - 1) 1, msgs := upd m' (succ self) (ins i) }
      else if i = id self then { s with msgs := m', state := s.state.set (self - 1) 2 }
      else { s with msgs := m' }
  else []

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bools k).flatMap fun l => [false, true].map (· :: l)

def spec : Search St where
  init := (bools N).map fun ini =>
    ⟨nodes.map fun _ => [], nodes.map fun _ => 0, ini, ini.map fun b => if b then 0 else 1⟩
  actions := nodes.flatMap fun n => [(s!"n0({n})", n0 n), (s!"n1({n})", n1 n)]
  key := fun s => s!"{s.msgs}|{s.pc}|{s.initiator}|{s.state}"

def typeOK (s : St) : Bool :=
  s.pc.all (· ≤ 1) && s.msgs.all (·.all (fun x => x ∈ nodes.map id)) && s.state.all (· ≤ 2)

def correctness (s : St) : Bool :=
  nodes.all fun n => get s.state n ≠ 2 ||
    (get s.initiator n && (nodes.filter (· ≠ n)).all fun m =>
      get s.state m = 1 && (!get s.initiator m || id m > id n))

def models : List Model :=
  [Model.ofSearch "chang_roberts" "MCChangRoberts.tla" "MCChangRoberts.cfg" spec
    [("TypeOK", typeOK), ("Correctness", correctness)] (deadlock := false) (manifest := some 137)
    (note := "PROPERTY Liveness is not checked.")]

end TlaExamples.ChangRoberts
-- not included: APChangRoberts.cfg: a symbolic (Apalache) model
