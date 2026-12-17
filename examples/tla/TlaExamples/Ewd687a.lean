import TlaExamples.Model

/-! Transliterated from specifications/ewd687a of github.com/tlaplus/Examples (MIT licence):
EWD687a.tla (Dijkstra and Scholten's termination detection) as MCEWD687a.tla instantiates it: processes
Leader, P1, P2, P3 (0 to 3), edges <<Leader, P1>>, <<P1, P2>>, <<P2, P1>>, <<P2, P3>> (0 to 3),
MaxCounter = 3. `upEdge[p]` is `none` for NotAnEdge. TreeWithRoot uses IsTreeWithRoot and Transpose of
the Graphs community module. -/

namespace TlaExamples.Ewd687a
open LeanFM.Inductive

def procs : List Nat := [0, 1, 2, 3]
def leader : Nat := 0
def edges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 1), (2, 3)]
def eids : List Nat := List.range edges.length
def inEdges (p : Nat) : List Nat := eids.filter fun e => edges[e]!.2 == p
def outEdges (p : Nat) : List Nat := eids.filter fun e => edges[e]!.1 == p

structure St where
  active : List Bool
  sentUnacked : List Nat
  rcvdUnacked : List Nat
  /-- upEdge for each process; the leader's entry stays `none` (it is outside the function's domain). -/
  upEdge : List (Option Nat)
  msgs : List Nat
  acks : List Nat

def inc (l : List Nat) (e : Nat) : List Nat := l.set e (l[e]! + 1)
def dec (l : List Nat) (e : Nat) : List Nat := l.set e (l[e]! - 1)

def neutral (s : St) (p : Nat) : Bool :=
  !s.active[p]! && (inEdges p).all (fun e => s.rcvdUnacked[e]! == 0) &&
    (outEdges p).all fun e => s.sentUnacked[e]! == 0

def actions : List (String × (St → List St)) :=
  [("SendMsg", fun s => procs.flatMap fun p => if !s.active[p]! then [] else
      (outEdges p).map fun e => { s with sentUnacked := inc s.sentUnacked e, msgs := inc s.msgs e }),
   ("SendAck", fun s => procs.flatMap fun p => (inEdges p).filterMap fun e =>
      let ok := s.rcvdUnacked[e]! > 0 &&
        (s.upEdge[p]! != some e || s.rcvdUnacked[e]! > 1 ||
          (!s.active[p]! && ((inEdges p).filter (· ≠ e)).all (fun d => s.rcvdUnacked[d]! == 0) &&
            (outEdges p).all fun d => s.sentUnacked[d]! == 0))
      if !ok then none else
        let t := { s with rcvdUnacked := dec s.rcvdUnacked e, acks := inc s.acks e }
        some { t with upEdge := if neutral t p then t.upEdge.set p none else t.upEdge }),
   ("RcvMsg", fun s => procs.flatMap fun p => (inEdges p).filterMap fun e =>
      if s.msgs[e]! > 0 then
        some { s with msgs := dec s.msgs e, rcvdUnacked := inc s.rcvdUnacked e,
                      active := s.active.set p true,
                      upEdge := if neutral s p then s.upEdge.set p (some e) else s.upEdge }
      else none),
   ("RcvAck", fun s => procs.flatMap fun p => (outEdges p).filterMap fun e =>
      if s.acks[e]! > 0 then some { s with acks := dec s.acks e, sentUnacked := dec s.sentUnacked e }
      else none),
   ("Idle", fun s => procs.filterMap fun p =>
      if s.active[p]! then some { s with active := s.active.set p false } else none)]

def spec : Search St where
  init := [⟨procs.map (· == leader), [0, 0, 0, 0], [0, 0, 0, 0], [none, none, none, none], [0, 0, 0, 0],
            [0, 0, 0, 0]⟩]
  actions := actions
  key := fun s => s!"{s.active}|{s.sentUnacked}|{s.rcvdUnacked}|{s.upEdge}|{s.msgs}|{s.acks}"

def stateConstraint (s : St) : Bool :=
  eids.all fun e => s.msgs[e]! < 3 && s.acks[e]! < 3 && s.sentUnacked[e]! < 3 && s.rcvdUnacked[e]! < 3

def typeOK (s : St) : Bool :=
  procs.all fun p => p == leader || match s.upEdge[p]! with
    | none => true
    | some e => edges[e]!.2 == p

def countersConsistent (s : St) : Bool :=
  eids.all fun e => s.sentUnacked[e]! == s.rcvdUnacked[e]! + s.acks[e]! + s.msgs[e]!

/-- The parent of p in the up-edge tree, if p has an up edge. -/
def parent (s : St) (p : Nat) : Option Nat := (s.upEdge[p]!).map fun e => edges[e]!.1

/-- IsTreeWithRoot(Transpose([edge |-> E, node |-> N]), Leader) /\ every non-leader node is not neutral. -/
def treeWithRoot (s : St) : Bool :=
  let nodes := leader :: procs.filter fun p => (parent s p).isSome
  let edgesIn := procs.all fun p => match parent s p with
    | none => true
    | some q => nodes.contains q
  -- following parents from n reaches the leader within |N| steps
  let reaches (n : Nat) : Bool := Id.run do
    let mut cur := n
    for _ in [0:nodes.length] do
      if cur == leader then return true
      match parent s cur with
      | some q => cur := q
      | none => return false
    return cur == leader
  edgesIn && nodes.all reaches && (nodes.filter (· ≠ leader)).all fun n => !neutral s n

def dt1Inv (s : St) : Bool := !neutral s leader || (procs.filter (· ≠ leader)).all (neutral s)

def models : List Model :=
  [Model.ofSearch "ewd687a" "MCEWD687a.tla" "MCEWD687a.cfg" (tlc := some 18028) spec
    [("TypeOK", typeOK), ("CountersConsistent", countersConsistent), ("TreeWithRoot", treeWithRoot),
     ("DT1Inv", dt1Inv)] (constraint := stateConstraint) (deadlock := false)
    (note := "PROPERTY DT2 is not checked; TLC's count is from a run with a stand-in Graphs module (see the end of the file)")]

/-! TLC here lacks the Graphs community module; its count, 18028 states with no error, was taken from a
copy of MCEWD687a with a stand-in Graphs module (Transpose and IsTreeWithRoot over simple paths) and
without PROPERTY DT2. -/

end TlaExamples.Ewd687a
