import TlaExamples.Model

/-! Transliterated from specifications/YoYo of github.com/tlaplus/Examples (MIT licence):
YoYoNoPruning.tla and YoYoPruning.tla as MCYoYoNoPruning.tla and MCYoYoPruning.tla instantiate them
(Nodes == 1..5, Edges == {{1,2}, {1,5}, {3,4}, {3,5}, {4,5}}), and YoYoAllGraphs.tla with N = 5 (every
connected graph over the nodes is initial). Per-node values are lists indexed by the node, index 0
unused; sets are sorted lists. An "up" message's `prune` is always false without pruning. -/

namespace TlaExamples.YoYo
open LeanFM.Inductive

/-- Insert into a sorted list without duplicates. -/
def ins [Ord α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => match compare x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: ins x ys

def sorted [Ord α] (a : List α) : List α := a.foldl (fun acc x => ins x acc) []
def union [Ord α] (a b : List α) : List α := a.foldl (fun acc x => ins x acc) (sorted b)
def diff [BEq α] (a b : List α) : List α := a.filter fun x => !b.contains x

inductive Msg where
  | down (sndr val : Nat)
  | up (sndr : Nat) (yes prune : Bool)
  deriving DecidableEq, Repr, Ord

def Msg.isDown : Msg → Bool | .down .. => true | _ => false
def Msg.isUp : Msg → Bool | .up .. => true | _ => false
def Msg.sndr : Msg → Nat | .down s _ => s | .up s _ _ => s

structure St where
  active : List Bool
  phase : List Bool  -- true: "up", false: "down"
  incoming : List (List Nat)
  outgoing : List (List Nat)
  mailbox : List (List Msg)

def St.render (s : St) : String :=
  s!"{s.active}|{s.phase}|{s.incoming}|{s.outgoing}|{repr s.mailbox}"

inductive Kind where
  | leader | source | sink | internal
  deriving DecidableEq

def kind (s : St) (n : Nat) : Kind :=
  if s.incoming[n]!.isEmpty ∧ s.outgoing[n]!.isEmpty then .leader
  else if s.incoming[n]!.isEmpty then .source
  else if s.outgoing[n]!.isEmpty then .sink
  else .internal

def minL (l : List Nat) : Nat := l.foldl min (l.headD 0)

section
variable (nodes : List Nat) (pruning : Bool)

def initOf (edges : List (Nat × Nat)) : St :=
  let nbrs := fun n => edges.filterMap fun (a, b) => if a = n then some b else if b = n then some a else none
  { active := (0 :: nodes).map fun _ => true
    phase := (0 :: nodes).map fun _ => false
    incoming := (0 :: nodes).map fun n => sorted ((nbrs n).filter (· < n))
    outgoing := (0 :: nodes).map fun n => sorted ((nbrs n).filter (· > n))
    mailbox := (0 :: nodes).map fun _ => [] }

/-- Add `msg n` to the mailbox of each node in `to`. -/
def sendTo (mb : List (List Msg)) (to : List Nat) (msg : Nat → Msg) : List (List Msg) :=
  (List.range mb.length).map fun m => if to.contains m then ins (msg m) mb[m]! else mb[m]!

def down (s : St) (n : Nat) : List St :=
  if !s.active[n]! || s.phase[n]! then [] else
  match kind s n with
  | .source => [{ s with mailbox := sendTo s.mailbox s.outgoing[n]! (fun _ => .down n n),
                         phase := s.phase.set n true }]
  | .internal | .sink =>
    let downMsgs := s.mailbox[n]!.filter Msg.isDown
    if sorted (downMsgs.map Msg.sndr) ≠ s.incoming[n]! then [] else
    let mn := minL (downMsgs.filterMap fun | .down _ v => some v | _ => none)
    [{ s with mailbox := sendTo s.mailbox s.outgoing[n]! (fun _ => .down n mn),
              phase := s.phase.set n true }]
  | .leader => []

/-- Every function from `dom` choosing, for each `v`, one of `choices v`. -/
def choose : List Nat → (Nat → List Nat) → List (List (Nat × Nat))
  | [], _ => [[]]
  | v :: vs, choices => (choose vs choices).flatMap fun f => (choices v).map fun c => (v, c) :: f

def lookup (f : List (Nat × Nat)) (v : Nat) : Nat := (f.find? (·.1 = v)).map (·.2) |>.getD 0

def up (s : St) (n : Nat) : List St :=
  if !s.active[n]! || !s.phase[n]! then [] else
  let upMsgs := s.mailbox[n]!.filter Msg.isUp
  let noSndrs := sorted (upMsgs.filterMap fun | .up m false _ => some m | _ => none)
  let pruned := sorted (upMsgs.filterMap fun | .up m _ true => some m | _ => none)
  if sorted (upMsgs.map Msg.sndr) ≠ s.outgoing[n]! then [] else
  let s := { s with phase := s.phase.set n false }
  match kind s n with
  | .source =>
    [{ s with mailbox := s.mailbox.set n (diff s.mailbox[n]! upMsgs),
              incoming := s.incoming.set n (diff noSndrs pruned),
              outgoing := s.outgoing.set n (diff s.outgoing[n]! (union noSndrs pruned)) }]
  | .internal | .sink =>
    let inc := s.incoming[n]!
    let downMsgs := s.mailbox[n]!.filter fun | .down m _ => inc.contains m | _ => false
    let vals := downMsgs.filterMap fun | .down m v => some (m, v) | _ => none
    let valsRcvd := sorted (vals.map (·.2))
    let senders := fun v => inc.filter fun m => vals.contains (m, v)
    let valSent := fun m => ((vals.find? (·.1 = m)).map (·.2)).getD 0
    let mn := minL valsRcvd
    let minSndrs := sorted ((vals.filter (·.2 = mn)).map (·.1))
    let cleaned := fun (mb : List (List Msg)) => mb.set n (diff s.mailbox[n]! (upMsgs ++ downMsgs))
    if !pruning then
      if noSndrs.isEmpty then
        [{ s with mailbox := cleaned (sendTo s.mailbox inc fun m => .up n (minSndrs.contains m) false),
                  incoming := s.incoming.set n minSndrs,
                  outgoing := s.outgoing.set n (union s.outgoing[n]! (diff inc minSndrs)) }]
      else
        [{ s with mailbox := cleaned (sendTo s.mailbox inc fun _ => .up n false false),
                  incoming := s.incoming.set n noSndrs,
                  outgoing := s.outgoing.set n (union (diff s.outgoing[n]! noSndrs) inc) }]
    else
      let isLoneSink := kind s n == .sink && inc.length == 1
      let s := { s with active := s.active.set n !isLoneSink }
      (choose valsRcvd senders).map fun keep =>
        if noSndrs.isEmpty then
          { s with mailbox := cleaned (sendTo s.mailbox inc fun m =>
                      .up n (minSndrs.contains m) (m ≠ lookup keep (valSent m) || isLoneSink)),
                   incoming := s.incoming.set n (if isLoneSink then [] else [lookup keep mn]),
                   outgoing := s.outgoing.set n (union (diff s.outgoing[n]! pruned)
                      ((diff valsRcvd [mn]).map (lookup keep))) }
        else
          { s with mailbox := cleaned (sendTo s.mailbox inc fun m => .up n false (m ≠ lookup keep (valSent m))),
                   incoming := s.incoming.set n (diff noSndrs pruned),
                   outgoing := s.outgoing.set n (union (diff s.outgoing[n]! (union noSndrs pruned))
                      (valsRcvd.map (lookup keep))) }
  | .leader => []

def actions : List (String × (St → List St)) :=
  [("Down", fun s => nodes.flatMap (down s)), ("Up", fun s => nodes.flatMap (up pruning s))]

def typeOK (nbrs : Nat → List Nat) (s : St) : Bool :=
  nodes.all fun n =>
    (pruning || (s.incoming[n]!.all (nbrs n).contains && s.outgoing[n]!.all (nbrs n).contains)) &&
    let mb := s.mailbox[n]!
    mb.all fun msg => match msg with
      | .down m _ => s.outgoing[m]!.contains n && mb.all fun mm => !(mm.isDown && mm.sndr == m) || mm == msg
      | .up m _ _ => s.outgoing[n]!.contains m && mb.all fun mm => !(mm.isUp && mm.sndr == m) || mm == msg

def neighborInv (s : St) : Bool :=
  nodes.all fun m => nodes.all fun n =>
    s.outgoing[n]!.contains m ==
      (s.incoming[m]!.contains n ||
       (s.outgoing[m]!.contains n &&
          (s.mailbox[m]!.contains (.up n false false) || s.mailbox[n]!.contains (.up m false false))) ||
       (pruning && !s.incoming[m]!.contains n && !s.outgoing[m]!.contains n &&
          (s.mailbox[n]!.contains (.up m true true) || s.mailbox[n]!.contains (.up m false true))))

def termination (s : St) : Bool :=
  nodes.all fun n => (if n = minL nodes then kind s n == .leader else !s.active[n]!) && s.mailbox[n]!.isEmpty

def finishIffTerminated (s : St) : Bool :=
  ((actions nodes pruning).all fun (_, f) => (f s).isEmpty) == termination nodes s

end

def nodes5 : List Nat := [1, 2, 3, 4, 5]
def edges5 : List (Nat × Nat) := [(1, 2), (1, 5), (3, 4), (3, 5), (4, 5)]
def nbrs5 (n : Nat) : List Nat :=
  edges5.filterMap fun (a, b) => if a = n then some b else if b = n then some a else none

def noPruning : Search St := ⟨[initOf nodes5 edges5], actions nodes5 false, St.render⟩
def pruning : Search St := ⟨[initOf nodes5 edges5], actions nodes5 true, St.render⟩

/-- Whether the graph over `nodes` with `edges` is connected. -/
def connected (nodes : List Nat) (edges : List (Nat × Nat)) : Bool := Id.run do
  let mut seen := [nodes.headD 0]
  for _ in nodes do
    for (a, b) in edges do
      if seen.contains a && !seen.contains b then seen := b :: seen
      if seen.contains b && !seen.contains a then seen := a :: seen
  return seen.length == nodes.length

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subsets xs).flatMap fun s => [s, x :: s]

def allEdges5 : List (Nat × Nat) :=
  nodes5.flatMap fun a => (nodes5.filter (a < ·)).map fun b => (a, b)

def allGraphs : Search St :=
  ⟨((subsets allEdges5).filter (connected nodes5)).map (initOf nodes5), actions nodes5 true, St.render⟩

def models : List Model :=
  [Model.ofSearch "YoYo" "MCYoYoNoPruning.tla" "MCYoYoNoPruning.cfg" noPruning
      [("TypeOK", typeOK nodes5 false nbrs5), ("NeighborInv", neighborInv nodes5 false)] (manifest := some 60)
      (note := "PROPERTIES NoNewSource and Liveness (temporal) are not checked"),
   Model.ofSearch "YoYo" "MCYoYoPruning.tla" "MCYoYoPruning.cfg" pruning
      [("TypeOK", typeOK nodes5 true nbrs5), ("NeighborInv", neighborInv nodes5 true),
       ("FinishIffTerminated", finishIffTerminated nodes5 true)] (deadlock := false) (manifest := some 102)
      (note := "PROPERTY Liveness (temporal) is not checked"),
   Model.ofSearch "YoYo" "YoYoAllGraphs.tla" "YoYoAllGraphs.cfg" allGraphs
      [("TypeOK", typeOK nodes5 true nbrs5), ("NeighborInv", neighborInv nodes5 true),
       ("FinishIffTerminated", finishIffTerminated nodes5 true)] (deadlock := false) (manifest := some 26731)
      (note := "PROPERTY Liveness (temporal) is not checked")]

end TlaExamples.YoYo
