import TlaExamples.Model

/-! Transliterated from specifications/CheckpointCoordination of github.com/tlaplus/Examples (MIT
licence): CheckpointCoordination.tla as MCCheckpointCoordination.tla instantiates it (Node = {n1, n2, n3},
Majority = 2, LogIndex <- 1..3, CONSTRAINT OpenIndices /= {}, SYMMETRY Permutations(Node)), with the
correct ShouldReplaceLease and with MCCheckpointCoordinationFailure.cfg's IncorrectlyOptimizedShouldReplaceLease.
Nodes are 0, 1, 2 and `noNode` is 3; a log is a list (index 1 first); a lease is `some (node, counter)`. -/

namespace TlaExamples.CheckpointCoordination
open LeanFM.Inductive

def noNode : Nat := 3
def nodes : List Nat := [0, 1, 2]
def logIndex : List Nat := [1, 2, 3]
def majority : Nat := 2

structure St where
  up : List Bool
  /-- NetworkPath[src, dst] at `3 * src + dst`. -/
  path : List Bool
  leader : Nat
  log : List (List Nat)
  ec : List Nat
  lvp : List Nat
  lease : List (Option (Nat × Nat))
  canTake : List Bool
  taking : List Bool
  tc : Nat
  cpLog : List Nat
  cpCounter : Nat

def readLog (s : St) (n i : Nat) : Nat := if 1 ≤ i ∧ i ≤ s.log[n]!.length then s.log[n]![i - 1]! else noNode

def subSeq (l : List Nat) (m k : Nat) : List Nat := if k < m then [] else (l.drop (m - 1)).take (k + 1 - m)

def openIndices (s : St) : List Nat := logIndex.filter fun i => nodes.all fun n => readLog s n i = noNode

def firstOpen (s : St) : Nat := (openIndices s).headD 0

def connectedOneWay (s : St) (a b : Nat) : Bool := s.up[a]! && s.up[b]! && s.path[3 * a + b]!
def connected (s : St) (a b : Nat) : Bool := connectedOneWay s a b && connectedOneWay s b a

def haveQuorumFrom (s : St) (l : Nat) : Bool :=
  s.up[l]! && (nodes.filter fun n => connected s l n).length ≥ majority

def haveQuorum (s : St) : Bool := s.leader ≠ noNode && haveQuorumFrom s s.leader

def shouldReplace (incorrect : Bool) (s : St) (cl : Nat × Nat) : Bool :=
  cl.2 < s.tc || (connected s s.leader cl.1 && cl.2 < s.lvp[cl.1]!) || (incorrect && cl.1 == s.leader)

def setFlags (s : St) (n : Nat) : St :=
  { s with lvp := s.lvp.set n 1, lease := s.lease.set n none, canTake := s.canTake.set n false,
           taking := s.taking.set n false }

def pairs : List (Nat × Nat) := nodes.flatMap fun a => nodes.map fun b => (a, b)

def actions (incorrect : Bool) : List (String × (St → List St)) :=
  [("NodeFailure", fun s => nodes.map fun n =>
      { setFlags s n with up := s.up.set n false, leader := if n = s.leader then noNode else s.leader,
                          ec := s.ec.set n 1 }),
   ("NodeRecovery", fun s => nodes.filterMap fun n => if s.up[n]! then none else
      let c := s.cpCounter
      let l := s.log[n]!
      some { setFlags s n with up := s.up.set n true,
                               log := s.log.set n (subSeq s.cpLog 1 (c - 1) ++ subSeq l c l.length),
                               ec := s.ec.set n c }),
   ("NetworkFailure", fun s => pairs.filterMap fun (a, b) =>
      if a ≠ b then some { s with path := s.path.set (3 * a + b) false } else none),
   ("NetworkRecovery", fun s => pairs.map fun (a, b) => { s with path := s.path.set (3 * a + b) true }),
   ("ElectLeader", fun s => nodes.filterMap fun n =>
      if s.leader == noNode && s.up[n]! && !s.taking[n]! && haveQuorumFrom s n && s.ec[n]! == firstOpen s then
        some { s with leader := n, canTake := s.canTake.set n false } else none),
   ("SendReplicatedRequest", fun s => nodes.filterMap fun p =>
      let l := s.leader
      if haveQuorum s && l != p && connected s l p &&
          (match s.lease[l]! with | none => true | some cl => shouldReplace incorrect s cl) then
        let idx := firstOpen s
        some { s with
          log := nodes.map fun n => if connectedOneWay s l n then
              logIndex.map fun i => if i = idx then p else readLog s n i
            else s.log[n]!,
          lease := s.lease.set l (some (p, idx)) }
      else none),
   ("PropagateReplicatedRequest", fun s => pairs.filterMap fun (a, b) =>
      if connectedOneWay s a b then
        some { s with log := s.log.set b (logIndex.map fun i =>
          if readLog s b i ≠ noNode then readLog s b i else readLog s a i) }
      else none),
   ("ProcessReplicatedRequest", fun s => nodes.filterMap fun n =>
      let e := s.ec[n]!
      let req := readLog s n e
      let timedOut := decide (e < s.tc)
      if s.up[n]! && !s.taking[n]! && req != noNode then
        some { s with
          canTake := s.canTake.set n (s.leader ≠ n && n == req && !timedOut),
          lease := if n = s.leader then s.lease else s.lease.set n (if timedOut then none else some (req, e)),
          ec := s.ec.set n (e + 1) }
      else none),
   ("StartCheckpoint", fun s => nodes.filterMap fun n =>
      if s.canTake[n]! then some { s with taking := s.taking.set n true } else none),
   ("FinishCheckpoint", fun s => nodes.filterMap fun n =>
      if s.taking[n]! then
        some { s with lvp := s.lvp.set n s.ec[n]!, lease := s.lease.set n none,
                      canTake := s.canTake.set n false, taking := s.taking.set n false,
                      cpLog := subSeq s.log[n]! 1 (s.ec[n]! - 1), cpCounter := s.ec[n]! }
      else none),
   ("TriggerTimeout", fun s =>
      if nodes.any fun n => readLog s n s.tc ≠ noNode then
        let live (n : Nat) (b : Bool) : Bool := b && match s.lease[n]! with
          | some cl => decide (cl.2 > s.tc) | none => false
        [{ s with tc := s.tc + 1, canTake := nodes.map fun n => live n s.canTake[n]!,
                  taking := nodes.map fun n => live n s.taking[n]! }]
      else [])]

def init : St :=
  ⟨[true, true, true], List.replicate 9 true, noNode, List.replicate 3 [noNode, noNode, noNode], [1, 1, 1],
   [1, 1, 1], [none, none, none], [false, false, false], [false, false, false], 1, [noNode, noNode, noNode], 1⟩

def render (s : St) : String :=
  s!"{s.up}|{s.path}|{s.leader}|{s.log}|{s.ec}|{s.lvp}|{s.lease}|{s.canTake}|{s.taking}|{s.tc}|{s.cpLog}|{s.cpCounter}"

/-- The state with node `i` renamed `π[i]`. -/
def permute (π : List Nat) (s : St) : St :=
  let v (x : Nat) : Nat := if x < 3 then π[x]! else x
  let inv : List Nat := nodes.map fun j => (nodes.find? fun i => π[i]! = j).getD 0
  let byNode {α} (l : List α) [Inhabited α] : List α := inv.map fun i => l[i]!
  { up := byNode s.up,
    path := (nodes.flatMap fun a => nodes.map fun b => s.path[3 * inv[a]! + inv[b]!]!),
    leader := v s.leader,
    log := byNode (s.log.map (·.map v)),
    ec := byNode s.ec, lvp := byNode s.lvp,
    lease := byNode (s.lease.map (·.map fun (n, c) => (v n, c))),
    canTake := byNode s.canTake, taking := byNode s.taking, tc := s.tc,
    cpLog := s.cpLog.map v, cpCounter := s.cpCounter }

def perms : List (List Nat) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- SYMMETRY Permutations(Node): the least rendering over the six renamings. -/
def symKey (s : St) : String :=
  (perms.map fun π => render (permute π s)).foldl (fun a b => if b < a then b else a) (render s)

def spec (incorrect : Bool) : Search St where
  init := [init]
  actions := actions incorrect
  key := symKey

def typeInvariant (s : St) : Bool :=
  (s.leader ≤ noNode) && s.log.all (·.all (· ≤ noNode)) && s.ec.all (· ∈ logIndex) &&
  s.lvp.all (· ∈ logIndex) &&
  s.lease.all (fun o => match o with | some (n, c) => n < 3 && c ∈ logIndex | none => true) &&
  s.tc ∈ logIndex && s.cpLog.all (· ≤ noNode) && s.cpCounter ∈ logIndex

def safetyInvariant (s : St) : Bool :=
  let l := s.leader
  (l == noNode ||
    (!s.canTake[l]! && !s.taking[l]! &&
     (match s.lease[l]! with
      | none => nodes.all fun n => !s.canTake[n]! && !s.taking[n]!
      | some (ln, _) => nodes.all fun n => !(s.canTake[n]! || s.taking[n]!) || ln == n))) &&
  nodes.all (fun a => nodes.all fun b =>
    (!(s.canTake[a]! && s.canTake[b]!) || a == b) && (!(s.taking[a]! && s.taking[b]!) || a == b)) &&
  nodes.all (fun n =>
    (!s.taking[n]! || s.canTake[n]!) &&
    (!s.canTake[n]! || match s.lease[n]! with
      | none => false
      | some (ln, c) => ln == n && c ≥ s.tc)) &&
  logIndex.all fun i => nodes.all fun a => nodes.all fun b =>
    readLog s a i == noNode || readLog s b i == noNode || readLog s a i == readLog s b i

def invariants : List (String × (St → Bool)) :=
  [("TypeInvariant", typeInvariant), ("SafetyInvariant", safetyInvariant)]

def models : List Model :=
  [Model.ofSearch "CheckpointCoordination" "MCCheckpointCoordination.tla" "MCCheckpointCoordinationFailure.cfg" (result := "SafetyInvariant") (slow := true)
    (spec true) invariants (constraint := fun s => !(openIndices s).isEmpty)
    (note := "SYMMETRY NodeSymmetry as the least rendering over the six renamings of the nodes")]

end TlaExamples.CheckpointCoordination

-- not included: MCCheckpointCoordination.cfg: 901692 distinct states (TLC run here, no error), too large
-- for interpreted explore
