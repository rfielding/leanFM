import TlaExamples.Model

/-! Transliterated from specifications/FiniteMonotonic of github.com/tlaplus/Examples (MIT licence):
CRDT.tla as MCCRDT.tla checks it and ReplicatedLog.tla as MCReplicatedLog.tla checks it (Node =
{n1, n2, n3}, Transaction = {tx1, tx2}; nodes and transactions numbered from 0), with Next replaced by
ReductionNext. An action composition `A \cdot Reduction` is each successor of `A` followed by the
reduction. DistributedReplicatedLog.tla as MCDistributedReplicatedLog.tla checks it (Servers =
{n1, n2, n3}, Values = {v}, Lag = 3): with one value a log is its length. -/

namespace TlaExamples.FiniteMonotonic
open LeanFM.Inductive

def nodes : List Nat := [0, 1, 2]

/-! ## CRDT -/

/-- `counter[n][o]`. -/
abbrev Counter := List (List Nat)

def increment (c : Counter) (n : Nat) : Counter := c.set n (c[n]!.set n (c[n]![n]! + 1))

def gossip (c : Counter) (n o : Nat) : Counter := c.set o (nodes.map fun v => max c[n]![v]! c[o]![v]!)

def reduceC (c : Counter) : Counter :=
  let m := (c.flatten).foldl min (c[0]![0]!)
  c.map (·.map (· - m))

def crdt : Search Counter where
  init := [nodes.map fun _ => nodes.map fun _ => 0]
  actions :=
    [("Increment", fun c => nodes.map (increment c)),
     ("Gossip", fun c => nodes.flatMap fun n => nodes.map (gossip c n)),
     ("IncrementAndReduction", fun c => nodes.map fun n => reduceC (increment c n)),
     ("GossipAndReduction", fun c => nodes.flatMap fun n => nodes.map fun o => reduceC (gossip c n o))]
  key := fun c => s!"{c}"

def crdtSafety (c : Counter) : Bool := nodes.all fun n => nodes.all fun o => c[n]![n]! ≥ c[o]![n]!

/-! ## ReplicatedLog -/

structure Log where
  log : List Nat
  executed : List Nat

def txs : List Nat := [0, 1]

def writeTx (s : Log) (n tx : Nat) : List Log :=
  if s.executed[n]! = s.log.length then [⟨s.log ++ [tx], s.executed.set n (s.executed[n]! + 1)⟩] else []

def executeTx (s : Log) (n : Nat) : List Log :=
  if s.executed[n]! < s.log.length then [{ s with executed := s.executed.set n (s.executed[n]! + 1) }] else []

def reduceL (s : Log) : Log :=
  let m := s.executed.foldl min (s.executed.headD 0)
  ⟨s.log.drop m, s.executed.map (· - m)⟩

def replicatedLog : Search Log where
  init := [⟨[], nodes.map fun _ => 0⟩]
  actions :=
    [("ExecuteTx", fun s => nodes.flatMap (executeTx s)),
     ("ExecuteTxAndReduction", fun s => nodes.flatMap fun n => (executeTx s n).map reduceL),
     ("WriteTx", fun s => nodes.flatMap fun n => txs.flatMap (writeTx s n)),
     ("WriteTxAndReduction", fun s => nodes.flatMap fun n => txs.flatMap fun tx => (writeTx s n tx).map reduceL)]
  key := fun s => s!"{s.log}|{s.executed}"

/-! ## DistributedReplicatedLog -/

def lag : Nat := 3

/-- `cLogs[s]`, each log of the one value `v` given by its length. -/
abbrev Logs := List Nat

def copy (c : Logs) (i : Nat) : List Logs :=
  nodes.flatMap fun j => if c[j]! > c[i]! then
    let l := c[j]! - c[i]!
    ((List.range 2).map (l - 1 + ·)).filter (· ≤ l) |>.eraseDups |>.map fun k => c.set i (c[i]! + k) else []

def extend (c : Logs) (i : Nat) : List Logs :=
  if nodes.all fun j => c[j]! ≤ c[i]! then
    let bound := lag - (nodes.map fun j => c[i]! - c[j]!).foldl max 0
    (List.range (bound + 1)).map fun k => c.set i (c[i]! + k)
  else []

/-- VIEW DropCommonPrefix: the logs without their longest common prefix. -/
def dropCommonPrefix (c : Logs) : Logs := let m := c.foldl min (c.headD 0); c.map (· - m)

def distributedLog : Search Logs where
  init := [[0, 0, 0]]
  actions := [("Copy", fun c => nodes.flatMap (copy c)), ("Extend", fun c => nodes.flatMap (extend c))]
  key := fun c => s!"{dropCommonPrefix c}"

def models : List Model :=
  [Model.ofSearch "FiniteMonotonic" "MCCRDT.tla" "MCCRDT.cfg" crdt
      [("TypeOK", fun c => c.length == 3 && c.all (·.length == 3)), ("Safety", crdtSafety)]
      (constraint := fun c => nodes.all fun n => c[n]![n]! ≤ 3) (manifest := some 25000)
      (note := "PROPERTY Convergence (temporal) is not checked"),
   Model.ofSearch "FiniteMonotonic" "MCReplicatedLog.tla" "MCReplicatedLog.cfg" replicatedLog
      [("TypeOK", fun s => s.log.all txs.contains), ("Safety", fun s => s.executed.all (· ≤ s.log.length))]
      (constraint := fun s => s.log.length < 5 && s.executed.all fun e => s.log.length - e < 5)
      (manifest := some 1363) (note := "PROPERTY Convergence (temporal) is not checked"),
   Model.ofSearch "FiniteMonotonic" "MCDistributedReplicatedLog.tla" "MCDistributedReplicatedLog.cfg" (tlc := some 37) (result := "liveness") distributedLog
      [("TypeOK", fun c => c.length == 3),
       ("BoundedLag", fun c => nodes.all fun i => nodes.all fun j => c[i]! - c[j]! ≤ lag)]
      (note := "VIEW DropCommonPrefix rendered in key; PROPERTIES AllExtending and InSync (temporal) are not checked (TLC finds InSync violated, a liveness failure, after 37 distinct states)")]

end TlaExamples.FiniteMonotonic
