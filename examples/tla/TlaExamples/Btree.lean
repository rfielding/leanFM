import TlaExamples.Model

/-! Transliterated from specifications/btree of github.com/tlaplus/Examples (MIT licence):
kvstore.tla (the key-value store the B-tree refines), with Keys = {"A", "B", "C"} and Vals = {X, Y, Z},
and btree.tla as MCbtree.tla bounds it (Keys = 1..4, Nodes = 1..8, MaxOccupancy = 2, Vals = {x, y, z}).
A CHOOSE over the nodes or keys takes the least that qualifies, as TLC does over 1..N. -/

namespace TlaExamples.Btree
open LeanFM.Inductive

/-! ## kvstore -/

namespace Kv

/-- ret: 0 is NIL, 1..3 the values, 4 "ok", 5 "error", 6 MISSING. The dict holds 1..3 or 6. -/
def nil : Nat := 0
def ok : Nat := 4
def err : Nat := 5
def missing : Nat := 6

structure St where
  /-- "NIL", "get", "insert", "delete" or "update". -/
  op : String
  /-- The empty list is NIL. -/
  args : List Nat
  ret : Nat
  dict : List Nat
  working : Bool

def keys : List Nat := [0, 1, 2]
def vals : List Nat := [1, 2, 3]

def req (s : St) (op : String) (args : List Nat) : List St :=
  if s.working then [] else [{ s with op, args, ret := nil, working := true }]

def spec : Search St where
  init := [⟨"NIL", [], nil, [missing, missing, missing], false⟩]
  actions :=
    [("Req", fun s => keys.flatMap fun k =>
        req s "get" [k] ++ req s "delete" [k] ++
        vals.flatMap fun v => req s "insert" [k, v] ++ req s "update" [k, v]),
     ("GetResp", fun s => if s.op = "get" then
        [{ s with ret := s.dict[s.args[0]!]!, working := false }] else []),
     ("InsertResp", fun s => if s.op = "insert" ∧ s.working then
        let k := s.args[0]!
        let absent := s.dict[k]! = missing
        [{ s with dict := if absent then s.dict.set k s.args[1]! else s.dict,
                  ret := if absent then ok else err, working := false }] else []),
     ("UpdateResp", fun s => if s.op = "update" then
        let k := s.args[0]!
        let present := s.dict[k]! ≠ missing
        [{ s with ret := if present then ok else err,
                  dict := if present then s.dict.set k s.args[1]! else s.dict, working := false }]
        else []),
     ("DeleteResp", fun s => if s.op = "delete" then
        [{ s with ret := ok, working := false, dict := s.dict.set s.args[0]! missing }] else [])]
  key := fun s => s!"{s.op},{s.args},{s.ret},{s.dict},{s.working}"

def typeOK (s : St) : Bool :=
  (s.args.isEmpty || s.args.length = 1 || s.args.length = 2) &&
  s.dict.all (· ∈ [1, 2, 3, missing]) && s.ret ≤ missing

end Kv

/-! ## btree -/

def maxKey : Nat := 4
def maxNode : Nat := 8
def maxOccupancy : Nat := 2
/-- NIL among the nodes, and NIL among the values. -/
def nilN : Nat := 0

def nodes : List Nat := (List.range maxNode).map (· + 1)
def keys : List Nat := (List.range maxKey).map (· + 1)
def vals : List Nat := [1, 2, 3]

/-- The states READY .. UPDATE_LEAF. -/
inductive Phase where
  | ready | getValue | findLeafToAdd | whichToSplit | addToLeaf
  | splitLeaf | splitInner | splitRootLeaf | splitRootInner | updateLeaf
  deriving BEq, Repr

def Phase.code : Phase → Nat
  | .ready => 0 | .getValue => 1 | .findLeafToAdd => 2 | .whichToSplit => 3 | .addToLeaf => 4
  | .splitLeaf => 5 | .splitInner => 6 | .splitRootLeaf => 7 | .splitRootInner => 8 | .updateLeaf => 9

/-- ret: 0 is NIL, 1..3 the values, 4 "ok", 5 "error", 6 MISSING. -/
def retOk : Nat := 4
def retErr : Nat := 5
def retMissing : Nat := 6

/-- Functions over Nodes (and Nodes \X Keys) are lists indexed by n - 1 (and k - 1); a set of keys
is the sorted list. -/
structure St where
  root : Nat
  isLeaf : List Bool
  keysOf : List (List Nat)
  childOf : List (List Nat)
  lastOf : List Nat
  valOf : List (List Nat)
  focus : Nat
  toSplit : List Nat
  /-- "NIL", "get", "insert" or "update". -/
  op : String
  /-- The empty list is NIL. -/
  args : List Nat
  ret : Nat
  state : Phase

def St.leaf (s : St) (n : Nat) : Bool := s.isLeaf[n - 1]!
def St.keys (s : St) (n : Nat) : List Nat := s.keysOf[n - 1]!
def St.child (s : St) (n k : Nat) : Nat := s.childOf[n - 1]![k - 1]!
def St.last (s : St) (n : Nat) : Nat := s.lastOf[n - 1]!
def St.val (s : St) (n k : Nat) : Nat := s.valOf[n - 1]![k - 1]!

def setF (l : List α) (n : Nat) (v : α) : List α := l.set (n - 1) v
def setF2 (l : List (List α)) (n k : Nat) (v : α) : List (List α) :=
  l.set (n - 1) (l[n - 1]!.set (k - 1) v)

def childNodeFor (s : St) (node key : Nat) : Nat :=
  let ks := s.keys node
  match ks.getLast? with
  | none => s.last node
  | some mx =>
    if key ≥ mx then s.last node
    else match ks.find? (· > key) with
      | some k => s.child node k
      | none => s.last node

def findLeafNode (s : St) (node key : Nat) : Nat := Id.run do
  let mut n := node
  for _ in [0:maxNode + 1] do
    if n = nilN || s.leaf n then return n
    n := childNodeFor s n key
  return n

def atMaxOccupancy (s : St) (n : Nat) : Bool := (s.keys n).length = maxOccupancy

def isFree (s : St) (n : Nat) : Bool := s.leaf n && (s.keys n).isEmpty

def freeNodes (s : St) : List Nat := nodes.filter (isFree s)

def parentOf (s : St) (n : Nat) : Nat :=
  (nodes.find? fun p => keys.any (fun k => s.child p k = n) || s.last p = n).getD nilN

/-- The pivot of a sorted set of keys: the one with as many keys below as above, or one more below. -/
def pivotOf (ks : List Nat) : Nat := ks[ks.length / 2]!

def insertSorted (l : List Nat) (x : Nat) : List Nat :=
  if l.contains x then l else (x :: l).mergeSort (· ≤ ·)

def empty : St where
  root := 1
  isLeaf := nodes.map fun _ => true
  keysOf := nodes.map fun _ => []
  childOf := nodes.map fun _ => keys.map fun _ => nilN
  lastOf := nodes.map fun _ => nilN
  valOf := nodes.map fun _ => keys.map fun _ => 0
  focus := nilN
  toSplit := []
  op := "NIL"
  args := []
  ret := 0
  state := .ready

def getReq (s : St) (key : Nat) : List St :=
  if s.state == .ready then [{ s with op := "get", args := [key], ret := 0, state := .getValue }] else []

def getValue (s : St) : List St :=
  if s.state != .getValue then [] else
  let key := s.args[0]!
  let node := findLeafNode s s.root key
  [{ s with state := .ready, ret := if (s.keys node).contains key then s.val node key else retMissing }]

def insertReq (s : St) (key val : Nat) : List St :=
  if s.state == .ready then
    [{ s with op := "insert", args := [key, val], ret := 0, state := .findLeafToAdd }] else []

def updateReq (s : St) (key val : Nat) : List St :=
  if s.state == .ready then
    [{ s with op := "update", args := [key, val], ret := 0, focus := findLeafNode s s.root key,
              state := .updateLeaf }] else []

def updateLeaf (s : St) : List St :=
  if s.state != .updateLeaf then [] else
  let key := s.args[0]!
  let val := s.args[1]!
  let has := (s.keys s.focus).contains key
  [{ s with valOf := if has then setF2 s.valOf s.focus key val else s.valOf,
            ret := if has then retOk else retErr, state := .ready, focus := nilN }]

def findLeafToAdd (s : St) : List St :=
  if s.state != .findLeafToAdd then [] else
  let leaf := findLeafNode s s.root s.args[0]!
  let full := atMaxOccupancy s leaf
  [{ s with focus := leaf, toSplit := if full then [leaf] else [],
            state := if full then .whichToSplit else .addToLeaf }]

def whichToSplit (s : St) : List St :=
  if s.state != .whichToSplit then [] else
  let node := s.toSplit.head!
  if node = s.root then
    [{ s with state := if s.leaf node then .splitRootLeaf else .splitRootInner }]
  else
    let parent := parentOf s node
    let splitParent := atMaxOccupancy s parent
    [{ s with toSplit := if splitParent then parent :: s.toSplit else s.toSplit,
              state := if !splitParent then (if s.leaf node then .splitLeaf else .splitInner)
                else .whichToSplit }]

def addToLeaf (s : St) : List St :=
  if s.state != .addToLeaf then [] else
  let key := s.args[0]!
  let val := s.args[1]!
  let fresh := !(s.keys s.focus).contains key
  [{ s with ret := if fresh then retOk else retErr,
            keysOf := if fresh then setF s.keysOf s.focus (insertSorted (s.keys s.focus) key) else s.keysOf,
            valOf := if fresh then setF2 s.valOf s.focus key val else s.valOf,
            state := .ready }]

/-- valOf after moving the keys n2Keys of n1 to n2. -/
def moveVals (s : St) (n1 n2 : Nat) (n2Keys : List Nat) : List (List Nat) :=
  nodes.map fun n => keys.map fun k =>
    if n = n1 ∧ n2Keys.contains k then 0
    else if n = n2 ∧ n2Keys.contains k then s.val n1 k
    else s.val n k

def splitRootLeaf (s : St) : List St :=
  if s.state != .splitRootLeaf then [] else
  let n1 := s.toSplit.head!
  let free := freeNodes s
  let n2 := free[0]!
  let newRoot := (free.filter (· ≠ n2))[0]!
  let ks := s.keys n1
  let pivot := pivotOf ks
  let n1Keys := ks.filter (· < pivot)
  let n2Keys := ks.filter (· ≥ pivot)
  [{ s with root := newRoot,
            isLeaf := setF (setF s.isLeaf newRoot false) n2 true,
            keysOf := setF (setF (setF s.keysOf newRoot [pivot]) n1 n1Keys) n2 n2Keys,
            childOf := setF2 s.childOf newRoot pivot n1,
            lastOf := setF s.lastOf newRoot n2,
            valOf := moveVals s n1 n2 n2Keys,
            state := .addToLeaf,
            focus := if s.args[0]! < pivot then n1 else n2 }]

def splitRootInner (s : St) : List St :=
  if s.state != .splitRootInner then [] else
  let n1 := s.toSplit.head!
  let free := freeNodes s
  let n2 := free[0]!
  let newRoot := (free.filter (· ≠ n2))[0]!
  let ks := s.keys n1
  let pivot := pivotOf ks
  let n1Keys := ks.filter (· < pivot)
  let n2Keys := ks.filter (· > pivot)
  [{ s with root := newRoot,
            isLeaf := setF (setF s.isLeaf newRoot false) n2 false,
            keysOf := setF (setF (setF s.keysOf newRoot [pivot]) n1 n1Keys) n2 n2Keys,
            childOf := nodes.map fun n => keys.map fun k =>
              if n = newRoot ∧ k = pivot then n1
              else if n = n1 ∧ n2Keys.contains k then nilN
              else if n = n1 ∧ n1Keys.contains k then s.child n1 k
              else if n = n2 ∧ n2Keys.contains k then s.child n1 k
              else s.child n k,
            lastOf := setF (setF (setF s.lastOf newRoot n2) n1 (s.child n1 pivot)) n2 (s.last n1),
            toSplit := [],
            state := .addToLeaf }]

def splitLeaf (s : St) : List St :=
  if s.state != .splitLeaf then [] else
  let n1 := s.toSplit.head!
  let n2 := (freeNodes s)[0]!
  let ks := s.keys n1
  let pivot := pivotOf ks
  let parent := parentOf s n1
  let n1Keys := ks.filter (· < pivot)
  let n2Keys := ks.filter (· ≥ pivot)
  let isLast := s.last parent = n1
  let parentKey := ((s.keys parent).find? fun k => s.child parent k = n1).getD 0
  [{ s with isLeaf := setF s.isLeaf n2 true,
            keysOf := setF (setF (setF s.keysOf parent (insertSorted (s.keys parent) pivot)) n1 n1Keys) n2 n2Keys,
            childOf := if isLast then setF2 s.childOf parent pivot n1
              else setF2 (setF2 s.childOf parent pivot n1) parent parentKey n2,
            lastOf := if isLast then setF s.lastOf parent n2 else s.lastOf,
            valOf := moveVals s n1 n2 n2Keys,
            state := .addToLeaf,
            focus := if s.args[0]! < pivot then n1 else n2 }]

def spec : Search St where
  init := [empty]
  actions :=
    [("Req", fun s => keys.flatMap fun k => vals.flatMap fun v => insertReq s k v ++ updateReq s k v),
     ("GetReq", fun s => keys.flatMap (getReq s)),
     ("GetValue", getValue),
     ("FindLeafToAdd", findLeafToAdd),
     ("WhichToSplit", whichToSplit),
     ("AddToLeaf", addToLeaf),
     ("SplitLeaf", splitLeaf),
     ("SplitRootLeaf", splitRootLeaf),
     ("SplitRootInner", splitRootInner),
     ("UpdateLeaf", updateLeaf)]
  key := fun s => s!"{s.root}|{s.isLeaf}|{s.keysOf}|{s.childOf}|{s.lastOf}|{s.valOf}|{s.focus}|{s.toSplit}|{s.op}|{s.args}|{s.ret}|{s.state.code}"

def typeOk (s : St) : Bool :=
  nodes.contains s.root && s.keysOf.all (·.all keys.contains) &&
  s.childOf.all (·.all (· ≤ maxNode)) && s.lastOf.all (· ≤ maxNode) &&
  s.valOf.all (·.all (· ≤ 3)) && s.focus ≤ maxNode && s.toSplit.all nodes.contains &&
  s.ret ≤ retMissing

def innersMustHaveLast (s : St) : Bool := nodes.all fun n => s.leaf n || s.last n ≠ nilN

def leavesCantHaveLast (s : St) : Bool := nodes.all fun n => !s.leaf n || s.last n = nilN

def keyOrderPreserved (s : St) : Bool :=
  nodes.all fun n => s.leaf n || (s.keys n).all fun k =>
    let c := s.child n k
    c ≠ nilN && (s.keys c).all (· < k)

def keysInLeavesAreUnique (s : St) : Bool :=
  nodes.all fun n1 => nodes.all fun n2 =>
    !(s.leaf n1 && s.leaf n2) || n1 = n2 || !((s.keys n1).any (s.keys n2).contains)

def freeNodesRemain (s : St) : Bool := nodes.any (isFree s)

def models : List Model :=
  [Model.ofSearch "btree" "kvstore.tla" "kvstore.cfg" Kv.spec [("TypeOK", Kv.typeOK)]
    (manifest := some 2641),
   Model.ofSearch "btree" "MCbtree.tla" "MCbtree.cfg" spec
    [("TypeOk", typeOk), ("InnersMustHaveLast", innersMustHaveLast),
     ("LeavesCantHaveLast", leavesCantHaveLast), ("KeyOrderPreserved", keyOrderPreserved),
     ("KeysInLeavesAreUnique", keysInLeavesAreUnique), ("FreeNodesRemain", freeNodesRemain)]
    (manifest := some 374727)]

end TlaExamples.Btree
