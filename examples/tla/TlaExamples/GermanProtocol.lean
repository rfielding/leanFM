import TlaExamples.Model

/-! Transliterated from specifications/GermanProtocol of github.com/tlaplus/Examples (MIT licence):
GermanControl.tla (MCGermanControl), GermanCMPWithMutex.tla (MCGermanCMPWithMutex) and GermanData.tla
(MCGermanData), German's cache coherence protocol with two nodes. Nodes are 0 and 1; a pointer is a node,
`other` (2) or `noNode` (3); data values are 0 and 1, `noData` is 2. Sets of nodes are lists of Bool. -/

namespace TlaExamples.GermanProtocol
open LeanFM.Inductive

def other : Nat := 2
def noNode : Nat := 3

/-! ### GermanControl and GermanCMPWithMutex -/

structure St where
  cache : List String
  chan1 : List String
  chan2 : List String
  chan3 : List String
  invSet : List Bool
  shrSet : List Bool
  exGntd : Bool
  curCmd : String
  curPtr : Nat

def nodes : List Nat := [0, 1]

def init : St :=
  ⟨["I", "I"], ["Empty", "Empty"], ["Empty", "Empty"], ["Empty", "Empty"], [false, false], [false, false],
   false, "Empty", noNode⟩

def nodeActions : List (String × (St → Nat → List St)) :=
  [("SendReq", fun s i => if s.chan1[i]! ≠ "Empty" then [] else
      (["ReqS", "ReqE"].filter fun c => s.cache[i]! ∈ (if c = "ReqS" then ["I"] else ["I", "S"])).map
        fun c => { s with chan1 := s.chan1.set i c }),
   ("RecvReq", fun s i => if s.curCmd = "Empty" ∧ s.chan1[i]! ∈ ["ReqS", "ReqE"] then
      [{ s with curCmd := s.chan1[i]!, curPtr := i, chan1 := s.chan1.set i "Empty", invSet := s.shrSet }]
      else []),
   ("SendInv", fun s i => if s.chan2[i]! = "Empty" ∧ s.invSet[i]! = true ∧
        (s.curCmd = "ReqE" ∨ (s.curCmd = "ReqS" ∧ s.exGntd = true)) then
      [{ s with chan2 := s.chan2.set i "Inv", invSet := s.invSet.set i false }] else []),
   ("SendInvAck", fun s i => if s.chan2[i]! = "Inv" ∧ s.chan3[i]! = "Empty" then
      [{ s with chan2 := s.chan2.set i "Empty", chan3 := s.chan3.set i "InvAck", cache := s.cache.set i "I" }]
      else []),
   ("RecvInvAck", fun s i => if s.chan3[i]! = "InvAck" ∧ s.curCmd ≠ "Empty" then
      [{ s with chan3 := s.chan3.set i "Empty", shrSet := s.shrSet.set i false, exGntd := false }] else []),
   ("SendGnt", fun s i => if s.curCmd ∈ ["ReqS", "ReqE"] ∧ s.curPtr = i ∧ s.chan2[i]! = "Empty" ∧
        s.exGntd = false ∧ (s.curCmd = "ReqE" → s.shrSet.all (!·)) then
      [{ s with chan2 := s.chan2.set i (if s.curCmd = "ReqS" then "GntS" else "GntE"),
                shrSet := s.shrSet.set i true, exGntd := s.curCmd = "ReqE", curCmd := "Empty",
                curPtr := noNode }] else []),
   ("RecvGnt", fun s i => if s.chan2[i]! ∈ ["GntS", "GntE"] then
      [{ s with cache := s.cache.set i (if s.chan2[i]! = "GntS" then "S" else "E"),
                chan2 := s.chan2.set i "Empty" }] else [])]

def absActions : List (String × (St → List St)) :=
  [("ABS_RecvReq", fun s => if s.curCmd = "Empty" then
      ["ReqS", "ReqE"].map fun c => { s with curCmd := c, curPtr := other, invSet := s.shrSet } else []),
   ("ABS_SendGnt", fun s => if s.curCmd ∈ ["ReqS", "ReqE"] ∧ s.curPtr = other ∧ s.exGntd = false ∧
        (s.curCmd = "ReqE" → s.shrSet.all (!·)) then
      [{ s with exGntd := s.curCmd = "ReqE", curCmd := "Empty", curPtr := noNode }] else []),
   ("ABS_RecvInvAck", fun s => if s.curCmd ≠ "Empty" ∧ s.exGntd = true ∧
        nodes.all (fun j => s.cache[j]! ≠ "E" ∧ s.chan2[j]! ≠ "GntE" ∧ s.chan3[j]! ≠ "InvAck") then
      [{ s with exGntd := false }] else [])]

def render (s : St) : String :=
  s!"{s.cache}|{s.chan1}|{s.chan2}|{s.chan3}|{s.invSet}|{s.shrSet}|{s.exGntd}|{s.curCmd}|{s.curPtr}"

def swapNode (i : Nat) : Nat := if i = 0 then 1 else if i = 1 then 0 else i

/-- The state with nodes 0 and 1 exchanged. -/
def swap (s : St) : St :=
  ⟨s.cache.reverse, s.chan1.reverse, s.chan2.reverse, s.chan3.reverse, s.invSet.reverse, s.shrSet.reverse,
   s.exGntd, s.curCmd, swapNode s.curPtr⟩

/-- SYMMETRY Permutations(NODE): the least rendering of a state and its swap. -/
def symKey (s : St) : String :=
  let a := render s
  let b := render (swap s)
  if a ≤ b then a else b

def spec (cmp : Bool) : Search St where
  init := [init]
  actions := nodeActions.map (fun (n, f) => (n, fun s => nodes.flatMap (f s))) ++
    (if cmp then absActions else [])
  key := symKey

def typeOK (cmp : Bool) (s : St) : Bool :=
  s.cache.all (· ∈ ["I", "S", "E"]) && s.chan1.all (· ∈ ["Empty", "ReqS", "ReqE"]) &&
  s.chan2.all (· ∈ ["Empty", "Inv", "GntS", "GntE"]) && s.chan3.all (· ∈ ["Empty", "InvAck"]) &&
  s.curCmd ∈ ["Empty", "ReqS", "ReqE"] &&
  (s.curPtr ∈ nodes || s.curPtr == noNode || (cmp && s.curPtr == other))

def coherenceOf (cache : List String) : Bool :=
  nodes.all fun i => nodes.all fun j => i == j ||
    ((cache[i]! ≠ "E" || cache[j]! = "I") && (cache[i]! ≠ "S" || cache[j]! ∈ ["I", "S"]))

def lemma1 (s : St) : Bool :=
  nodes.all fun i => !(s.chan3[i]! = "InvAck" && s.curCmd ≠ "Empty" && s.exGntd) ||
    nodes.all fun j => j == i || (s.cache[j]! ≠ "E" && s.chan2[j]! ≠ "GntE" && s.chan3[j]! ≠ "InvAck")

/-! ### GermanData -/

def noData : Nat := 2

structure DSt where
  cache : List (String × Nat)
  chan1 : List (String × Nat)
  chan2 : List (String × Nat)
  chan3 : List (String × Nat)
  invSet : List Bool
  shrSet : List Bool
  exGntd : Bool
  curCmd : String
  curPtr : Nat
  memData : Nat
  auxData : Nat

def dinit (d : Nat) : DSt :=
  let e := [("Empty", noData), ("Empty", noData)]
  ⟨[("I", noData), ("I", noData)], e, e, e, [false, false], [false, false], false, "Empty", noNode, d, d⟩

def dataActions : List (String × (DSt → Nat → List DSt)) :=
  [("Store", fun s i => if s.cache[i]!.1 = "E" then
      [0, 1].map fun d => { s with cache := s.cache.set i (s.cache[i]!.1, d), auxData := d } else []),
   ("SendReq", fun s i => if s.chan1[i]!.1 ≠ "Empty" then [] else
      (["ReqS", "ReqE"].filter fun c => s.cache[i]!.1 ∈ (if c = "ReqS" then ["I"] else ["I", "S"])).map
        fun c => { s with chan1 := s.chan1.set i (c, s.chan1[i]!.2) }),
   ("RecvReq", fun s i => if s.curCmd = "Empty" ∧ s.chan1[i]!.1 ∈ ["ReqS", "ReqE"] then
      [{ s with curCmd := s.chan1[i]!.1, curPtr := i, chan1 := s.chan1.set i ("Empty", s.chan1[i]!.2),
                invSet := s.shrSet }] else []),
   ("SendInv", fun s i => if s.chan2[i]!.1 = "Empty" ∧ s.invSet[i]! = true ∧
        (s.curCmd = "ReqE" ∨ (s.curCmd = "ReqS" ∧ s.exGntd = true)) then
      [{ s with chan2 := s.chan2.set i ("Inv", s.chan2[i]!.2), invSet := s.invSet.set i false }] else []),
   ("SendInvAck", fun s i => if s.chan2[i]!.1 = "Inv" ∧ s.chan3[i]!.1 = "Empty" then
      [{ s with chan2 := s.chan2.set i ("Empty", noData),
                chan3 := s.chan3.set i ("InvAck", if s.cache[i]!.1 = "E" then s.cache[i]!.2 else noData),
                cache := s.cache.set i ("I", noData) }] else []),
   ("RecvInvAck", fun s i => if s.chan3[i]!.1 = "InvAck" ∧ s.curCmd ≠ "Empty" then
      let s := { s with shrSet := s.shrSet.set i false }
      if s.exGntd then
        [{ s with exGntd := false, memData := s.chan3[i]!.2, chan3 := s.chan3.set i ("Empty", noData) }]
      else [{ s with chan3 := s.chan3.set i ("Empty", s.chan3[i]!.2) }]
      else []),
   ("SendGnt", fun s i => if s.curCmd ∈ ["ReqS", "ReqE"] ∧ s.curPtr = i ∧ s.chan2[i]!.1 = "Empty" ∧
        s.exGntd = false ∧ (s.curCmd = "ReqE" → s.shrSet.all (!·)) then
      [{ s with chan2 := s.chan2.set i (if s.curCmd = "ReqS" then "GntS" else "GntE", s.memData),
                shrSet := s.shrSet.set i true, exGntd := s.curCmd = "ReqE", curCmd := "Empty",
                curPtr := noNode }] else []),
   ("RecvGnt", fun s i => if s.chan2[i]!.1 ∈ ["GntS", "GntE"] then
      [{ s with cache := s.cache.set i (if s.chan2[i]!.1 = "GntS" then "S" else "E", s.chan2[i]!.2),
                chan2 := s.chan2.set i ("Empty", noData) }] else [])]

def drender (s : DSt) : String :=
  s!"{s.cache}|{s.chan1}|{s.chan2}|{s.chan3}|{s.invSet}|{s.shrSet}|{s.exGntd}|{s.curCmd}|{s.curPtr}|{s.memData}|{s.auxData}"

def dswapNodes (s : DSt) : DSt :=
  { s with cache := s.cache.reverse, chan1 := s.chan1.reverse, chan2 := s.chan2.reverse,
           chan3 := s.chan3.reverse, invSet := s.invSet.reverse, shrSet := s.shrSet.reverse,
           curPtr := swapNode s.curPtr }

def swapData (d : Nat) : Nat := if d = 0 then 1 else if d = 1 then 0 else d

def dswapData (s : DSt) : DSt :=
  let f := fun (p : String × Nat) => (p.1, swapData p.2)
  { s with cache := s.cache.map f, chan1 := s.chan1.map f, chan2 := s.chan2.map f, chan3 := s.chan3.map f,
           memData := swapData s.memData, auxData := swapData s.auxData }

/-- SYMMETRY Permutations(NODE) ∪ Permutations(DATA): the least rendering over the group they generate
(the identity, the node swap, the data swap and both); TLC's count matches the group, not the union. -/
def dkey (s : DSt) : String :=
  [drender (dswapNodes s), drender (dswapData s), drender (dswapData (dswapNodes s))].foldl (fun a b => if b < a then b else a) (drender s)

def dspec : Search DSt where
  init := [dinit 0, dinit 1]
  actions := dataActions.map fun (n, f) => (n, fun s => nodes.flatMap (f s))
  key := dkey

def dtypeOK (s : DSt) : Bool :=
  let pay := fun d => decide (d ≤ 2)
  s.cache.all (fun p => p.1 ∈ ["I", "S", "E"] && pay p.2) &&
  s.chan1.all (fun p => p.1 ∈ ["Empty", "ReqS", "ReqE"] && pay p.2) &&
  s.chan2.all (fun p => p.1 ∈ ["Empty", "Inv", "GntS", "GntE"] && pay p.2) &&
  s.chan3.all (fun p => p.1 ∈ ["Empty", "InvAck"] && pay p.2) &&
  s.curCmd ∈ ["Empty", "ReqS", "ReqE"] && (s.curPtr ∈ nodes || s.curPtr == noNode) &&
  s.memData < 2 && s.auxData < 2

def dinvariants : List (String × (DSt → Bool)) :=
  [("TypeOK", dtypeOK),
   ("Coherence", fun s => coherenceOf (s.cache.map (·.1))),
   ("DataProp", fun s => (s.exGntd || s.memData == s.auxData) &&
      s.cache.all fun c => c.1 = "I" || c.2 == s.auxData),
   ("TransactionConsistency", fun s => (s.curCmd = "Empty") == (s.curPtr == noNode)),
   ("DirectoryAccurate", fun s => nodes.all fun i => s.cache[i]!.1 ∉ ["S", "E"] || s.shrSet[i]!),
   ("ExclusiveIsolation", fun s => nodes.all fun i => s.cache[i]!.1 ≠ "E" ||
      (s.exGntd && nodes.all fun j => j == i ||
        (s.cache[j]!.1 = "I" && s.chan2[j]!.1 ∉ ["GntS", "GntE"] && s.chan3[j]!.1 ≠ "InvAck"))),
   ("WritebackCarriesLatest", fun s => nodes.all fun i =>
      !(s.chan3[i]!.1 = "InvAck" && s.curCmd ≠ "Empty" && s.exGntd) ||
      (s.chan3[i]!.2 == s.auxData && nodes.all fun j => j == i ||
        (s.cache[j]!.1 ≠ "E" && s.chan2[j]!.1 ≠ "GntE" && s.chan3[j]!.1 ≠ "InvAck")))]

def models : List Model :=
  [Model.ofSearch "GermanProtocol" "MCGermanControl.tla" "MCGermanControl.cfg" (spec false)
    [("TypeOK", typeOK false), ("Coherence", fun s => coherenceOf s.cache)] (manifest := some 735)
    (note := "SYMMETRY Permutations(NODE) as the least rendering over the node swap; PROPERTY Refinement is not checked"),
   Model.ofSearch "GermanProtocol" "MCGermanCMPWithMutex.tla" "MCGermanCMPWithMutex.cfg" (spec true)
    [("TypeOK", typeOK true), ("Coherence", fun s => coherenceOf s.cache), ("Lemma_1", lemma1)]
    (manifest := some 1107) (note := "SYMMETRY Permutations(NODE) as the least rendering over the node swap"),
   Model.ofSearch "GermanProtocol" "MCGermanData.tla" "MCGermanData.cfg" dspec dinvariants
    (manifest := some 852)
    (note := "SYMMETRY Permutations(NODE) \\union Permutations(DATA) as the least rendering over the group generated by the node swap and the data swap; PROPERTY Refinement is not checked")]

end TlaExamples.GermanProtocol
