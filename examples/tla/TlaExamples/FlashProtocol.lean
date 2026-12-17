import TlaExamples.Model

/-! Transliterated from specifications/FlashProtocol of github.com/tlaplus/Examples (MIT licence):
FlashWithMutex.tla (the FLASH cache coherence protocol) as MCFlashWithMutex.tla (SYMMETRY
Permutations(NODE) \union Permutations(DATA)) and MCFlashWithMutexLive.tla (no symmetry) instantiate it,
with NODE = {n1, n2} and DATA = {d1, d2}. Nodes are 0 and 1, data values 0 and 1, and `undef` (9)
is Undefined; a set of nodes is a list of Bool. -/

namespace TlaExamples.FlashProtocol
open LeanFM.Inductive

def undef : Nat := 9
def nodes : List Nat := [0, 1]
def datas : List Nat := [0, 1]

structure ProcR where
  cmd : String
  invMarked : Bool
  cs : String
  cd : Nat
  deriving BEq, Inhabited

structure DirR where
  pending : Bool
  isLocal : Bool
  dirty : Bool
  headVld : Bool
  headPtr : Nat
  shrVld : Bool
  shrSet : List Bool
  invSet : List Bool
  deriving BEq, Inhabited

/-- A message with a command, a process and data (UniMsg, WbMsg, ShWbMsg). -/
structure Msg where
  cmd : String
  proc : Nat
  data : Nat
  deriving BEq, Inhabited

structure St where
  home : Nat
  proc : List ProcR
  dir : DirR
  memData : Nat
  uni : List Msg
  inv : List String
  rp : List String
  wb : Msg
  shwb : Msg
  nakc : String
  currData : Nat
  prevData : Nat
  pendReqSrc : Nat
  pendReqCmd : String
  collecting : Bool
  fwdCmd : String
  fwdSrc : Nat

def uniNone : Msg := ⟨"UNI_None", undef, undef⟩

def init (h d : Nat) : St :=
  { home := h, proc := nodes.map fun _ => ⟨"NODE_None", false, "CACHE_I", undef⟩,
    dir := ⟨false, false, false, false, undef, false, [false, false], [false, false]⟩,
    memData := d, uni := nodes.map fun _ => uniNone, inv := ["INV_None", "INV_None"],
    rp := ["RP_None", "RP_None"], wb := ⟨"WB_None", undef, undef⟩, shwb := ⟨"SHWB_None", undef, undef⟩,
    nakc := "NAKC_None", currData := d, prevData := d, pendReqSrc := undef, pendReqCmd := "Undefined",
    collecting := false, fwdCmd := "UNI_None", fwdSrc := undef }

def setProc (s : St) (i : Nat) (f : ProcR → ProcR) : List ProcR := s.proc.set i (f s.proc[i]!)

def invNodes (s : St) (excl : List Nat) : List Bool :=
  nodes.map fun p => !excl.contains p && ((s.dir.shrVld && s.dir.shrSet[p]!) || (s.dir.headVld && s.dir.headPtr == p))

def noOtherSharers (s : St) (req : Nat) : Bool :=
  !s.dir.headVld || (s.dir.headPtr == req && nodes.all fun p => !s.dir.shrSet[p]! || p == req)

def procHomeInvalid (s : St) : List ProcR := setProc s s.home fun p => { p with cs := "CACHE_I", cd := undef }

def procHomeInvalidMarked (s : St) : List ProcR := setProc s s.home fun p =>
  { p with cs := "CACHE_I", cd := undef, invMarked := if p.cmd == "NODE_Get" then true else p.invMarked }

def invMsgsFor (set : List Bool) : List String := set.map fun b => if b then "INV_Inv" else "INV_None"

/-- One named action per TLA+ rule; parameters range over the nodes (and data values, for Store). -/
def actions : List (String × (St → List St)) :=
  let h (s : St) := s.home
  let ph (s : St) := s.proc[s.home]!
  [("Store", fun s => nodes.flatMap fun src => if s.proc[src]!.cs != "CACHE_E" then [] else
      datas.map fun d => { s with proc := setProc s src ({ · with cd := d }), currData := d }),
   ("PI_Remote", fun s => nodes.flatMap fun src =>
      if src != h s && s.proc[src]!.cmd == "NODE_None" && s.proc[src]!.cs == "CACHE_I" then
        ["Get", "GetX"].map fun c =>
          { s with proc := setProc s src ({ · with cmd := if c == "Get" then "NODE_Get" else "NODE_GetX" }),
                   uni := s.uni.set src ⟨if c == "Get" then "UNI_Get" else "UNI_GetX", h s, undef⟩ }
      else []),
   ("PI_Local_Get_Get", fun s =>
      if (ph s).cmd == "NODE_None" && (ph s).cs == "CACHE_I" && !s.dir.pending && s.dir.dirty then
        [{ s with proc := setProc s (h s) ({ · with cmd := "NODE_Get" }),
                  dir := { s.dir with pending := true },
                  uni := s.uni.set (h s) ⟨"UNI_Get", s.dir.headPtr, undef⟩,
                  fwdCmd := if s.dir.headPtr != h s then "UNI_Get" else s.fwdCmd,
                  pendReqSrc := h s, pendReqCmd := "UNI_Get", collecting := false }]
      else []),
   ("PI_Local_Get_Put", fun s =>
      if (ph s).cmd == "NODE_None" && (ph s).cs == "CACHE_I" && !s.dir.pending && !s.dir.dirty then
        let m := (ph s).invMarked
        [{ s with dir := { s.dir with isLocal := true },
                  proc := s.proc.set (h s) ⟨"NODE_None", false, if m then "CACHE_I" else "CACHE_S",
                                            if m then undef else s.memData⟩ }]
      else []),
   ("PI_Local_GetX_GetX", fun s =>
      if (ph s).cmd == "NODE_None" && ((ph s).cs == "CACHE_I" || (ph s).cs == "CACHE_S") &&
          !s.dir.pending && s.dir.dirty then
        [{ s with proc := setProc s (h s) ({ · with cmd := "NODE_GetX" }),
                  dir := { s.dir with pending := true },
                  uni := s.uni.set (h s) ⟨"UNI_GetX", s.dir.headPtr, undef⟩,
                  fwdCmd := if s.dir.headPtr != h s then "UNI_GetX" else s.fwdCmd,
                  pendReqSrc := h s, pendReqCmd := "UNI_GetX", collecting := false }]
      else []),
   ("PI_Local_GetX_PutX", fun s =>
      if (ph s).cmd == "NODE_None" && ((ph s).cs == "CACHE_I" || (ph s).cs == "CACHE_S") &&
          !s.dir.pending && !s.dir.dirty then
        let t := { s with proc := s.proc.set (h s) ⟨"NODE_None", false, "CACHE_E", s.memData⟩ }
        if s.dir.headVld then
          let iv := invNodes s [h s]
          [{ t with dir := ⟨true, true, true, false, undef, false, [false, false], iv⟩,
                    inv := invMsgsFor iv, pendReqSrc := h s, collecting := true, prevData := s.currData }]
        else [{ t with dir := { s.dir with isLocal := true, dirty := true } }]
      else []),
   ("PI_Remote_PutX", fun s => nodes.filterMap fun dst =>
      if dst != h s && s.proc[dst]!.cmd == "NODE_None" && s.proc[dst]!.cs == "CACHE_E" then
        some { s with proc := setProc s dst ({ · with cs := "CACHE_I", cd := undef }),
                      wb := ⟨"WB_Wb", dst, s.proc[dst]!.cd⟩ }
      else none),
   ("PI_Local_PutX", fun s =>
      if (ph s).cmd == "NODE_None" && (ph s).cs == "CACHE_E" then
        [{ s with proc := setProc s (h s) ({ · with cs := "CACHE_I", cd := undef }),
                  dir := { s.dir with dirty := false, isLocal := if s.dir.pending then s.dir.isLocal else false },
                  memData := (ph s).cd }]
      else []),
   ("PI_Remote_Replace", fun s => nodes.filterMap fun src =>
      if src != h s && s.proc[src]!.cmd == "NODE_None" && s.proc[src]!.cs == "CACHE_S" then
        some { s with proc := setProc s src ({ · with cs := "CACHE_I", cd := undef }),
                      rp := s.rp.set src "RP_Replace" }
      else none),
   ("PI_Local_Replace", fun s =>
      if (ph s).cmd == "NODE_None" && (ph s).cs == "CACHE_S" then
        [{ s with dir := { s.dir with isLocal := false },
                  proc := setProc s (h s) ({ · with cs := "CACHE_I", cd := undef }) }]
      else []),
   ("NI_Nak", fun s => nodes.filterMap fun dst =>
      if s.uni[dst]!.cmd == "UNI_Nak" then
        some { s with uni := s.uni.set dst uniNone,
                      proc := setProc s dst ({ · with cmd := "NODE_None", invMarked := false }) }
      else none),
   ("NI_Nak_Clear", fun s =>
      if s.nakc == "NAKC_Nakc" then [{ s with nakc := "NAKC_None", dir := { s.dir with pending := false } }]
      else []),
   ("NI_Local_Get_Nak", fun s => nodes.filterMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_Get" && s.uni[src]!.proc == h s && s.rp[src]! != "RP_Replace" &&
          (s.dir.pending || (s.dir.dirty && s.dir.isLocal && (ph s).cs != "CACHE_E") ||
           (s.dir.dirty && !s.dir.isLocal && s.dir.headPtr == src)) then
        some { s with uni := s.uni.set src ⟨"UNI_Nak", h s, undef⟩ }
      else none),
   ("NI_Local_Get_Get", fun s => nodes.filterMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_Get" && s.uni[src]!.proc == h s && s.rp[src]! != "RP_Replace" &&
          !s.dir.pending && s.dir.dirty && !s.dir.isLocal && s.dir.headPtr != src then
        some { s with dir := { s.dir with pending := true },
                      uni := s.uni.set src ⟨"UNI_Get", s.dir.headPtr, undef⟩,
                      fwdCmd := if s.dir.headPtr != h s then "UNI_Get" else s.fwdCmd,
                      pendReqSrc := src, pendReqCmd := "UNI_Get", collecting := false }
      else none),
   ("NI_Local_Get_Put", fun s => nodes.filterMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_Get" && s.uni[src]!.proc == h s && s.rp[src]! != "RP_Replace" &&
          !s.dir.pending && (!s.dir.dirty || (s.dir.isLocal && (ph s).cs == "CACHE_E")) then
        let d := s.dir
        let withSrc := d.shrSet.set src true
        some { s with
          dir := if d.dirty then { d with dirty := false, headVld := true, headPtr := src }
                 else if d.headVld then { d with shrVld := true, shrSet := withSrc, invSet := withSrc }
                 else { d with headVld := true, headPtr := src },
          memData := if d.dirty then (ph s).cd else s.memData,
          proc := if d.dirty then setProc s (h s) ({ · with cs := "CACHE_S" }) else s.proc,
          uni := s.uni.set src ⟨"UNI_Put", h s, if d.dirty then (ph s).cd else s.memData⟩ }
      else none),
   ("NI_Remote_Nak", fun s => nodes.flatMap fun src => nodes.filterMap fun dst =>
      if src != dst && dst != h s && (s.uni[src]!.cmd == "UNI_Get" || s.uni[src]!.cmd == "UNI_GetX") &&
          s.uni[src]!.proc == dst && s.proc[dst]!.cs != "CACHE_E" then
        some { s with uni := s.uni.set src ⟨"UNI_Nak", dst, undef⟩, nakc := "NAKC_Nakc",
                      fwdCmd := "UNI_None", fwdSrc := src }
      else none),
   ("NI_Remote_Get_Put", fun s => nodes.flatMap fun src => nodes.filterMap fun dst =>
      if src != dst && dst != h s && s.uni[src]!.cmd == "UNI_Get" && s.uni[src]!.proc == dst &&
          s.proc[dst]!.cs == "CACHE_E" then
        let d := s.proc[dst]!.cd
        some { s with proc := setProc s dst ({ · with cs := "CACHE_S" }),
                      uni := s.uni.set src ⟨"UNI_Put", dst, d⟩, fwdCmd := "UNI_None", fwdSrc := src,
                      shwb := if src != h s then ⟨"SHWB_ShWb", src, d⟩ else s.shwb }
      else none),
   ("NI_Local_GetX_Nak", fun s => nodes.filterMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_GetX" && s.uni[src]!.proc == h s &&
          (s.dir.pending || (s.dir.dirty && s.dir.isLocal && (ph s).cs != "CACHE_E") ||
           (s.dir.dirty && !s.dir.isLocal && s.dir.headPtr == src)) then
        some { s with uni := s.uni.set src ⟨"UNI_Nak", h s, undef⟩ }
      else none),
   ("NI_Local_GetX_GetX", fun s => nodes.filterMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_GetX" && s.uni[src]!.proc == h s &&
          !s.dir.pending && s.dir.dirty && !s.dir.isLocal && s.dir.headPtr != src then
        some { s with dir := { s.dir with pending := true },
                      uni := s.uni.set src ⟨"UNI_GetX", s.dir.headPtr, undef⟩,
                      fwdCmd := if s.dir.headPtr != h s then "UNI_GetX" else s.fwdCmd,
                      pendReqSrc := src, pendReqCmd := "UNI_GetX", collecting := false }
      else none),
   ("NI_Local_GetX_PutX", fun s => nodes.flatMap fun src =>
      if src != h s && s.uni[src]!.cmd == "UNI_GetX" && s.uni[src]!.proc == h s && !s.dir.pending &&
          (!s.dir.dirty || (s.dir.isLocal && (ph s).cs == "CACHE_E")) then
        let granted : DirR := { s.dir with isLocal := false, dirty := true, headVld := true, headPtr := src,
                                           shrVld := false, shrSet := [false, false], invSet := [false, false] }
        (if s.dir.dirty then
          [{ s with dir := granted, uni := s.uni.set src ⟨"UNI_PutX", h s, (ph s).cd⟩,
                    proc := procHomeInvalid s }] else []) ++
        (if !s.dir.dirty && noOtherSharers s src then
          [{ s with dir := granted, uni := s.uni.set src ⟨"UNI_PutX", h s, s.memData⟩,
                    proc := if s.dir.isLocal then procHomeInvalidMarked s else procHomeInvalid s }] else []) ++
        (if !s.dir.dirty && !noOtherSharers s src then
          let iv := invNodes s [h s, src]
          [{ s with dir := ⟨true, false, true, true, src, false, [false, false], iv⟩,
                    uni := s.uni.set src ⟨"UNI_PutX", h s, s.memData⟩,
                    proc := if s.dir.isLocal then procHomeInvalidMarked s else s.proc,
                    inv := invMsgsFor iv, pendReqSrc := src, pendReqCmd := "UNI_GetX", collecting := true,
                    prevData := s.currData }] else [])
      else []),
   ("NI_Remote_GetX_PutX", fun s => nodes.flatMap fun src => nodes.filterMap fun dst =>
      if src != dst && dst != h s && s.uni[src]!.cmd == "UNI_GetX" && s.uni[src]!.proc == dst &&
          s.proc[dst]!.cs == "CACHE_E" then
        some { s with proc := setProc s dst ({ · with cs := "CACHE_I", cd := undef }),
                      uni := s.uni.set src ⟨"UNI_PutX", dst, s.proc[dst]!.cd⟩, fwdCmd := "UNI_None",
                      fwdSrc := src, shwb := if src != h s then ⟨"SHWB_FAck", src, undef⟩ else s.shwb }
      else none),
   ("NI_Local_Put", fun s =>
      if s.uni[h s]!.cmd == "UNI_Put" then
        let d := s.uni[h s]!.data
        let m := (ph s).invMarked
        [{ s with uni := s.uni.set (h s) uniNone,
                  dir := { s.dir with pending := false, dirty := false, isLocal := true }, memData := d,
                  proc := s.proc.set (h s) ⟨"NODE_None", false, if m then "CACHE_I" else "CACHE_S",
                                            if m then undef else d⟩ }]
      else []),
   ("NI_Remote_Put", fun s => nodes.filterMap fun dst =>
      if dst != h s && s.uni[dst]!.cmd == "UNI_Put" then
        let m := s.proc[dst]!.invMarked
        some { s with uni := s.uni.set dst uniNone,
                      proc := s.proc.set dst ⟨"NODE_None", false, if m then "CACHE_I" else "CACHE_S",
                                              if m then undef else s.uni[dst]!.data⟩ }
      else none),
   ("NI_Local_PutXAcksDone", fun s =>
      if s.uni[h s]!.cmd == "UNI_PutX" then
        [{ s with uni := s.uni.set (h s) uniNone,
                  dir := { s.dir with pending := false, isLocal := true, headVld := false, headPtr := undef },
                  proc := s.proc.set (h s) ⟨"NODE_None", false, "CACHE_E", s.uni[h s]!.data⟩ }]
      else []),
   ("NI_Remote_PutX", fun s => nodes.filterMap fun dst =>
      if dst != h s && s.uni[dst]!.cmd == "UNI_PutX" && s.proc[dst]!.cmd == "NODE_GetX" then
        some { s with uni := s.uni.set dst uniNone,
                      proc := s.proc.set dst ⟨"NODE_None", false, "CACHE_E", s.uni[dst]!.data⟩ }
      else none),
   ("NI_Inv", fun s => nodes.filterMap fun dst =>
      if dst != h s && s.inv[dst]! == "INV_Inv" then
        let p := s.proc[dst]!
        let p' : ProcR := ⟨p.cmd, if p.cmd == "NODE_Get" then true else p.invMarked, "CACHE_I", undef⟩
        some { s with inv := s.inv.set dst "INV_InvAck", proc := s.proc.set dst p' }
      else none),
   ("NI_InvAck", fun s => nodes.filterMap fun src =>
      if src != h s && s.inv[src]! == "INV_InvAck" && s.dir.pending && s.dir.invSet[src]! then
        let rest := s.dir.invSet.set src false
        let t := { s with inv := s.inv.set src "INV_None" }
        if rest.any id then some { t with dir := { s.dir with invSet := rest } }
        else some { t with dir := { s.dir with invSet := rest, pending := false,
                                               isLocal := if s.dir.isLocal && !s.dir.dirty then false else s.dir.isLocal },
                           collecting := false }
      else none),
   ("NI_Wb", fun s =>
      if s.wb.cmd == "WB_Wb" then
        [{ s with wb := ⟨"WB_None", undef, undef⟩,
                  dir := { s.dir with dirty := false, headVld := false, headPtr := undef }, memData := s.wb.data }]
      else []),
   ("NI_FAck", fun s =>
      if s.shwb.cmd == "SHWB_FAck" then
        [{ s with shwb := ⟨"SHWB_None", undef, undef⟩,
                  dir := { s.dir with pending := false, headPtr := if s.dir.dirty then s.shwb.proc else s.dir.headPtr } }]
      else []),
   ("NI_ShWb", fun s =>
      if s.shwb.cmd == "SHWB_ShWb" then
        let set := s.dir.shrSet.set s.shwb.proc true
        [{ s with shwb := ⟨"SHWB_None", undef, undef⟩,
                  dir := { s.dir with pending := false, dirty := false, shrVld := true, shrSet := set, invSet := set },
                  memData := s.shwb.data }]
      else []),
   ("NI_Replace", fun s => nodes.filterMap fun src =>
      if s.rp[src]! == "RP_Replace" then
        some { s with rp := s.rp.set src "RP_None",
                      dir := { s.dir with shrSet := if s.dir.shrVld then s.dir.shrSet.set src false else s.dir.shrSet,
                                          invSet := if s.dir.shrVld then s.dir.invSet.set src false else s.dir.invSet } }
      else none)]

def renderProc (p : ProcR) : String := s!"{p.cmd},{p.invMarked},{p.cs},{p.cd}"
def renderMsg (m : Msg) : String := s!"{m.cmd},{m.proc},{m.data}"
def renderDir (d : DirR) : String :=
  s!"{d.pending},{d.isLocal},{d.dirty},{d.headVld},{d.headPtr},{d.shrVld},{d.shrSet},{d.invSet}"

def render (s : St) : String :=
  s!"{s.home}|{s.proc.map renderProc}|{renderDir s.dir}|{s.memData}|{s.uni.map renderMsg}|{s.inv}|{s.rp}|" ++
  s!"{renderMsg s.wb}|{renderMsg s.shwb}|{s.nakc}|{s.currData}|{s.prevData}|{s.pendReqSrc}|{s.pendReqCmd}|" ++
  s!"{s.collecting}|{s.fwdCmd}|{s.fwdSrc}"

def swap01 (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x

/-- The state with nodes 0 and 1 exchanged. -/
def swapNodes (s : St) : St :=
  let n := swap01
  let msg (m : Msg) : Msg := { m with proc := n m.proc }
  { s with home := n s.home, proc := s.proc.reverse,
           dir := { s.dir with headPtr := n s.dir.headPtr, shrSet := s.dir.shrSet.reverse,
                               invSet := s.dir.invSet.reverse },
           uni := (s.uni.map msg).reverse, inv := s.inv.reverse, rp := s.rp.reverse, wb := msg s.wb,
           shwb := msg s.shwb, pendReqSrc := n s.pendReqSrc, fwdSrc := n s.fwdSrc }

/-- The state with data values 0 and 1 exchanged. -/
def swapData (s : St) : St :=
  let d := swap01
  let msg (m : Msg) : Msg := { m with data := d m.data }
  { s with proc := s.proc.map (fun p => { p with cd := d p.cd }), memData := d s.memData,
           uni := s.uni.map msg, wb := msg s.wb, shwb := msg s.shwb, currData := d s.currData,
           prevData := d s.prevData }

/-- SYMMETRY Permutations(NODE) \union Permutations(DATA): the least rendering over the group they
generate (the identity, the node swap, the data swap and both). -/
def symKey (s : St) : String :=
  [render (swapNodes s), render (swapData s), render (swapData (swapNodes s))].foldl
    (fun a b => if b < a then b else a) (render s)

def spec (symmetry : Bool) : Search St where
  init := nodes.flatMap fun h => datas.map fun d => init h d
  actions := actions
  key := if symmetry then symKey else render

def typeOK (s : St) : Bool :=
  let nodeU (x : Nat) := x < 2 || x == undef
  let dataU (x : Nat) := x < 2 || x == undef
  s.home < 2 &&
  s.proc.all (fun p => p.cmd ∈ ["NODE_None", "NODE_Get", "NODE_GetX"] && p.cs ∈ ["CACHE_I", "CACHE_S", "CACHE_E"] &&
    dataU p.cd) &&
  nodeU s.dir.headPtr && s.memData < 2 &&
  s.uni.all (fun m => m.cmd ∈ ["UNI_None", "UNI_Get", "UNI_GetX", "UNI_Put", "UNI_PutX", "UNI_Nak"] &&
    nodeU m.proc && dataU m.data) &&
  s.inv.all (· ∈ ["INV_None", "INV_Inv", "INV_InvAck"]) && s.rp.all (· ∈ ["RP_None", "RP_Replace"]) &&
  s.wb.cmd ∈ ["WB_None", "WB_Wb"] && nodeU s.wb.proc && dataU s.wb.data &&
  s.shwb.cmd ∈ ["SHWB_None", "SHWB_ShWb", "SHWB_FAck"] && nodeU s.shwb.proc && dataU s.shwb.data &&
  s.nakc ∈ ["NAKC_None", "NAKC_Nakc"] && s.currData < 2 && s.prevData < 2 && nodeU s.pendReqSrc &&
  s.pendReqCmd ∈ ["UNI_None", "UNI_Get", "UNI_GetX", "UNI_Put", "UNI_PutX", "UNI_Nak", "Undefined"] &&
  s.fwdCmd ∈ ["UNI_None", "UNI_Get", "UNI_GetX", "UNI_Put", "UNI_PutX", "UNI_Nak"] && nodeU s.fwdSrc

def lemma23 (cmd : String) (s : St) : Bool :=
  nodes.all fun src => nodes.all fun dst =>
    !(src != dst && dst != s.home && s.uni[src]!.cmd == cmd && s.uni[src]!.proc == dst) ||
    (s.dir.pending && !s.dir.isLocal && s.pendReqSrc == src && s.fwdCmd == cmd)

def invariants : List (String × (St → Bool)) :=
  [("TypeOK", typeOK),
   ("CacheStateProp", fun s => nodes.all fun p => nodes.all fun q =>
      p == q || !(s.proc[p]!.cs == "CACHE_E" && s.proc[q]!.cs == "CACHE_E")),
   ("CacheDataProp", fun s => nodes.all fun p =>
      (s.proc[p]!.cs != "CACHE_E" || s.proc[p]!.cd == s.currData) &&
      (s.proc[p]!.cs != "CACHE_S" ||
        ((!s.collecting || s.proc[p]!.cd == s.prevData) && (s.collecting || s.proc[p]!.cd == s.currData)))),
   ("MemDataProp", fun s => s.dir.dirty || s.memData == s.currData),
   ("Lemma_1", fun s => nodes.all fun dst => s.proc[dst]!.cs != "CACHE_E" ||
      (s.dir.dirty && s.wb.cmd != "WB_Wb" && s.shwb.cmd != "SHWB_ShWb" &&
       nodes.all (fun p => p == dst || s.proc[p]!.cs != "CACHE_E") && s.uni[s.home]!.cmd != "UNI_Put" &&
       nodes.all fun q => s.uni[q]!.cmd != "UNI_PutX")),
   ("Lemma_2", lemma23 "UNI_Get"),
   ("Lemma_3", lemma23 "UNI_GetX"),
   ("Lemma_4", fun s => nodes.all fun p => !(p != s.home && s.inv[p]! == "INV_InvAck") ||
      (s.dir.pending && s.collecting && s.nakc == "NAKC_None" && s.shwb.cmd == "SHWB_None" &&
       nodes.all fun q =>
         (!(s.uni[q]!.cmd == "UNI_Get" || s.uni[q]!.cmd == "UNI_GetX") || s.uni[q]!.proc == s.home) &&
         (s.uni[q]!.cmd != "UNI_PutX" || (s.uni[q]!.proc == s.home && s.pendReqSrc == q)))),
   ("Lemma_5", fun s => nodes.all fun p => s.proc[p]!.cs != "CACHE_E" || s.proc[p]!.cd == s.currData)]

def models : List Model :=
  [Model.ofSearch "FlashProtocol" "MCFlashWithMutex.tla" "MCFlashWithMutex.cfg" (spec true) invariants
    (manifest := some 2024)
    (note := "SYMMETRY Permutations(NODE) \\union Permutations(DATA) as the least rendering over the group generated by the node swap and the data swap"),
   Model.ofSearch "FlashProtocol" "MCFlashWithMutexLive.tla" "MCFlashWithMutexLive.cfg" (spec false) []
    (manifest := some 8096)
    (note := "SPECIFICATION FairSpec; PROPERTIES ReqProgress DirProgress UniProgress InvProgress RpProgress WbProgress ShWbProgress NakcProgress are not checked")]

end TlaExamples.FlashProtocol
