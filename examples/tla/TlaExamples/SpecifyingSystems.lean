import TlaExamples.Model

/-! Transliterated from specifications/SpecifyingSystems of github.com/tlaplus/Examples (MIT licence),
the examples of Lamport's book Specifying Systems: HourClock.tla and HourClock2.tla (HourClock),
LiveHourClock.tla (Liveness), AsynchInterface.tla and Channel.tla (AsynchronousInterface),
InternalMemory.tla and WriteThroughCacheInstanced.tla as MCInternalMemory.tla, MCWriteThroughCache.tla,
MCLiveInternalMemory.tla and MCLiveWriteThroughCache.tla instantiate them (CachingMemory, Liveness),
InnerFIFOInstanced.tla as MCInnerFIFO.tla bounds it (FIFO), AlternatingBit.tla and ABCorrectness.tla
(TLC), InnerSequential.tla and InnerSerial.tla as MCInnerSequential.tla and MCInnerSerial.tla bound them
(AdvancedExamples), and
MCRealTimeHourClock.tla (RealTime). Model values are numbered from 0 in the order the config lists
them; the config's module and file paths are relative to specifications/SpecifyingSystems. -/

namespace TlaExamples.SpecifyingSystems
open LeanFM.Inductive

def dir : String := "SpecifyingSystems"

/-- Replace element i (from 0) of a list by f of it. -/
def modifyAt (l : List α) (i : Nat) (f : α → α) : List α := l.modify i f

/-! ## HourClock, HourClock2, LiveHourClock -/

namespace HourClock

def hcNxt (hr : Nat) : Nat := if hr ≠ 12 then hr + 1 else 1

def spec : Search Nat where
  init := (List.range 12).map (· + 1)
  actions := [("HCnxt", fun hr => [hcNxt hr])]
  key := toString

def hcIni (hr : Nat) : Bool := 1 ≤ hr && hr ≤ 12

end HourClock

/-! ## AsynchInterface and Channel (Data = {d1, d2, d3}) -/

namespace Asynch

structure St where
  val : Nat
  rdy : Nat
  ack : Nat

def data : List Nat := [0, 1, 2]

def spec : Search St where
  init := data.flatMap fun v => [0, 1].map fun r => ⟨v, r, r⟩
  actions :=
    [("Send", fun s => if s.rdy = s.ack then data.map fun v => { s with val := v, rdy := 1 - s.rdy } else []),
     ("Rcv", fun s => if s.rdy ≠ s.ack then [{ s with ack := 1 - s.ack }] else [])]
  key := fun s => s!"{s.val},{s.rdy},{s.ack}"

def typeInvariant (s : St) : Bool := s.val < 3 && s.rdy ≤ 1 && s.ack ≤ 1

end Asynch

/-! ## The memory interface: InternalMemory and WriteThroughCache -/

namespace Memory

/-- A value of buf or of memInt's second component: NoVal, a value, or a request
[op |-> "Rd", adr |-> a] or [op |-> "Wr", adr |-> a, val |-> v]. -/
inductive Item where
  | noVal
  | val (v : Nat)
  | rd (a : Nat)
  | wr (a v : Nat)
  deriving BEq, Inhabited

def Item.render : Item → String
  | .noVal => "N"
  | .val v => s!"v{v}"
  | .rd a => s!"R{a}"
  | .wr a v => s!"W{a},{v}"

def Item.isReq : Item → Bool
  | .rd _ | .wr .. => true
  | _ => false

def Item.adr : Item → Nat
  | .rd a | .wr a _ => a
  | _ => 0

structure Consts where
  procs : List Nat
  adrs : List Nat
  vals : List Nat

def Consts.mreq (c : Consts) : List Item :=
  c.adrs.map .rd ++ c.adrs.flatMap fun a => c.vals.map (.wr a)

/-- All functions from the addresses to the values. -/
def Consts.mems (c : Consts) : List (List Nat) :=
  c.adrs.foldr (fun _ acc => c.vals.flatMap fun v => acc.map (v :: ·)) [[]]

def Consts.typeItem (c : Consts) : Item → Bool
  | .noVal => true
  | .val v => c.vals.contains v
  | .rd a => c.adrs.contains a
  | .wr a v => c.adrs.contains a && c.vals.contains v

namespace Internal

structure St where
  memInt : Nat × Item
  mem : List Nat
  /-- "rdy", "busy" or "done". -/
  ctl : List String
  buf : List Item

def spec (c : Consts) : Search St where
  init := c.mems.map fun m => ⟨(0, .noVal), m, c.procs.map fun _ => "rdy", c.procs.map fun _ => .noVal⟩
  actions :=
    [("Req", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "rdy" then [] else
        c.mreq.map fun r => { s with memInt := (p, r), buf := s.buf.set p r, ctl := s.ctl.set p "busy" }),
     ("Do", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "busy" then [] else
        match s.buf[p]! with
        | .wr a v => [{ s with mem := s.mem.set a v, buf := s.buf.set p .noVal, ctl := s.ctl.set p "done" }]
        | .rd a => [{ s with buf := s.buf.set p (.val s.mem[a]!), ctl := s.ctl.set p "done" }]
        | _ => []),
     ("Rsp", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "done" then [] else
        [{ s with memInt := (p, s.buf[p]!), ctl := s.ctl.set p "rdy" }])]
  key := fun s => s!"{s.memInt.1},{s.memInt.2.render}|{s.mem}|{s.ctl}|{",".intercalate (s.buf.map Item.render)}"

def typeInvariant (c : Consts) (s : St) : Bool :=
  s.mem.all c.vals.contains && s.ctl.all (· ∈ ["rdy", "busy", "done"]) && s.buf.all c.typeItem

end Internal

namespace Cache

structure St where
  memInt : Nat × Item
  wmem : List Nat
  /-- "rdy", "busy", "waiting" or "done". -/
  ctl : List String
  buf : List Item
  /-- cache[p][a]: none is NoVal. -/
  cache : List (List (Option Nat))
  memQ : List (Nat × Item)

def vmem (s : St) : List Nat :=
  s.memQ.foldl (fun m (_, r) => match r with | .wr a v => m.set a v | _ => m) s.wmem

def spec (c : Consts) (qLen : Nat) : Search St where
  init := c.mems.map fun m =>
    ⟨(0, .noVal), m, c.procs.map fun _ => "rdy", c.procs.map fun _ => .noVal,
     c.procs.map fun _ => c.adrs.map fun _ => none, []⟩
  actions :=
    [("Req", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "rdy" then [] else
        c.mreq.map fun r => { s with memInt := (p, r), buf := s.buf.set p r, ctl := s.ctl.set p "busy" }),
     ("Rsp", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "done" then [] else
        [{ s with memInt := (p, s.buf[p]!), ctl := s.ctl.set p "rdy" }]),
     ("RdMiss", fun s => c.procs.flatMap fun p =>
        match s.ctl[p]!, s.buf[p]! with
        | "busy", .rd a =>
          if s.cache[p]![a]!.isNone ∧ s.memQ.length < qLen then
            [{ s with memQ := s.memQ ++ [(p, s.buf[p]!)], ctl := s.ctl.set p "waiting" }] else []
        | _, _ => []),
     ("DoRd", fun s => c.procs.flatMap fun p =>
        if s.ctl[p]! ≠ "busy" ∧ s.ctl[p]! ≠ "waiting" then [] else
        match s.buf[p]! with
        | .rd a => match s.cache[p]![a]! with
          | some v => [{ s with buf := s.buf.set p (.val v), ctl := s.ctl.set p "done" }]
          | none => []
        | _ => []),
     ("DoWr", fun s => c.procs.flatMap fun p =>
        match s.ctl[p]!, s.buf[p]! with
        | "busy", .wr a v =>
          if s.memQ.length < qLen then
            [{ s with cache := c.procs.map fun q =>
                        if p = q ∨ s.cache[q]![a]!.isSome then s.cache[q]!.set a (some v) else s.cache[q]!,
                      memQ := s.memQ ++ [(p, s.buf[p]!)], buf := s.buf.set p .noVal,
                      ctl := s.ctl.set p "done" }] else []
        | _, _ => []),
     ("Evict", fun s => c.procs.flatMap fun p => c.adrs.filterMap fun a =>
        if s.ctl[p]! = "waiting" ∧ s.buf[p]!.adr = a then none
        else some { s with cache := modifyAt s.cache p (·.set a none) }),
     ("MemQWr", fun s => match s.memQ with
        | (_, .wr a v) :: rest => [{ s with wmem := s.wmem.set a v, memQ := rest }]
        | _ => []),
     ("MemQRd", fun s => match s.memQ with
        | (p, .rd a) :: rest =>
          [{ s with memQ := rest, cache := modifyAt s.cache p (·.set a (some (vmem s)[a]!)) }]
        | _ => [])]
  key := fun s =>
    s!"{s.memInt.1},{s.memInt.2.render}|{s.wmem}|{s.ctl}|{",".intercalate (s.buf.map Item.render)}|{s.cache}|" ++
      ",".intercalate (s.memQ.map fun (p, r) => s!"{p}:{r.render}")

def typeInvariant (c : Consts) (s : St) : Bool :=
  s.wmem.all c.vals.contains && s.ctl.all (· ∈ ["rdy", "busy", "waiting", "done"]) &&
  s.buf.all c.typeItem && s.cache.all (·.all fun v => v.all c.vals.contains) &&
  s.memQ.all fun (p, r) => c.procs.contains p && r.isReq && c.typeItem r

def coherence (c : Consts) (s : St) : Bool :=
  c.procs.all fun p => c.procs.all fun q => c.adrs.all fun a =>
    match s.cache[p]![a]!, s.cache[q]![a]! with
    | some x, some y => x = y
    | _, _ => true

/-- LM_Inner_TypeInvariant: the refinement mapping's omem, octl and obuf are well typed. -/
def lmInnerTypeInvariant (c : Consts) (s : St) : Bool :=
  (vmem s).all c.vals.contains &&
  (s.ctl.map fun x => if x = "waiting" then "busy" else x).all (· ∈ ["rdy", "busy", "done"]) &&
  s.buf.all c.typeItem

end Cache
end Memory

/-! ## InnerFIFO (Message = {m1, m2, m3}) -/

namespace FIFO

structure Chan where
  val : Nat
  rdy : Nat
  ack : Nat

def Chan.render (c : Chan) : String := s!"{c.val},{c.rdy},{c.ack}"

structure St where
  inC : Chan
  outC : Chan
  q : List Nat

def msgs : List Nat := [0, 1, 2]

def chanInits : List Chan := msgs.flatMap fun v => [0, 1].map fun r => ⟨v, r, r⟩

def spec : Search St where
  init := chanInits.flatMap fun i => chanInits.map fun o => ⟨i, o, []⟩
  actions :=
    [("SSend", fun s => if s.inC.rdy = s.inC.ack then
        msgs.map fun m => { s with inC := { s.inC with val := m, rdy := 1 - s.inC.rdy } } else []),
     ("BufRcv", fun s => if s.inC.rdy ≠ s.inC.ack then
        [{ s with inC := { s.inC with ack := 1 - s.inC.ack }, q := s.q ++ [s.inC.val] }] else []),
     ("BufSend", fun s => match s.q with
        | h :: t => if s.outC.rdy = s.outC.ack then
            [{ s with outC := { s.outC with val := h, rdy := 1 - s.outC.rdy }, q := t }] else []
        | [] => []),
     ("RRcv", fun s => if s.outC.rdy ≠ s.outC.ack then
        [{ s with outC := { s.outC with ack := 1 - s.outC.ack } }] else [])]
  key := fun s => s!"{s.inC.render}|{s.outC.render}|{s.q}"

def typeInvariant (s : St) : Bool :=
  [s.inC, s.outC].all (fun c => c.val < 3 && c.rdy ≤ 1 && c.ack ≤ 1) && s.q.all (· < 3)

end FIFO

/-! ## AlternatingBit and ABCorrectness (Data = {d1, d2}) -/

namespace AB

def data : List Nat := [0, 1]

structure C where
  sBit : Nat
  sAck : Nat
  rBit : Nat
  sent : Nat
  rcvd : Nat

def C.render (s : C) : String := s!"{s.sBit},{s.sAck},{s.rBit},{s.sent},{s.rcvd}"

def cInits : List C :=
  [0, 1].flatMap fun b => data.flatMap fun s => data.map fun r => ⟨b, b, b, s, r⟩

def abcSpec : Search C where
  init := cInits
  actions :=
    [("CSndNewValue", fun s => if s.sAck = s.sBit then
        data.map fun d => { s with sent := d, sBit := 1 - s.sBit } else []),
     ("CRcvMsg", fun s => if s.rBit ≠ s.sBit then [{ s with rBit := s.sBit, rcvd := s.sent }] else []),
     ("CRcvAck", fun s => if s.rBit ≠ s.sAck then [{ s with sAck := s.rBit }] else [])]
  key := C.render

def typeInv (s : C) : Bool := s.sBit ≤ 1 && s.sAck ≤ 1 && s.rBit ≤ 1 && s.sent < 2 && s.rcvd < 2

structure St where
  msgQ : List (Nat × Nat)
  ackQ : List Nat
  c : C

/-- Every way of removing one element. -/
def loseOne (q : List α) : List (List α) := (List.range q.length).map q.eraseIdx

def abSpec : Search St where
  init := cInits.map fun c => ⟨[], [], c⟩
  actions :=
    [("SndNewValue", fun s => if s.c.sAck = s.c.sBit then
        data.map fun d => { s with c := { s.c with sent := d, sBit := 1 - s.c.sBit },
                                   msgQ := s.msgQ ++ [(1 - s.c.sBit, d)] } else []),
     ("ReSndMsg", fun s => if s.c.sAck ≠ s.c.sBit then [{ s with msgQ := s.msgQ ++ [(s.c.sBit, s.c.sent)] }]
        else []),
     ("RcvMsg", fun s => match s.msgQ with
        | (b, d) :: t => [{ s with msgQ := t, c := { s.c with rBit := b, rcvd := d } }]
        | [] => []),
     ("SndAck", fun s => [{ s with ackQ := s.ackQ ++ [s.c.rBit] }]),
     ("RcvAck", fun s => match s.ackQ with
        | b :: t => [{ s with ackQ := t, c := { s.c with sAck := b } }]
        | [] => []),
     ("LoseMsg", fun s => (loseOne s.msgQ).map fun q => { s with msgQ := q }),
     ("LoseAck", fun s => (loseOne s.ackQ).map fun q => { s with ackQ := q })]
  key := fun s => s!"{s.msgQ}|{s.ackQ}|{s.c.render}"

def abTypeInv (s : St) : Bool :=
  s.msgQ.all (fun (b, d) => b ≤ 1 && d < 2) && s.ackQ.all (· ≤ 1) && typeInv s.c

end AB

/-! ## InnerSequential (Reg = {r1}, Adr = {a1}, Val = {v1, v2}, Proc = {p1, p2}) -/

namespace Sequential

def procs : List Nat := [0, 1]
def regs : List Nat := [0]
def adrs : List Nat := [0]
def vals : List Nat := [0, 1]

/-- A register value [adr |-> a, val |-> v, op |-> op], op "Rd", "Wr" or "Free". -/
structure RV where
  adr : Nat
  val : Nat
  op : String
  deriving BEq, Inhabited

def RV.render (r : RV) : String := s!"{r.op}{r.adr},{r.val}"

/-- An entry [req |-> req, reg |-> reg] of opQ, reg none being Done. -/
structure Entry where
  req : RV
  reg : Option Nat

def Entry.render (e : Entry) : String := s!"{e.req.render}@{e.reg}"

structure St where
  regFile : List (List RV)
  opQ : List (List Entry)
  mem : List Nat

def requests : List RV :=
  ["Rd", "Wr"].flatMap fun op => adrs.flatMap fun a => vals.map fun v => ⟨a, v, op⟩

def frees : List RV := adrs.flatMap fun a => vals.map fun v => ⟨a, v, "Free"⟩

/-- All functions from `dom` to `cod`. -/
def funs (dom : List Nat) (cod : List α) : List (List α) :=
  dom.foldr (fun _ acc => cod.flatMap fun v => acc.map (v :: ·)) [[]]

def setRV (s : St) (p r : Nat) (v : RV) : List (List RV) := modifyAt s.regFile p (·.set r v)

def spec : Search St where
  init := (funs procs (funs regs frees)).flatMap fun rf => (funs adrs vals).map fun m =>
    ⟨rf, procs.map fun _ => [], m⟩
  actions :=
    [("IssueRequest", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        if s.regFile[p]![r]!.op ≠ "Free" then [] else
        requests.map fun req => { s with regFile := setRV s p r req,
                                         opQ := modifyAt s.opQ p (· ++ [⟨req, some r⟩]) }),
     ("RespondToRd", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        let rv := s.regFile[p]![r]!
        if rv.op ≠ "Rd" then [] else
        match s.opQ[p]!.findIdx? (·.reg == some r) with
        | none => []
        | some idx => vals.map fun v =>
          { s with regFile := setRV s p r { rv with val := v, op := "Free" },
                   opQ := modifyAt s.opQ p fun q => modifyAt q idx fun e => ⟨{ e.req with val := v }, none⟩ }),
     ("RespondToWr", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        let rv := s.regFile[p]![r]!
        if rv.op ≠ "Wr" then [] else
        match s.opQ[p]!.findIdx? (·.reg == some r) with
        | none => []
        | some idx => [{ s with regFile := setRV s p r { rv with op := "Free" },
                                opQ := modifyAt s.opQ p fun q => modifyAt q idx fun e => { e with reg := none } }]),
     ("Internal", fun s => procs.flatMap fun p =>
        match s.opQ[p]! with
        | h :: t =>
          if h.reg.isSome then [] else
          let mem' := if h.req.op = "Rd" then s.mem else s.mem.set h.req.adr h.req.val
          if h.req.op = "Rd" ∧ s.mem[h.req.adr]! ≠ h.req.val then [] else
          [{ s with mem := mem', opQ := s.opQ.set p t }]
        | [] => [])]
  key := fun s => s!"{s.regFile.map (·.map RV.render)}|{s.opQ.map (·.map Entry.render)}|{s.mem}"

def dataInvariant (s : St) : Bool :=
  s.regFile.all (·.all fun rv => adrs.contains rv.adr && vals.contains rv.val) &&
  s.mem.all vals.contains &&
  procs.all fun p => regs.all fun r =>
    (s.opQ[p]!.filter (·.reg == some r)).length = (if s.regFile[p]![r]!.op = "Free" then 0 else 1)

def constraint (maxQLen : Nat) (s : St) : Bool := s.opQ.all (·.length ≤ maxQLen)

end Sequential

/-! ## InnerSerial as MCInnerSerial.tla bounds it (Reg = {r1}, Adr = {a1}, Val = {v1, v2},
Proc = {p1, p2}, InitMem = [a1 |-> v1], MaxQLen = 1, Nat = 0..1). An operation identifier
[proc |-> p, idx |-> i] is the pair (p, i), i counted from 1. -/

namespace Serial

open Sequential (procs regs adrs vals RV requests frees funs)

abbrev OpId := Nat × Nat

def initMem (_ : Nat) : Nat := 0

/-- An entry of opQ: req, reg (none is Done), and source when the entry has that field
(some none is InitWr). -/
structure Entry where
  req : RV
  reg : Option Nat
  source : Option (Option OpId)
  deriving Inhabited

def Entry.render (e : Entry) : String := s!"{e.req.render}@{e.reg}<{e.source}"

structure St where
  regFile : List (List RV)
  opQ : List (List Entry)
  /-- A set of pairs of operation identifiers, sorted. -/
  opOrder : List (OpId × OpId)

def opId (opQ : List (List Entry)) : List OpId :=
  procs.flatMap fun p => (List.range opQ[p]!.length).map fun i => (p, i + 1)

def opIdQ (opQ : List (List Entry)) (oi : OpId) : Entry := opQ[oi.1]![oi.2 - 1]!

def goodSource (opQ : List (List Entry)) (oi : OpId) : List (Option OpId) :=
  none :: ((opId opQ).filter fun o =>
    (opIdQ opQ o).req.op = "Wr" && (opIdQ opQ o).req.adr = (opIdQ opQ oi).req.adr).map some

def permutations : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

/-- The strict total orders on the operations, each as its set of ordered pairs. -/
def totalOrders (ops : List OpId) : List (List (OpId × OpId)) :=
  (permutations ops).map fun p =>
    (List.range p.length).flatMap fun i => (List.range p.length).filterMap fun j =>
      if i < j then some (p[i]!, p[j]!) else none

def serializable (opQ : List (List Entry)) (opOrder : List (OpId × OpId)) : Bool :=
  let ops := opId opQ
  (totalOrders ops).any fun r =>
    opOrder.all r.contains &&
    ops.all (fun oi => ops.all fun oj => !(oi.1 = oj.1 && oi.2 < oj.2) || r.contains (oi, oj)) &&
    ops.all fun oi => match (opIdQ opQ oi).source with
      | none => true
      | some src => !((goodSource opQ oi).any fun oj => match oj with
          | none => false
          | some oj => r.contains (oj, oi) && (match src with
              | none => true
              | some s => r.contains (s, oj)))

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => (subsets xs).flatMap fun s => [s, x :: s]

/-- The order of pairs by their number (procs and indices are single digits here). -/
def pairCode (a : OpId × OpId) : Nat := ((a.1.1 * 10 + a.1.2) * 10 + a.2.1) * 10 + a.2.2

def pairLe (a b : OpId × OpId) : Bool := pairCode a ≤ pairCode b

/-- UpdateOpOrder: every opOrder' over the new operations containing opOrder and serializable. -/
def updateOpOrder (s : St) (regFile : List (List RV)) (opQ : List (List Entry)) : List St :=
  let ops := opId opQ
  let pairs := ops.flatMap fun a => ops.map fun b => (a, b)
  (subsets pairs).filterMap fun o =>
    if s.opOrder.all o.contains && serializable opQ o then
      some ⟨regFile, opQ, o.mergeSort pairLe⟩
    else none

def setRV (s : St) (p r : Nat) (v : RV) : List (List RV) := modifyAt s.regFile p (·.set r v)

def spec : Search St where
  init := (funs procs (funs regs frees)).map fun rf => ⟨rf, procs.map fun _ => [], []⟩
  actions :=
    [("IssueRequest", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        if s.regFile[p]![r]!.op ≠ "Free" then [] else
        requests.flatMap fun req => updateOpOrder s (setRV s p r req)
          (modifyAt s.opQ p (· ++ [⟨req, some r, none⟩]))),
     ("RespondToRd", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        let req := s.regFile[p]![r]!
        if req.op ≠ "Rd" then [] else
        match s.opQ[p]!.findIdx? (·.reg == some r) with
        | none => []
        | some i => (goodSource s.opQ (p, i + 1)).flatMap fun src =>
          let v := match src with
            | none => initMem req.adr
            | some o => (opIdQ s.opQ o).req.val
          updateOpOrder s (setRV s p r { req with val := v, op := "Free" })
            (modifyAt s.opQ p fun q => q.set i ⟨{ req with val := v }, none, some src⟩)),
     ("RespondToWr", fun s => procs.flatMap fun p => regs.flatMap fun r =>
        let rv := s.regFile[p]![r]!
        if rv.op ≠ "Wr" then [] else
        match s.opQ[p]!.findIdx? (·.reg == some r) with
        | none => []
        | some i => updateOpOrder s (setRV s p r { rv with op := "Free" })
            (modifyAt s.opQ p fun q => modifyAt q i fun e => { e with reg := none })),
     ("Internal", fun s => updateOpOrder s s.regFile s.opQ)]
  key := fun s => s!"{s.regFile.map (·.map RV.render)}|{s.opQ.map (·.map Entry.render)}|{s.opOrder}"

def dataInvariant (s : St) : Bool :=
  let ops := opId s.opQ
  s.regFile.all (·.all fun rv => adrs.contains rv.adr && vals.contains rv.val) &&
  s.opOrder.all (fun (a, b) => ops.contains a && ops.contains b) &&
  ops.all (fun oi =>
    let e := opIdQ s.opQ oi
    (match e.source with
     | none => true
     | some src => (goodSource s.opQ oi).contains src &&
        e.req.val = (match src with
          | none => initMem e.req.adr
          | some o => (opIdQ s.opQ o).req.val)) &&
    (match e.reg with
     | none => true
     | some r => e.req == s.regFile[oi.1]![r]!)) &&
  procs.all fun p => regs.all fun r =>
    (s.opQ[p]!.filter (·.reg == some r)).length = (if s.regFile[p]![r]!.op = "Free" then 0 else 1)

def constraint (maxQLen : Nat) (s : St) : Bool := s.opQ.all (·.length ≤ maxQLen)

end Serial

/-! ## MCRealTimeHourClock (Rho = 1, MaxReal = 5, SecondsPerHour = 2) -/

namespace RealTime

structure St where
  hr : Nat
  now : Nat
  t : Nat

def rho : Nat := 1
def maxReal : Nat := 5
def secondsPerHour : Nat := 2

/-- BigNext: [NowNext]_now /\ [HCnxt]_hr /\ TNext with the two timer bounds. Either time advances
with the hour unchanged, or the hour ticks with time unchanged, or nothing changes. -/
def bigNext (s : St) : List St :=
  let ticks := (List.range (maxReal + 1)).filter (· > s.now) |>.map fun n =>
    ({ s with now := n, t := s.t + (n - s.now) } : St)
  let hour : List St := if s.t ≥ secondsPerHour - rho then [{ s with hr := HourClock.hcNxt s.hr, t := 0 }] else []
  (ticks ++ hour ++ [s]).filter (·.t ≤ secondsPerHour + rho)

def spec : Search St where
  init := (List.range 12).flatMap fun h => (List.range (maxReal + 1)).map fun n => ⟨h + 1, n, 0⟩
  actions := [("BigNext", bigNext)]
  key := fun s => s!"{s.hr},{s.now},{s.t}"

end RealTime

open Memory in
def models : List Model :=
  let mem3 : Consts := ⟨[0, 1], [0, 1, 2], [0, 1]⟩
  let mem1 : Consts := ⟨[0, 1], [0], [0, 1]⟩
  [Model.ofSearch dir "HourClock/HourClock.tla" "HourClock/HourClock.cfg" HourClock.spec
    [("HCini", HourClock.hcIni)] (manifest := some 12),
   Model.ofSearch dir "HourClock/HourClock2.tla" "HourClock/HourClock2.cfg" HourClock.spec []
    (manifest := some 12) (note := "PROPERTY HC2 (temporal) is not checked"),
   Model.ofSearch dir "Liveness/LiveHourClock.tla" "Liveness/LiveHourClock.cfg" HourClock.spec []
    (manifest := some 12)
    (note := "PROPERTIES AlwaysTick, AllTimes and TypeInvariance (temporal) are not checked"),
   Model.ofSearch dir "AsynchronousInterface/AsynchInterface.tla" "AsynchronousInterface/AsynchInterface.cfg"
    Asynch.spec [("TypeInvariant", Asynch.typeInvariant)] (manifest := some 12),
   Model.ofSearch dir "AsynchronousInterface/Channel.tla" "AsynchronousInterface/Channel.cfg"
    Asynch.spec [("TypeInvariant", Asynch.typeInvariant)] (manifest := some 12)
    (note := "chan is the record [val, rdy, ack], the same state graph as AsynchInterface"),
   Model.ofSearch dir "CachingMemory/MCInternalMemory.tla" "CachingMemory/MCInternalMemory.cfg"
    (Internal.spec mem3) [("TypeInvariant", Internal.typeInvariant mem3)] (manifest := some 4408),
   Model.ofSearch dir "Liveness/MCLiveInternalMemory.tla" "Liveness/MCLiveInternalMemory.cfg"
    (Internal.spec mem3) [] (manifest := some 4408)
    (note := "PROPERTY LivenessProperty and Liveness (temporal) are not checked"),
   Model.ofSearch dir "CachingMemory/MCWriteThroughCache.tla" "CachingMemory/MCWriteThroughCache.cfg"
    (Cache.spec mem1 1)
    [("TypeInvariant", Cache.typeInvariant mem1), ("Coherence", Cache.coherence mem1),
     ("LM_Inner_TypeInvariant", Cache.lmInnerTypeInvariant mem1)] (manifest := some 5196)
    (note := "PROPERTY LM_Inner_ISpec (temporal) is not checked"),
   Model.ofSearch dir "Liveness/MCLiveWriteThroughCache.tla" "Liveness/MCLiveWriteThroughCache.cfg"
    (Cache.spec mem1 1) [] (manifest := some 5196)
    (note := "PROPERTY LM_Inner_LISpec and LM_Inner_Liveness (temporal) are not checked"),
   Model.ofSearch dir "FIFO/MCInnerFIFO.tla" "FIFO/MCInnerFIFO.cfg" FIFO.spec
    [("TypeInvariant", FIFO.typeInvariant)] (constraint := fun s => decide (s.q.length ≤ 3))
    (manifest := some 3864),
   Model.ofSearch dir "TLC/ABCorrectness.tla" "TLC/ABCorrectness.cfg" AB.abcSpec
    [("TypeInv", AB.typeInv)] (manifest := some 20),
   Model.ofSearch dir "TLC/MCAlternatingBit.tla" "TLC/MCAlternatingBit.cfg" AB.abSpec
    [("ABTypeInv", AB.abTypeInv)]
    (constraint := fun s => decide (s.msgQ.length ≤ 2 ∧ s.ackQ.length ≤ 2)) (manifest := some 240)
    (note := "PROPERTIES ABCSpec and SentLeadsToRcvd (temporal) are not checked"),
   Model.ofSearch dir "AdvancedExamples/MCInnerSequential.tla" "AdvancedExamples/MCInnerSequential.cfg"
    Sequential.spec [("DataInvariant", Sequential.dataInvariant)]
    (constraint := Sequential.constraint 2) (manifest := some 3528)
    (note := "PROPERTY AlwaysResponds (temporal) is not checked"),
   Model.ofSearch dir "AdvancedExamples/MCInnerSerial.tla" "AdvancedExamples/MCInnerSerial.cfg" (tlc := some 195)
    Serial.spec [("DataInvariant", Serial.dataInvariant)] (constraint := Serial.constraint 1)
    (note := "PROPERTY AlwaysResponds (temporal) is not checked"),
   Model.ofSearch dir "RealTime/MCRealTimeHourClock.tla" "RealTime/MCRealTimeHourClock.cfg" (tlc := some 216) (result := "liveness") RealTime.spec []
    (note := "PROPERTY ErrorTemporal (temporal), which TLC finds violated, is not checked")]

end TlaExamples.SpecifyingSystems

-- not included: AsynchronousInterface/PrintValues.cfg and SimpleMath/SimpleMath.cfg: modules with no variables (TLC evaluates their ASSUMEs and prints, 0 states); nothing to explore
-- not included: the AP*.cfg models (AsynchronousInterface, Composing, FIFO, HourClock, Liveness): mode "symbolic" (Apalache), not TLC's exhaustive search
