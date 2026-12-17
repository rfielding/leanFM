import TlaExamples.Model

/-! Transliterated from specifications/ewd998 of github.com/tlaplus/Examples (MIT licence):
AsyncTerminationDetection.tla (N = 4, CONSTRAINT StateConstraint), EWD998ChanID.tla (five nodes,
CONSTRAINT EWD998ChanStateConstraint, VIEW View) and EWD998PCal.tla (its PlusCal translation, N = 3,
CONSTRAINT StateConstraint). Nodes are 0..N-1; a color is a Bool, true for black. -/

namespace TlaExamples.Ewd998
open LeanFM.Inductive

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bools k).flatMap fun l => [false, true].map (· :: l)

/-! ### AsyncTerminationDetection.tla -/

structure Async where
  active : List Bool
  pending : List Nat
  terminationDetected : Bool

def Async.terminated (s : Async) : Bool := s.active.all (!·) && s.pending.all (· = 0)

def async (N : Nat) : Search Async where
  init := (bools N).flatMap fun a =>
    let s : Async := ⟨a, List.replicate N 0, false⟩
    [s, { s with terminationDetected := s.terminated }]
  actions :=
    ((List.range N).map fun i => (s!"RcvMsg({i})", fun s =>
      if s.pending[i]! > 0 then [{ s with active := s.active.set i true, pending := s.pending.set i (s.pending[i]! - 1) }]
      else [])) ++
    ((List.range N).map fun i => (s!"Terminate({i})", fun s =>
      if s.active[i]! then
        let t := { s with active := s.active.set i false }
        [t, { t with terminationDetected := t.terminated }]
      else [])) ++
    ((List.range N).flatMap fun i => (List.range N).map fun j => (s!"SendMsg({i},{j})", fun s =>
      if s.active[i]! then [{ s with pending := s.pending.set j (s.pending[j]! + 1) }] else [])) ++
    [("DetectTermination", fun s => if s.terminated then [{ s with terminationDetected := true }] else [])]
  key := fun s => s!"{s.active}|{s.pending}|{s.terminationDetected}"

/-! ### EWD998ChanID.tla

The nodes are numbered by EWD998ChanID's node2nat: the Initiator is 0 and RingOfNodes sends node i
to i - 1 (0 to N - 1), whichever model values TLC's CHOOSE picks. -/

inductive Msg where
  | tok (q : Int) (color : Bool) (vc : List Nat)
  | pl (src : Nat) (vc : List Nat)
  deriving Inhabited

/-- The message as EWD998ChanInbox shows it (no vector clock, no source). -/
def Msg.view : Msg → String
  | .tok q c _ => s!"tok{q}.{c}"
  | .pl _ _ => "pl"

def Msg.render : Msg → String
  | .tok q c vc => s!"tok{q}.{c}.{vc}"
  | .pl src vc => s!"pl{src}.{vc}"

def Msg.isTok : Msg → Bool | .tok .. => true | _ => false
def Msg.isPl : Msg → Bool | .pl .. => true | _ => false
def Msg.vc : Msg → List Nat | .tok _ _ vc => vc | .pl _ vc => vc

structure Chan where
  active : List Bool
  color : List Bool
  counter : List Int
  inbox : List (List Msg)
  clock : List (List Nat)
  passes : Int

def merge (n : Nat) (r l : List Nat) : List Nat :=
  (List.range l.length).map fun m => if m = n then l[m]! + 1 else max r[m]! l[m]!

def Chan.terminated (s : Chan) : Bool := s.active.all (!·) && s.inbox.all fun b => !b.any Msg.isPl

def Chan.terminationDetected (s : Chan) : Bool :=
  s.inbox[0]!.any (fun | .tok q c _ => !c && q + s.counter[0]! = 0 | _ => false) &&
  !s.color[0]! && !s.active[0]!

def chanInit (N : Nat) : Chan :=
  let clock := (List.range N).map fun n => (List.range N).map fun m => if n = 0 ∧ m = 0 then 1 else 0
  let s : Chan := ⟨List.replicate N false, List.replicate N true, List.replicate N 0,
    (List.range N).map (fun n => if n = N - 2 then [.tok 0 true clock[n]!] else []), clock, -1⟩
  { s with passes := if s.terminated then 0 else -1 }

def removeAt (l : List α) (j : Nat) : List α := l.eraseIdx j

def chan (N : Nat) : Search Chan where
  init := [chanInit N]
  actions := (List.range N).flatMap fun n =>
    let ring := (n + N - 1) % N
    let indices (s : Chan) := List.range s.inbox[n]!.length
    [(s!"InitiateProbe({n})", fun s =>
      if n ≠ 0 then [] else (indices s).filterMap fun j =>
        match s.inbox[n]![j]! with
        | .tok q c vc =>
          if c || s.color[0]! || s.counter[0]! + q ≠ 0 then
            let ck := merge n vc s.clock[n]!
            let inbox := (s.inbox.set n (removeAt s.inbox[n]! j))
            some { s with clock := s.clock.set n ck,
                          inbox := inbox.set ring (inbox[ring]! ++ [.tok 0 false ck]),
                          color := s.color.set 0 false,
                          passes := if s.passes ≥ 0 then s.passes + 1 else s.passes }
          else none
        | _ => none),
     (s!"PassToken({n})", fun s =>
      if n = 0 || s.active[n]! then [] else (indices s).filterMap fun j =>
        match s.inbox[n]![j]! with
        | .tok q c vc =>
          let ck := merge n vc s.clock[n]!
          let inbox := (s.inbox.set n (removeAt s.inbox[n]! j))
          some { s with clock := s.clock.set n ck,
                        inbox := inbox.set ring (inbox[ring]! ++ [.tok (q + s.counter[n]!) (s.color[n]! || c) ck]),
                        color := s.color.set n false,
                        passes := if s.passes ≥ 0 then s.passes + 1 else s.passes }
        | _ => none),
     (s!"SendMsg({n})", fun s =>
      if !s.active[n]! then [] else
        let ck := s.clock[n]!.set n (s.clock[n]![n]! + 1)
        ((List.range N).filter (· ≠ n)).map fun j =>
          { s with counter := s.counter.set n (s.counter[n]! + 1), clock := s.clock.set n ck,
                   inbox := s.inbox.set j (s.inbox[j]! ++ [.pl n ck]) }),
     (s!"RecvMsg({n})", fun s =>
      (indices s).filterMap fun j =>
        let m := s.inbox[n]![j]!
        if m.isPl then
          some { s with counter := s.counter.set n (s.counter[n]! - 1), color := s.color.set n true,
                        active := s.active.set n true, inbox := s.inbox.set n (removeAt s.inbox[n]! j),
                        clock := s.clock.set n (merge n m.vc s.clock[n]!) }
        else none),
     (s!"Deactivate({n})", fun s =>
      if !s.active[n]! then [] else
        let t := { s with active := s.active.set n false, clock := s.clock.set n (s.clock[n]!.set n (s.clock[n]![n]! + 1)) }
        [{ t with passes := if t.terminated then 0 else s.passes }])]
  -- VIEW View == ⟨active, color, counter, EWD998ChanInbox, passes⟩.
  key := fun s => s!"{s.active}|{s.color}|{s.counter}|{s.inbox.map (·.map Msg.view)}|{s.passes}"

/-! ### EWD998PCal.tla -/

/-- A node's bag of messages: how many payload messages, and the token if it holds one. -/
structure PCal where
  pl : List Nat
  tok : List (Option (Int × Bool))
  active : List Bool
  color : List Bool
  counter : List Int

def pcal (N : Nat) : Search PCal where
  init := (bools N).map fun a =>
    ⟨List.replicate N 0, (List.range N).map (fun n => if n = 0 then some (0, true) else none), a,
     List.replicate N true, List.replicate N 0⟩
  actions := (List.range N).flatMap fun self =>
    [(s!"send({self})", fun s =>
      if !s.active[self]! then [] else ((List.range N).filter (· ≠ self)).map fun to =>
        { s with pl := s.pl.set to (s.pl[to]! + 1), counter := s.counter.set self (s.counter[self]! + 1) }),
     (s!"receive({self})", fun s =>
      if s.pl[self]! = 0 then [] else
        [{ s with pl := s.pl.set self (s.pl[self]! - 1), counter := s.counter.set self (s.counter[self]! - 1),
                  active := s.active.set self true, color := s.color.set self true }]),
     (s!"terminate({self})", fun s => [{ s with active := s.active.set self false }]),
     (s!"passToken({self})", fun s =>
      match s.tok[self]! with
      | some (q, c) =>
        if self ≠ 0 ∧ !s.active[self]! then
          [{ s with tok := (s.tok.set self none).set (self - 1) (some (q + s.counter[self]!, s.color[self]! || c)),
                    color := s.color.set self false }]
        else []
      | none => []),
     (s!"initiateToken({self})", fun s =>
      match s.tok[self]! with
      | some (q, c) =>
        if self = 0 ∧ (s.color[self]! || q + s.counter[self]! ≠ 0 || c) then
          [{ s with tok := (s.tok.set self none).set (N - 1) (some (0, false)), color := s.color.set self false }]
        else []
      | none => [])]
  key := fun s => s!"{s.pl}|{s.tok}|{s.active}|{s.color}|{s.counter}"

def models : List Model :=
  [Model.ofSearch "ewd998" "AsyncTerminationDetection.tla" "AsyncTerminationDetection.cfg" (async 4)
    [("TypeOK", fun _ => true), ("Safe", fun s => !s.terminationDetected || s.terminated)]
    (constraint := fun s => s.pending.all (· ≤ 3)) (manifest := some 4097)
    (note := "PROPERTIES Quiescence and Live are not checked."),
   Model.ofSearch "ewd998" "EWD998ChanID.tla" "EWD998ChanID.cfg" (chan 5)
    [("EWD998Safe", fun s => !s.terminationDetected || s.terminated), ("Max3TokenRounds", fun s => s.passes ≤ 15)]
    (constraint := fun s => s.inbox.all (fun b => b.countP Msg.isPl < 3) && s.counter.all (· ≤ 3))
    (deadlock := false) (manifest := some 14)
    (note := "VIEW View: key renders only the view (no vector clocks, no payload sources). EWD998Safe is \
read through EWD998ChanID's own terminated and terminationDetected rather than the refinement mapping. \
PROPERTIES EWD998ChanSpec and EWD998Live are not checked."),
   Model.ofSearch "ewd998" "EWD998PCal.tla" "EWD998PCal.cfg" (pcal 3) []
    (constraint := fun s => s.counter.all (· < 3)) (manifest := some 321370)
    (note := "PROPERTY EWD998Spec is not checked; ALIAS Alias only renames the printed states.")]

end TlaExamples.Ewd998
-- not included: EWD998.cfg, EWD998Small.cfg, EWD998Chan.cfg: their modules extend Functions, SequencesExt or TLAPS, which TLC here lacks, and the manifest records no count (EWD998.cfg runs 50 minutes)
-- not included: EWD998ChanTrace.cfg: trace validation of EWD998ChanTrace.ndjson through the Json and IOUtils modules
-- not included: SmokeEWD998.cfg: simulation, not exhaustive search
-- not included: SmokeEWD998_SC.cfg: runs TLC itself through IOUtils; its result is unknown
