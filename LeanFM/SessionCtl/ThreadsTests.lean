import LeanFM.SessionTools
import LeanFM.SessionCtl.Threads

/-! Tests for selfhost.session.threads (decision session-threads): each thread runs its own instance
of the protocol, so typestates and faithful rules add up over the threads instead of multiplying,
and a claim about one thread's messages is decided over that thread's own machine. Built with the
library, so `lake build` runs every `#guard`. -/

namespace LeanFM.SessionCtl.ThreadsTests
open LeanFM.Session
open Lean LeanFM

def ctl (lean : String) (args : List (String × Json)) : Json :=
  ((LeanFM.SessionTools.run "session_ctl" (Json.mkObj (("lean", Json.str lean) :: args))).getD (.error "no tool")).toOption.getD Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def nat (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
def has (j : Json) (k s : String) : Bool := ((str j k).splitOn s).length > 1

def both := "protocol Both (A, B, C) {\n  parallel {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    r: Ask2 from A to C;\n    Answer2 from C to A cause r;\n  }\n}"
def four := "protocol P4 (S, A, B, C, D) {\n  parallel {\n    a1: A1 from S to A; A2 from A to S cause a1; A3 from S to A;\n  } and {\n    b1: B1 from S to B; B2 from B to S cause b1; B3 from S to B;\n  } and {\n    c1: C1 from S to C; C2 from C to S cause c1; C3 from S to C;\n  } and {\n    d1: D1 from S to D; D2 from D to S cause d1; D3 from S to D;\n  }\n}"

-- Both: three threads of 2, 3 and 3 typestates, 8 in all, where the interleaved product has 13,
-- and no thread needs lookahead
def bothRules := ctl both [("faithful", "rules")]
#guard nat bothRules "typestates" == 8 && nat bothRules "interleavedTypestates" == 13 && nat bothRules "lookahead" == 0
#guard ((bothRules.getObjValD "threads").getArr?.toOption.getD #[]).toList.map (fun t => (str t "name", nat t "typestates")) ==
  [("Both", 2), ("Both / branch 1", 3), ("Both / branch 2", 3)]
#guard has bothRules "reading" "interleaving them would give 13"
-- four branches of four typestates: 18 in all, where interleaving gives 769
def fourRules := ctl four [("faithful", "rules")]
#guard nat fourRules "typestates" == 18 && nat fourRules "interleavedTypestates" == 769
-- a protocol of one thread reads as before: no threads listed
#guard (ctl "protocol One (A, B) {\n  q: Ask from A to B;\n  Answer from B to A cause q;\n}" [("faithful", "rules")]).getObjValD "threads" == Json.null

-- every Ask is answered next, in its own thread: true; interleaved, the next step could be Ask2's
def askNext := ctl both [("formula", "(AG (implies (on Ask) (AX (on Answer))))")]
#guard str askNext "verdict" == "proved" && str askNext "thread" == "Both / branch 1" && nat askNext "states" < 13
-- a claim across threads is decided over their interleavings, and says what that order means
def across := ctl both [("formula", "(AG (implies (on Ask) (AX (on Answer2))))")]
#guard str across "verdict" == "disproved" && across.getObjValD "thread" == Json.null && has across "reading" "no participant observes"
-- a feature written with stronglyImplies is one thread's claim: decided there
#guard str (ctl both [("formula", "(stronglyImplies (on Ask2) (inevitably (on Answer2)))")]) "thread" == "Both / branch 2"
-- a claim at the protocol's start that something inevitably happens is not one thread's alone
#guard (ctl both [("formula", "(inevitably (on Answer))")]).getObjValD "thread" == Json.null

-- a sessions block is a thread too, and a thread is only asked when it can be started
def nested := "protocol N (A, B) {\n  h: Hello from A to B;\n  sessions {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  }\n  Bye from A to B;\n}"
#guard str (ctl nested [("formula", "(possibly (on Answer))")]) "thread" == "N / sessions"
def threadsOf (lean : String) : List String := match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str lean)]) with
  | .ok p => (SessionCtl.Threads.threads p.name p.global).map (·.name)
  | .error _ => []
#guard threadsOf nested == ["N", "N / sessions"]
#guard threadsOf both == ["Both", "Both / branch 1", "Both / branch 2"]
#guard match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str nested)]) with
  | .ok p => (SessionCtl.Threads.threads p.name p.global).all (·.started SessionCtl.sessionBounds)
  | .error _ => false

-- an order between one thread's own messages is decided over that thread (precedes); across threads it is not
#guard str (ctl both [("formula", "(precedes (on Ask) (on Answer))")]) "thread" == "Both / branch 1"
#guard str (ctl both [("formula", "(precedes (on Ask) (on Answer))")]) "verdict" == "proved"
#guard (ctl both [("formula", "(precedes (on Ask) (on Answer2))")]).getObjValD "thread" == Json.null

-- ctlMany answers each formula as ctl does, the interleaved graph built once for those that need it
-- (two formulas of one thread share its machine, decided together, each answered as ctl answers it alone)
def manyFs := ["(precedes (on Ask) (on Answer))", "(AG (implies (on Ask) (AX (on Answer2))))", "(always (possibly stop))", "(precedes (on Ask) (on Answer2))",
  "(never (on Answer))"]
#guard (LeanFM.SessionTools.ctlMany (Json.mkObj [("lean", Json.str both)]) manyFs).map (fun r => match r with
    | .ok j => (str j "verdict", j.getObjValD "thread", str j "reading", j.getObjValD "states") | .error e => (e, Json.null, "", Json.null)) ==
  manyFs.map (fun f => let j := ctl both [("formula", Json.str f)]; (str j "verdict", j.getObjValD "thread", str j "reading", j.getObjValD "states"))
-- a protocol of one thread: every formula over its one machine, each answered as ctl answers it alone
def oneThread := "protocol One (A, B) { r: Ask from A to B; choice { Answer from B to A cause r; } or { Refuse from B to A cause r; } }"
def oneFs := ["(precedes (on Ask) (on Answer))", "(never (on Refuse))", "(always (possibly stop))", "(possibly (on Answer))"]
#guard (LeanFM.SessionTools.ctlMany (Json.mkObj [("lean", Json.str oneThread)]) oneFs).map (fun r => match r with
    | .ok j => (str j "verdict", str j "reading", j.getObjValD "states", j.getObjValD "report") | .error e => (e, "", Json.null, Json.null)) ==
  oneFs.map (fun f => let j := ctl oneThread [("formula", Json.str f)]; (str j "verdict", str j "reading", j.getObjValD "states", j.getObjValD "report"))
#guard (LeanFM.SessionTools.ctlMany (Json.mkObj [("lean", Json.str oneThread)]) oneFs).map (fun r => match r with | .ok j => str j "verdict" | .error e => e) ==
  ["proved", "disproved", "proved", "proved"]
-- the shared machine is used: both of thread branch 1's formulas name it
#guard ((LeanFM.SessionTools.ctlMany (Json.mkObj [("lean", Json.str both)]) manyFs).filterMap fun r => match r with
    | .ok j => if j.getObjValD "thread" == Json.str "Both / branch 1" then some (str j "verdict") else none | .error _ => none) == ["proved", "disproved"]
-- the caller's draft (wholeDraft, built as ctlMany would) changes no answer, over threads or one thread;
-- negative: a draft of another protocol is not the protocol's, and its answers differ
def answersOf (rs : List (Except String Json)) : List (String × String × Json) :=
  rs.map fun r => match r with | .ok j => (str j "verdict", str j "reading", j.getObjValD "states") | .error e => (e, "", Json.null)
#guard let a := Json.mkObj [("lean", Json.str both)]
  answersOf (LeanFM.SessionTools.ctlMany a manyFs (some (LeanFM.SessionTools.wholeDraft a))) == answersOf (LeanFM.SessionTools.ctlMany a manyFs)
#guard let a := Json.mkObj [("lean", Json.str oneThread)]
  answersOf (LeanFM.SessionTools.ctlMany a oneFs (some (LeanFM.SessionTools.wholeDraft a))) == answersOf (LeanFM.SessionTools.ctlMany a oneFs)
#guard let a := Json.mkObj [("lean", Json.str oneThread)]
  answersOf (LeanFM.SessionTools.ctlMany a oneFs (some (LeanFM.SessionTools.wholeDraft (Json.mkObj [("lean", Json.str both)])))) != answersOf (LeanFM.SessionTools.ctlMany a oneFs)

end LeanFM.SessionCtl.ThreadsTests
