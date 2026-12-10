import LeanFM.SessionTools
import LeanFM.SessionCtl.Threads
import LeanFM.CompositionProofs

/-! Tests for selfhost.session.threads-compose (decision session-threads-compose): (always (possibly stop))
over a protocol of several threads is decided from each thread's own machine, as
LeanFM.CompositionProofs proves for any number of threads, so the states checked add up as threads
are added instead of multiplying. Built with the library, so `lake build` runs every `#guard`. -/

namespace LeanFM.SessionCtl.CompositionTests
open LeanFM.Session
open Lean LeanFM

def ctl (lean : String) (formula : String) : Json :=
  ((LeanFM.SessionTools.run "session_ctl" (Json.mkObj [("lean", Json.str lean), ("formula", Json.str formula)])).getD (.error "no tool")).toOption.getD Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def nat (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
def has (j : Json) (k s : String) : Bool := ((str j k).splitOn s).length > 1
def canEnd := "(always (possibly stop))"

/-- `b` parallel branches, each asked, answered and told it is done: 4^b interleaved places. -/
def wide (b : Nat) : String :=
  let branch := fun (i : Nat) => s!"    a{i}: Ask{i} from S to R{i};\n    Answer{i} from R{i} to S cause a{i};\n    Done{i} from S to R{i};\n"
  let roles := ", ".intercalate ("S" :: (List.range b).map (s!"R{·}"))
  s!"protocol Wide ({roles}) \{\n  parallel \{\n" ++ "  } and {\n".intercalate ((List.range b).map branch) ++ "  }\n}"

def interleaved' (lean : String) (f : String) : String := match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str lean)]) with
  | .ok p => match p.global.checkFormula p.name (Json.str f) with
    | .ok a => str a "verdict"
    | .error e => e
  | .error e => e
-- two branches: proved from three threads' own machines, naming the theorem, the product not built
def two := ctl (wide 2) canEnd
#guard str two "verdict" == "proved" && str two "theorem" == "LeanFM.CompositionProofs.composition"
#guard ((two.getObjValD "threads").getArr?.toOption.getD #[]).size == 3 && two.getObjValD "thread" == Json.null
#guard has two "reading" "the interleaved product was not built"
-- a composed answer decides a formula, so it states what it assumes first (selfhost.mcp.logic.assumptions-stated)
#guard has two "reading" "Assuming no message is lost and no role crashes: "

-- from b to b + 1: each added thread adds the same number of states; the product multiplies
def statesOf (b : Nat) : Nat := nat (ctl (wide b) canEnd) "states"
#guard (List.range 6).all fun i => statesOf (i + 3) - statesOf (i + 2) == statesOf 3 - statesOf 2
-- eight branches: 4^8 = 65536 interleaved places, past the 20000 a check explores; composed, it is proved
def eight := ctl (wide 8) canEnd
#guard str eight "verdict" == "proved" && nat eight "states" < 100
#guard match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str (wide 8))]) with
  | .ok p => (p.global.stateGraph 20000).toOption.isNone
  | .error _ => false

-- a thread that can never end: named, and the formula decided over the interleavings, with a run of the whole
def stuck := "protocol Stuck (A, B, C) {\n  parallel {\n    q: Ask from A to B;\n    Answer from B to A cause q;\n  } and {\n    loop Forever {\n      Tick from A to C;\n      continue Forever;\n    }\n  }\n}"
def stuckAnswer := ctl stuck canEnd
#guard str stuckAnswer "verdict" == "disproved" && str stuckAnswer "brokenThread" == "Stuck / branch 2"
#guard stuckAnswer.getObjValD "theorem" == Json.null && has stuckAnswer "reading" "were not composed"

-- a protocol of one thread is decided over its own model, with no theorem named
def one := ctl "protocol One (A, B) {\n  q: Ask from A to B;\n  Answer from B to A cause q;\n}" canEnd
#guard str one "verdict" == "proved" && one.getObjValD "theorem" == Json.null

-- (possibly stop) is composed too: the product can end exactly when each thread can (can_end_all)
#guard let a := ctl (wide 8) "(possibly stop)"; str a "verdict" == "proved" && str a "theorem" == "LeanFM.CompositionProofs.composition" && has a "reading" "can end"
#guard str (ctl stuck "(possibly stop)") "verdict" == interleaved' stuck "(possibly stop)"
-- any other formula is not composed
#guard (ctl (wide 2) "(inevitably stop)").getObjValD "theorem" == Json.null

-- where the product is small enough to build, the composed verdict agrees with it (EG evidence beside
-- the proof): LeanFM's own protocol and the examples of several threads
def interleaved (lean : String) : String := match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str lean)]) with
  | .ok p => match p.global.checkFormula p.name (Json.str canEnd) with
    | .ok a => str a "verdict"
    | .error e => e
  | .error e => e
#guard [wide 2, wide 3, stuck].all fun l => str (ctl l canEnd) "verdict" == interleaved l
#guard [wide 2, wide 3].all fun l => str (ctl l "(possibly stop)") "verdict" == interleaved' l "(possibly stop)"

end LeanFM.SessionCtl.CompositionTests
