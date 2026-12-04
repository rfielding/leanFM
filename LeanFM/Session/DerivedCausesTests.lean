import LeanFM.SessionTools
import Lean.Data.Json.Elab

/-! Tests for selfhost.session.derived-causes (decision session-derived-causes): a log that names no
cause ids has each answer's cause placed by the protocol's identity equation, an echo field or a
where conjunct with the cause, wherever the request was logged; ambiguity is reported, never guessed. -/
namespace LeanFM.Session.DerivedCausesTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def has (s part : String) : Bool := (s.splitOn part).length > 1
def str (r : Except String Json) (k : String) : String :=
  match r with | .ok j => (j.getObjValAs? String k).toOption.getD "" | .error e => e
def issues (r : Except String Json) : String := match r with | .ok j => (j.getObjValD "issues").compress | .error e => e
def placed (r : Except String Json) : List (String × String) := match r with
  | .ok j => ((j.getObjValD "derivedCauses").getArr?.toOption.getD #[]).toList.map fun p =>
      ((p.getObjValAs? String "event").toOption.getD "", (p.getObjValAs? String "cause").toOption.getD "")
  | .error _ => []

def echoed := "structure Ask where
  requestId : Nat
  room : String

structure Done where
  requestId : Echo Nat

protocol P (C, S) {
  q: Ask from C to S;
  Done from S to C cause q;
}
"
def ev (id label src dst : String) (fields : Json) (cause : Option String := none) : Json :=
  Json.mkObj ([("id", Json.str id), ("from", Json.str src), ("to", Json.str dst), ("label", Json.str label), ("fields", fields)] ++
    (cause.map fun c => [("cause", Json.str c)]).getD [])
def run (text : String) (evs : List Json) : Except String Json :=
  conform (Json.mkObj [("lean", Json.str text), ("events", Json.arr evs.toArray)])

-- two asks interleaved, answered out of order, no cause ids and no sessions: the echo places each
def crossed : List Json := [ev "a7" "Ask" "C" "S" (json% {requestId: 7, room: "x"}), ev "a8" "Ask" "C" "S" (json% {requestId: 8, room: "y"}),
  ev "d8" "Done" "S" "C" (json% {requestId: 8}), ev "d7" "Done" "S" "C" (json% {requestId: 7})]
#guard str (run echoed crossed) "verdict" == "conforms"
#guard placed (run echoed crossed) == [("d8", "a8"), ("d7", "a7")]
-- the answer names the equation and the values that placed it
#guard match run echoed crossed with
  | .ok j => has (j.getObjValD "derivedCauses").compress "Done.requestId = q.requestId" && has (j.getObjValD "derivedCauses").compress "\"requestId\":\"8\""
  | .error _ => false
-- never by log order: an answer logged before its request is still placed at it
#guard placed (run echoed [ev "d7" "Done" "S" "C" (json% {requestId: 7}), ev "a7" "Ask" "C" "S" (json% {requestId: 7, room: "x"})]) == [("d7", "a7")]
-- an id logged as a decimal string equals the same integer
#guard placed (run echoed [ev "a7" "Ask" "C" "S" (json% {requestId: "7", room: "x"}), ev "d7" "Done" "S" "C" (json% {requestId: 7})]) == [("d7", "a7")]
-- negative: two asks with the same id; the answer satisfies both and is placed at neither, both named
#guard let r := run echoed [ev "a1" "Ask" "C" "S" (json% {requestId: 7, room: "x"}), ev "a2" "Ask" "C" "S" (json% {requestId: 7, room: "y"}),
    ev "d1" "Done" "S" "C" (json% {requestId: 7})]
  placed r == [] && has (issues r) "event d1: Done satisfies Done.requestId = q.requestId with both a1 and a2" && str r "verdict" == "violates"
-- negative: two answers to one request are placed at neither, both named
#guard let r := run echoed [ev "a1" "Ask" "C" "S" (json% {requestId: 7, room: "x"}), ev "d1" "Done" "S" "C" (json% {requestId: 7}),
    ev "d2" "Done" "S" "C" (json% {requestId: 7})]
  placed r == [] && has (issues r) "events d1 and d2 both answer a1"
-- a log that names a cause anywhere is read as it is: nothing is derived
#guard placed (run echoed [ev "a7" "Ask" "C" "S" (json% {requestId: 7, room: "x"}) |>.setObjVal! "session" (Json.str "s"),
    ev "d7" "Done" "S" "C" (json% {requestId: 7}) (some "a7") |>.setObjVal! "session" (Json.str "s")]) == []

-- a where conjunct relating the answer to its cause is an identity equation too; a condition on a
-- constant is not, so it never places a cause
def wired := "structure Ask where
  rid : Nat

structure Done where
  ref : Nat
  code : Nat

protocol P (C, S) {
  q: Ask from C to S;
  d: Done from S to C cause q where d.ref = q.rid and d.code = 200;
}
"
#guard placed (run wired [ev "a1" "Ask" "C" "S" (json% {rid: 1}), ev "a2" "Ask" "C" "S" (json% {rid: 2}),
    ev "d2" "Done" "S" "C" (json% {ref: 2, code: 200}), ev "d1" "Done" "S" "C" (json% {ref: 1, code: 200})]) == [("d2", "a2"), ("d1", "a1")]
#guard match parseProtocol (Json.mkObj [("lean", Json.str wired)]) with
  | .ok p => (DerivedCauses.links p.global.messages).map (·.pairs) == [[("ref", "rid")]]
  | .error _ => false
-- a request from another pair of roles, or another named session, is never a candidate
def sessioned (id label src dst sid : String) (fields : Json) : Json := (ev id label src dst fields).setObjVal! "session" (Json.str sid)
#guard let r := run echoed [sessioned "a1" "Ask" "C" "S" "s1" (json% {requestId: 1, room: "x"}), sessioned "b1" "Ask" "C" "S" "s2" (json% {requestId: 1, room: "y"}),
    sessioned "d1" "Done" "S" "C" "s1" (json% {requestId: 1}), sessioned "e1" "Done" "S" "C" "s2" (json% {requestId: 1})]
  placed r == [("d1", "a1"), ("e1", "b1")]
#guard placed (run echoed [ev "a1" "Ask" "S" "C" (json% {requestId: 1, room: "x"}), ev "d1" "Done" "S" "C" (json% {requestId: 1})]) == []
-- a protocol with no identity equation derives nothing
#guard DerivedCauses.links [] |>.isEmpty

end LeanFM.Session.DerivedCausesTests
