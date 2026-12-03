import LeanFM.SessionTools
import Lean.Data.Json.Elab

/-! Tests for echoes (selfhost.session.identity.echo, decision session-echo): an answer whose field
repeats the field of its name in the message it answers, declared once on its type instead of a where
equation on every message. LeanFM's own McpCall is the example: each Answer repeats its Call's kind. -/
namespace LeanFM.Session.EchoTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def has (s part : String) : Bool := (s.splitOn part).length > 1
def str (r : Except String Json) (k : String) : String :=
  match r with | .ok j => (j.getObjValAs? String k).toOption.getD "" | .error e => e
def reason (r : Except String Json) : String := match r with | .error e => e | .ok j => j.compress

def ask := "structure Ask where
  requestId : Nat
  room : String

structure Done where
  requestId : Echo Nat

protocol P (C, S) {
  q: Ask from C to S;
  Done from S to C cause q;
}
"
def ev (id label src dst : String) (cause : Option String) (fields : Json) : Json :=
  Json.mkObj ([("id", Json.str id), ("session", Json.str "s1"), ("from", Json.str src), ("to", Json.str dst),
    ("label", Json.str label), ("fields", fields)] ++ (cause.map fun c => [("cause", Json.str c)]).getD [])
def run (answered : Json) : Except String Json :=
  conform (Json.mkObj [("lean", Json.str ask), ("events", Json.arr #[
    ev "e1" "Ask" "C" "S" none (json% {requestId: 7, room: "lobby"}),
    ev "e2" "Done" "S" "C" (some "e1") answered])])

-- the echo is set from the type: the answer carries it, no where written
#guard match parseProtocol (Json.mkObj [("lean", Json.str ask)]) with
  | .ok p => (Dependent.messages p.global).map (·.echoes) == [[], ["requestId"]]
  | .error _ => false
-- an answer that repeats its request's id conforms; one that does not is turned away, naming the echo
#guard str (run (json% {requestId: 7})) "verdict" == "conforms"
#guard str (run (json% {requestId: 8})) "verdict" == "violates"
#guard has (str (run (json% {requestId: 8})) "reading") "requestId = q.requestId (echo)"
-- a value not logged leaves it unchecked, never silently true
#guard match run (json% {}) with
  | .ok j => has j.compress "echo requestId" | .error _ => false

-- the indexed form carries the echo as a bound from the request
#guard match types (Json.mkObj [("lean", Json.str ask)]) with
  | .ok j => let t := (j.getObjValAs? String "leanTypes").toOption.getD ""
             has t "structure Done.Within (q : Ask)" && has t "bound : (val.requestId = q.requestId)" && has t "requestId : Nat -- echo"
  | .error _ => false

-- an echo is a restriction like any other, in one form (selfhost.session.restrictions): listed as a
-- conjunct, and kept by its message for the where atom
#guard match (LeanFM.SessionTools.run "session_check" (Json.mkObj [("lean", Json.str ask)])).getD (.error "") with
  | .ok j => ((j.getObjValD "restrictions").getArr?.toOption.getD #[]).toList.any fun r =>
      (r.getObjValAs? String "from").toOption == some "echo" && (r.getObjValAs? String "conjunct").toOption == some "Done.requestId = q.requestId"
  | .error _ => false
#guard match ctl (Json.mkObj [("lean", Json.str ask), ("formula", Json.str "(always (implies (on Done) (where \"Done.requestId = q.requestId\")))")]) with
  | .ok j => (j.getObjValAs? String "verdict").toOption == some "proved"
  | .error _ => false

-- self and cause (selfhost.logic.where-atom): one answer written in two places, each answering a request
-- named differently, keeps the echo the same way in both, so one conjunct reads it everywhere
def twoPlaces := "structure Ask where
  requestId : Nat

structure Other where
  requestId : Nat

structure No where
  requestId : Echo Nat

protocol P2 (C, S) {
  choice {
    q: Ask from C to S;
    No from S to C cause q;
  } or {
    r: Other from C to S;
    No from S to C cause r;
  }
}
"
#guard match ctl (Json.mkObj [("lean", Json.str twoPlaces), ("formula", Json.str "(always (implies (on No) (where \"self.requestId = cause.requestId\")))")]) with
  | .ok j => (j.getObjValAs? String "verdict").toOption == some "proved"
  | .error _ => false
-- the literal form names one request, so it holds in neither place for both: disproved
#guard match ctl (Json.mkObj [("lean", Json.str twoPlaces), ("formula", Json.str "(always (implies (on No) (where \"No.requestId = q.requestId\")))")]) with
  | .ok j => (j.getObjValAs? String "verdict").toOption == some "disproved"
  | .error _ => false

/-! Refusals -/

-- an echo on a message that answers nothing
#guard has (reason (check (Json.mkObj [("lean", Json.str (ask.replace "Done from S to C cause q;" "Done from S to C;"))])))
  "Done.requestId is Echo Nat, so it repeats the message Done answers, but this Done has no cause"
-- an echo of a field its cause does not carry
#guard has (reason (check (Json.mkObj [("lean", Json.str (ask.replace "  requestId : Nat\n  room : String" "  room : String"))])))
  "its cause q (Ask) carries no field requestId : Nat to repeat"
-- an echo holds one plain value
#guard has (reason (check (Json.mkObj [("lean", Json.str (ask.replace "requestId : Echo Nat" "requestId : Echo (List Nat)"))])))
  "Echo holds one plain type"

/-! LeanFM's own: every MCP Answer repeats its Call's kind -/

def leanfm := include_str "../LLMGenerated/LeanFM.leanfm"
def mcpCall (answerKind : String) : Except String Json :=
  conform (Json.mkObj [("lean", Json.str leanfm), ("protocolName", "McpCall"), ("events", Json.arr #[
    ev "c1" "Call" "Client" "Server" none (json% {kind: "tools/call"}),
    ev "a1" "Answer" "Server" "Client" (some "c1")
      (Json.mkObj [("kind", Json.str answerKind), ("bytes", 120), ("status", 200)])])])
#guard str (mcpCall "tools/call") "verdict" == "conforms"
#guard str (mcpCall "initialize") "verdict" == "violates"
-- the recorded run, made before the Call carried its kind, still conforms: the echo is unchecked there
#guard str (conform (Json.mkObj [("lean", Json.str leanfm), ("protocolName", "McpCall"),
    ("log", Json.str (include_str "../LLMGenerated/runs/mcp-call.jsonl"))])) "verdict" == "conforms"

end LeanFM.Session.EchoTests
