import LeanFM.SessionTools
import LeanFM.ProjectView
import LeanFM.Generated.LeanFMMcpTypes

/-! Tests for dependent bounds (selfhost.session.dependent, decision session-dependent): a message's
bound taken from an earlier message, the indexed Lean type it becomes, and the refusal a request with
such a bound must have. LeanFM's own protocol is the example: a page's offset is bounded by the count
the view was shown. -/
namespace LeanFM.Session.DependentTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def leanfm := include_str "../LLMGenerated/LeanFM.leanfm"
def mcp : Json := Json.mkObj [("lean", Json.str leanfm), ("protocolName", "LeanFMMcp")]
def parsed (a : Json) := (parseProtocol a).toOption
def boundsOf (a : Json) : List Dependent.Bound := match parsed a with | some p => Dependent.bounds p.global | none => []
def issuesOf (a : Json) : List String := match parsed a with | some p => Dependent.issues p.global | none => ["unparsed"]
def has (s part : String) : Bool := (s.splitOn part).length > 1

-- LeanFM's own: one dependent bound, Page on Shown, and the request is handled (OverBound refuses)
#guard (boundsOf mcp).map (fun b => (b.label, b.earlier, b.text, b.answers)) ==
  [("Page", [("s", "Shown")], "p.offset <= s.count", false)]
#guard issuesOf mcp == []
#guard match parsed mcp with | some p => (boundsOf mcp).all (Dependent.handled p.global) | none => false

-- the generated types are the compiled module, exactly
#guard match types mcp with
  | .ok j => j.getObjValD "leanTypes" == Json.str (include_str "../Generated/LeanFMMcpTypes.lean")
  | .error _ => false

-- the indexed type holds its bound for the count it is indexed by: offsets up to the count build,
-- one past it is refused naming the bound
open LeanFMMcpTypes in
def shown : Shown := { count := 3 }
open LeanFMMcpTypes in
def page (o : Nat) : Page := { project := "LeanFM", sectionName := "tasks", offset := o }
#guard (List.range 4).all fun o => (LeanFMMcpTypes.Page.within shown (page o)).toOption.isSome
#guard match LeanFMMcpTypes.Page.within shown (page 4) with
  | .error e => has e "p.offset <= s.count" | .ok _ => false
-- and every value of the type keeps it, by construction
example (w : LeanFMMcpTypes.Page.Within shown) : w.val.offset ≤ shown.count := w.bound

/-! An unhandled request -/

def unhandled := "structure Shown where
  count : Nat

structure Page where
  offset : Nat

protocol P (A, B) {
  q: Ask from A to B;
  s: Shown from B to A cause q;
  p: Page from A to B where p.offset <= s.count;
  Paged from B to A cause p;
}
"
def handledText := "structure Shown where
  count : Nat

structure Page where
  offset : Nat

protocol P (A, B) {
  q: Ask from A to B;
  s: Shown from B to A cause q;
  p: Page from A to B where p.offset <= s.count;
  choice {
    Paged from B to A cause p;
  } or {
    PastEnd from B to A cause p;
  }
}
"
def argsOf (t : String) : Json := Json.mkObj [("lean", Json.str t)]
#guard match issuesOf (argsOf unhandled) with
  | [i] => has i "p: Page from A to B" && has i "p.offset <= s.count" && has i "no choice lets B refuse"
  | _ => false
-- session_check lists it among its issues
#guard match check (argsOf unhandled) with
  | .ok j => has (j.getObjValD "issues").compress "no choice lets B refuse" | .error _ => false
-- a refusal branch caused by the request clears it
#guard issuesOf (argsOf handledText) == []

-- an answer whose bound reads its request is not a request: no issue
def answerText := "structure Q where
  requestId : Nat

structure A where
  requestId : Nat

protocol P (C, S) {
  q: Q from C to S;
  a: A from S to C cause q where a.requestId = q.requestId;
}
"
#guard (boundsOf (argsOf answerText)).map (·.answers) == [true]
#guard issuesOf (argsOf answerText) == []

-- a request whose receiver never saw the earlier message cannot be checked by it: the bound is the
-- sender's promise, checked on the log, and gets no issue
def promiseText := "structure L where
  bytes : Nat

structure C where
  bytes : Nat

protocol P (S, A, B) {
  lr: L from S to A;
  cr: C from S to B where cr.bytes = lr.bytes;
  Done from B to S cause cr;
}
"
#guard (boundsOf (argsOf promiseText)).map (·.checkable) == [false]
#guard issuesOf (argsOf promiseText) == []

-- an earlier message named raw collides with the checking constructor's own parameter: left out,
-- with a comment saying why
def rawText := "structure Shown where
  count : Nat

structure Page where
  offset : Nat

protocol P (A, B) {
  q: Ask from A to B;
  raw: Shown from B to A cause q;
  p: Page from A to B where p.offset <= raw.count;
  choice { Paged from B to A cause p; } or { PastEnd from B to A cause p; }
}
"
#guard match types (argsOf rawText) with
  | .ok j => let t := (j.getObjValAs? String "leanTypes").toOption.getD ""
             has t "an earlier message is named raw" && !has t "structure Page.Within"
  | .error _ => false

/-! A field named with a Lean keyword is refused, never silently ends its structure -/

def keywordField := "structure Page where
  project : String
  section : String
  offset : Nat

protocol P (A, B) { Page from A to B; }
"
#guard match check (argsOf keywordField) with
  | .error e => has e "section is one" | .ok _ => false

/-! The server refuses an offset past the end it pages -/

#guard match ProjectView.pastEnd (Json.mkObj [("page", Json.mkObj [("offset", 12), ("total", 5)])]) with
  | some e => has e "past the end" && has e "bound" | none => false
#guard match ProjectView.pastEnd (Json.mkObj [("selected", Json.mkObj [("offset", 900), ("total", 10)])]) with
  | some e => has e "selected text" && has e "bound" | none => false
#guard ProjectView.pastEnd (Json.mkObj [("page", Json.mkObj [("offset", 5), ("total", 5)])]) == none
#guard ProjectView.pastEnd (Json.mkObj [("stage", "requirements")]) == none

end LeanFM.Session.DependentTests
