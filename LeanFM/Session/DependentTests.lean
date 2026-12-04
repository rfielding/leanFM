import LeanFM.SessionTools
import LeanFM.ProjectView
import LeanFM.MCP
import LeanFM.Generated.LeanFMMcpTypes
import LeanFM.Generated.PlaceOrder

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

/-! One generator: a message's own constraints are its form with no parameters -/

-- LeanFM's own Load names a file: the own form refuses an empty one, naming the constraint
open LeanFMMcpTypes in
def load (f : String) : Load := { project := "LeanFM", file := f }
#guard (LeanFMMcpTypes.Load.within (load "spec/x.leanfm")).toOption.isSome
#guard match LeanFMMcpTypes.Load.within (load "") with | .error e => has e "named: file != \"\"" | .ok _ => false
example (w : LeanFMMcpTypes.Load.Within) : w.val.file ≠ "" := w.named

-- the protocol module carries the dependent forms too: PlaceOrder's Pay is indexed by its Quote
def quote : PlaceOrder.Quote := { price := 10 }
#guard (PlaceOrder.Pay.within quote { amount := 10, card_secr := "4111" }).toOption.isSome
#guard match PlaceOrder.Pay.within quote { amount := 12, card_secr := "4111" } with | .error e => has e "p.amount = q.price" | .ok _ => false
example (w : PlaceOrder.Pay.Within quote) : w.val.amount = quote.price := w.bound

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

/-! The server refuses an offset past the end it pages, by construction -/

-- a window past its total is refused, kind overBound, naming the bound; the total itself is the end
#guard match ProjectView.Window.of "page" 12 5 with
  | .error r => r.kind == .overBound && has r.text "past the end" && has r.text "bound" | .ok _ => false
#guard match ProjectView.Window.of "page" 5 5 with | .ok w => w.offset == 5 && w.total == 5 | .error _ => false
-- and every window keeps its proof
example (w : ProjectView.Window) : w.offset ≤ w.total := w.within

/-! The label of a refusal is chosen from its kind, never from its wording -/

def rpcBody (result : Json) : MCP.Response :=
  { status := 200, body := (Json.mkObj [("jsonrpc", "2.0"), ("id", 1), ("result", result)]).compress }
#guard MCP.answerLabel "ProjectView" true (MCP.rpcRefusal 1 (.overBound "x")) == "OverBound"
#guard MCP.answerLabel "ProjectView" false (MCP.rpcRefusal 1 (.overBound "x")) == "TooLarge"
#guard MCP.answerLabel "ProjectView" true (MCP.rpcRefusal 1 (.notListed "x")) == "NotListed"
#guard MCP.answerLabel "SessionTool" false (rpcBody (MCP.refusedResult "session_check" (.notListed "x"))) == "NotListed"
-- negative: an error that mentions a list and a bound, with kind other, is neither
#guard MCP.answerLabel "ProjectView" true
  (MCP.rpcError 1 (-32602) "file must be one of the files listed; it is over its bound and too large") == "ViewError"
#guard MCP.answerLabel "SessionTool" false
  (rpcBody (MCP.logicResult "session_check" (.error "file must be one of the files listed; over its bound"))) == "ToolError"

/-! A label names the message bound to it on the path, not the first message of that label anywhere:
two included protocols each bind `a`, and the echo of the second is a bound on the second's request -/

def reusedLabel : String :=
  "structure Ask where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Told where\n  requestId : Echo Nat\n  deriving TypeName\n" ++
  "structure Set where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Done where\n  requestId : Echo Nat\n  deriving TypeName\n" ++
  "protocol AskP (C, S) { a: Ask from C to S; Told from S to C cause a; }\n" ++
  "protocol SetP (C, S) { a: Set from C to S; Done from S to C cause a; }\n" ++
  "protocol Both (C, S) { include AskP C S; include SetP C S; }\n"
def reusedArgs : Json := Json.mkObj [("lean", Json.str reusedLabel), ("protocolName", "Both")]
#guard (boundsOf reusedArgs).any fun b => b.label == "Done" && b.earlier == [("a", "Set")]
-- negative: the second echo is never read from the first protocol's Ask
#guard !((boundsOf reusedArgs).any fun b => b.label == "Done" && b.earlier.any (·.2 == "Ask"))
#guard (boundsOf reusedArgs).any fun b => b.label == "Told" && b.earlier == [("a", "Ask")]

/-! Every indexed form is declared once: one answer label caused by two requests gets two names
that say which request, and a protocol included twice writes its forms once -/

def twoRequests : String :=
  "structure Ask where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Put where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure No where\n  requestId : Echo Nat\n  deriving TypeName\n" ++
  "protocol AskP (C, S) { a: Ask from C to S; No from S to C cause a; }\n" ++
  "protocol PutP (C, S) { a: Put from C to S; No from S to C cause a; }\n" ++
  "protocol Both (C, S) { include AskP C S; include PutP C S; include AskP C S; }\n"
def twoTypes : String := match types (Json.mkObj [("lean", Json.str twoRequests), ("protocolName", "Both")]) with
  | .ok j => (j.getObjValD "leanTypes").getStr?.toOption.getD "" | .error _ => ""
#guard has twoTypes "structure No.Within_self_Ask (a : Ask) where" && has twoTypes "structure No.Within_self_Put (a : Put) where"
-- negative: no name declared twice, though AskP is included twice
#guard (twoTypes.splitOn "structure No.Within_self_Ask ").length == 2
#guard !has twoTypes "structure No.Within (" && !has twoTypes "structure No.Within_self ("

/-! After a choice whose branches bind one label to different messages, a later bound is read once
per branch, each indexed by the message that branch bound -/

def branchBound : String :=
  "structure Ask where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Accept where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Reject where\n  requestId : Nat\n  deriving TypeName\n" ++
  "structure Done where\n  requestId : Echo Nat\n  deriving TypeName\n" ++
  "protocol P (C, S) { q: Ask from C to S; choice { y: Accept from S to C cause q; } or { y: Reject from S to C cause q; } Done from C to S cause y; }\n"
def branchArgs : Json := Json.mkObj [("lean", Json.str branchBound), ("protocolName", "P")]
#guard (boundsOf branchArgs).any fun b => b.label == "Done" && b.earlier == [("y", "Accept")]
#guard (boundsOf branchArgs).any fun b => b.label == "Done" && b.earlier == [("y", "Reject")]
-- negative: never only the first branch's message
#guard ((boundsOf branchArgs).filter (·.label == "Done")).length == 2

end LeanFM.Session.DependentTests
