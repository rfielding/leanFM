import LeanFM.SessionTools

/-! Tests for selfhost.session.choice-continuation (decision session-choice-continuation): what
follows a choice is kept once, so k sequential choices cost linear time to read, check, explore and
conform; before, each was copied into every branch and these guards could not finish at k = 40
(2^40 leaves). -/
namespace LeanFM.Session.ChoiceContinuationTests
open Lean LeanFM LeanFM.Session

/-- k two-way choices in sequence: X0 or Y0, then X1 or Y1, ... -/
def seqChoices (k : Nat) : String :=
  "protocol P (A, B) {" ++ String.join ((List.range k).map fun i =>
    s!" choice \{ X{i} from A to B; } or \{ Y{i} from A to B; }") ++ " }"

def parsed (k : Nat) : Except String Text.Parsed :=
  Text.parse (seqChoices k) none none 1000000 { maxSteps := 4 * k }

-- every label once: 2k labels for 2k messages, not 2^(k+1) - 2
#guard match parsed 40 with
  | .ok r => r.global.labels.length == 80 && r.global.steps.length == 80
  | .error _ => false
-- the checks pass, and the state graph has k + 1 states and 2k steps
#guard match parsed 40 with
  | .ok r => (r.global.issues ["A", "B"]).isEmpty &&
      (match r.global.stateGraph 100000 with
       | .ok g => g.states.length == 41 && g.edges.length == 80
       | .error _ => false)
  | .error _ => false
-- each role's local type says what follows once: A selects 40 times, B is offered 40 times
#guard match parsed 40 with
  | .ok r => match r.global.project "B" with
    | .ok l => ((Local.render l).splitOn "offer").length == 41
    | .error _ => false
  | .error _ => false

-- a run through all 40 choices conforms, and one that takes a message twice does not
def run (labels : List String) : List LogEvent :=
  labels.zipIdx.map fun (l, i) => { id := s!"e{i}", session := "s", src := "A", dst := "B", label := l }
def path : List String := (List.range 40).map fun i => if i % 3 == 0 then s!"Y{i}" else s!"X{i}"
#guard match parsed 40 with
  | .ok r => (r.global.conforms (run path)).all (·.problem.isNone)
  | .error _ => false
#guard match parsed 40 with
  | .ok r => (r.global.conforms (run ("X0" :: path))).any (·.problem.isSome)
  | .error _ => false

-- the first steps of a choice are its branches', and an empty branch begins with what follows
#guard match parsed 2 with
  | .ok r => match r.global with
    | .choice bs k => ((bs.map Global.first).map (·.map Step.label)) == [["X0"], ["Y0"]] &&
        (k.first.map Step.label) == ["X1", "Y1"]
    | _ => false
  | .error _ => false

-- a cause after a choice is checked against what its sender saw on every branch: an id bound on
-- one branch only is not surely seen after the choice, one bound on both is
def causeText (both : Bool) : String :=
  "protocol P (A, B) { choice { q: Ask from A to B; } or { " ++ (if both then "q: Ask from A to B;" else "Skip from A to B;") ++
  " } Reply from B to A cause q; }"
#guard match Text.parse (causeText true) with
  | .ok r => r.global.causeIssues.isEmpty
  | .error _ => false
#guard match Text.parse (causeText false) with
  | .ok r => r.global.causeIssues == ["Reply: B never saw q"]
  | .error e => (e.splitOn "never saw q").length > 1

-- a choice that ends its block is keyed as it always was, so state names do not change
#guard Conform.key (.choice [.msg { label := "X", src := "A", dst := "B" } .done, .done] .done) == "c[m(,X,A,B,).,.]"

-- no tool lists paths or copies what follows a choice (selfhost.session.no-path-listing): 40 sequential
-- HTTP requests, each answered one of two ways
def httpChoices (k : Nat) : String :=
  "protocol P (C, S) {" ++ String.join ((List.range k).map fun i =>
    s!" q{i}: Q{i} from C to S route \"POST /q{i}\"; choice \{ A{i} from S to C cause q{i} status 200; } or \{ B{i} from S to C cause q{i} status 400; }") ++ " }"
#guard match Text.parse (httpChoices 40) none none 1000000 { maxSteps := 320 } with
  | .ok r => (r.global.httpCuts (fun _ _ => true) (fun a b => a == "C" && b == "S")).isEmpty &&
      (match r.global.compat r.global ["C", "S"] ["C", "S"] with
       | .ok rs => rs.all fun c => (match c.upgradeFirst with | .ok none => true | _ => false)
       | .error _ => false)
  | .error _ => false
#guard match SessionTools.skeleton (Json.mkObj [("lean", Json.str (httpChoices 40)), ("language", "typescript"),
    ("limits", Json.mkObj [("protocolSteps", toJson (320 : Nat))])]) with
  | .ok j => let code := (j.getObjValAs? String "code").toOption.getD ""
      !code.isEmpty && (code.splitOn "class S").length < 400
  | .error _ => false

-- session_compat keys its states by numbers, not rendered local types (selfhost.session.no-path-listing):
-- 300 sequential HTTP choices compare with themselves (7.1 s at 400 before, quadratic)
#guard match Text.parse (httpChoices 300) none none 100000000 { maxSteps := 2000 } with
  | .ok r => (match r.global.compat r.global ["C", "S"] ["C", "S"] 100000 with
       | .ok rs => rs.all fun c => (match c.upgradeFirst, c.stayBehind with | .ok none, .ok none => true | _, _ => false)
       | .error _ => false)
  | .error _ => false

end LeanFM.Session.ChoiceContinuationTests
