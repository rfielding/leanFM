import LeanFM.SessionTools

/-! Tests for selfhost.requirements.read-checked (decision requirements-read-checked): session_check
refuses a file at the first requirement entry whose formula is malformed, naming its sentence and
line, by the logic's own parser and the entry's protocol, drops and assumption. -/
namespace LeanFM.Session.ReadCheckTests
open Lean LeanFM LeanFM.SessionTools

def has (s part : String) : Bool := (s.splitOn part).length > 1
def base := "structure Pay where\n  amount : Nat\n\nprotocol P (C, S) {\n  Ask from C to S;\n  choice {\n    p: Pay from S to C;\n  } or {\n    No from S to C;\n  }\n  Seen at C;\n}\n"
def withEntries (es : List String) := base ++ "\nrequirements {\n" ++ String.join (es.map (s!"  {·}\n")) ++ "}\n"
def read (t : String) : String := match (run "session_check" (Json.mkObj [("lean", Json.str t)])).getD (.error "no tool") with
  | .ok _ => "ok" | .error e => e
def one (f : String) : String := read (withEntries [s!"\"r\" => P satisfies {f};"])

-- a well-formed formula is read; so is one naming an event
#guard one "(always (implies (on Ask) (inevitably (or (on Pay) (on No)))))" == "ok"
#guard one "(possibly (on Seen))" == "ok"
-- negative: each malformed formula is refused when the file is read, naming the entry and its line
#guard read (withEntries ["\"r\" => P satisfies (alwys (on Ask));"]) == "line 15: requirement \"r\": unknown operator \"alwys\"; see leanfm://language/logic-reference"
#guard has (one "(and)") "and needs at least one formula"
#guard has (one "(field Pay amount 3)") "write it in the JSON form"
#guard has (one "(implies (on Ask))") "implies takes 2 formulas"
#guard has (one "(not (on Ask) (on No))") "not takes 1 formula"
#guard has (one "(always (on))") "on takes a name"
#guard has (one "(and (on Ask) 3)") "bare name 3 is not a formula"
#guard has (one "(on Nope)") "P has no message or event Nope"
-- crash, down and loss atoms need the drop that adds their step
#guard has (one "(possibly (crashed S))") "(crashed S) is about a step the model of P never takes: write allowing (crashed S)"
#guard has (one "(possibly (down S))") "(down S) is about a step the model of P never takes: write allowing (crashed S)"
#guard has (one "(possibly (lost Ask))") "write allowing (lost Ask)"
#guard has (one "(possibly (crashed Q))") "Q is not a role of P"
#guard read (withEntries ["\"r\" => P satisfies (possibly (crashed S)) allowing (crashed S);"]) == "ok"
-- the list's allows entry gives a satisfies entry of the same protocol its drops and assumption
#guard read (withEntries ["\"up\" => P allows (crashed S) (crashed C) assuming (never (and (down S) (down C)));",
    "\"r\" => P satisfies (possibly (down S));"]) == "ok"
-- negative: an allows entry's bad drop or assumption is refused too
#guard has (read (withEntries ["\"up\" => P allows (crashed Q);"])) "requirement \"up\": allowing (crashed Q): Q is not a role of P"
#guard has (read (withEntries ["\"up\" => P allows (crashed S) assuming (possibly (down S));"])) "an always or a never over down atoms"
#guard has (read (withEntries ["\"up\" => P allows (crashed S) assuming (never (down C));"])) "(down C) names a role the entry does not let crash"
-- negative: the mistake is the second entry's, and named as its, on its own line
#guard read (withEntries ["\"fine\" => P satisfies (possibly (on Ask));", "\"bad\" => P satisfies (possibly (on Nope));"]) ==
  "line 16: requirement \"bad\": P has no message or event Nope"
-- unbalanced parentheses are refused by the grammar, with line and column
#guard has (one "(always (on Ask)") "expected a formula whose parentheses close"
-- the worked example with its assumption is read
#guard read (include_str "../../examples/sessions/Supervised.leanfm") == "ok"

end LeanFM.Session.ReadCheckTests
