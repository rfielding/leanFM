import LeanFM.SessionTools

/-! Tests for selfhost.session.accept-beside (decision session-accept-beside): what session_ctl proves,
a log session_conform accepts does not break. An accept block's session is optional and runs beside
the rest, and a state that may stop keeps its other steps. Built with the library. -/

namespace LeanFM.SessionCtl.AcceptTests
open Lean LeanFM

def run (tool lean : String) (args : List (String × Json)) : Json :=
  ((SessionTools.run tool (Json.mkObj (("lean", Json.str lean) :: args))).getD (.error "no tool")).toOption.getD Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def ask (lean f : String) (states : Nat := 20000) : Json :=
  run "session_ctl" lean [("formula", Json.str f), ("limits", Json.mkObj [("states", toJson states)])]
def verdict (lean f : String) : String := str (ask lean f) "verdict"
def conforms (lean : String) (es : List (String × String × String × String × Option String)) : Bool :=
  let event := fun (id, l, a, b, c) => Json.mkObj ([("type", Json.str "leanFM"), ("id", Json.str id), ("session", Json.str "s1"), ("label", Json.str l),
    ("from", Json.str a), ("to", Json.str b)] ++ (match c with | some c => [("cause", Json.str c)] | none => []))
  str (run "session_conform" lean [("events", Json.arr (es.map event).toArray)]) "verdict" == "conforms"

def site := "protocol Site (C, S) {\n  Login from C to S;\n  accept {\n    o: Order from C to S;\n    Made from S to C cause o;\n  }\n  Logout from C to S;\n}"
def may := "protocol May (A, B) {\n  loop L {\n    choice {\n      q: Ask from A to B;\n      Answer from B to A cause q;\n      continue L;\n    } or {\n    }\n  }\n}"

-- nobody has to order: the log without an order is accepted, so Made is not inevitable
#guard conforms site [("1", "Login", "C", "S", none), ("2", "Logout", "C", "S", none)]
#guard verdict site "(inevitably (on Made))" == "disproved"
#guard verdict site "(possibly (on Made))" == "proved"
-- nothing waits for the order, and it cannot come before its block is reached
#guard verdict site "(precedes (on Made) (on Logout))" == "disproved"
#guard verdict site "(precedes (on Order) (on Logout))" == "disproved"
#guard verdict site "(precedes (on Login) (on Order))" == "proved"
#guard verdict site "(possibly (and (on Logout) (possibly (on Made))))" == "proved"
#guard verdict site "(always (possibly stop))" == "proved"

-- a loop that may stop at once may also go on
#guard conforms may [("1", "Ask", "A", "B", none), ("2", "Answer", "B", "A", some "1")]
#guard verdict may "(possibly (on Ask))" == "proved"
#guard verdict may "(leadsTo (on Ask) (on Answer))" == "proved"
#guard verdict may "(inevitably (on Ask))" == "disproved"
#guard verdict may "(start stop)" == "proved"

-- an inner loop of the same label is a loop of its own, and a loop that only serves sessions comes round
def lobby := "protocol Lobby (C, S) {\n  Enter from C to S;\n  loop L {\n    choice {\n      accept { Play from C to S; }\n      continue L;\n    } or {\n      Leave from C to S;\n    }\n  }\n}"
#guard verdict lobby "(possibly (and (on Leave) (possibly (on Play))))" == "proved"
#guard verdict lobby "(precedes (on Enter) (on Play))" == "proved"
#guard verdict lobby "(inevitably (on Play))" == "disproved"

-- the smaller models agree with the whole one wherever they answer
def two := "protocol W (C, S) {\n  Hello from C to S;\n  accept { Order from C to S; }\n  Logout from C to S;\n  accept { Two from C to S; Three from S to C; }\n  Bye from C to S;\n}"
def names := ["Hello", "Order", "Logout", "Two", "Three", "Bye"]
def questions : List String := names.flatMap fun a => (names.filter (· != a)).flatMap fun b =>
  [s!"(precedes (on {a}) (on {b}))", s!"(leadsTo (on {a}) (on {b}))", s!"(stronglyImplies (on {a}) (allUnless (not stop) (on {b})))"]
def compared : List (String × String × Bool) := questions.map fun q =>
  let small := ask two q 12
  (str (ask two q) "verdict", str small "verdict", ((str small "reading").splitOn "passes its states limit").length > 1)
-- a thread's own question never needs the whole model, so only the answers from the smaller ones count here
#guard compared.all fun (whole, small, _) => small == "" || small == whole
#guard (compared.filter (·.2.2)).length ≥ 40
-- what they cannot settle is refused with the limit, not guessed
#guard compared.any fun (_, small, _) => small == ""

end LeanFM.SessionCtl.AcceptTests
