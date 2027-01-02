import LeanFM.SessionTools

/-! Tests for selfhost.session.accept-until (decision session-accept-until): `accept until M { }`, whose
sessions end when the conversation around them sends M. Built with the library. -/

namespace LeanFM.SessionCtl.UntilTests
open Lean LeanFM

def run (tool lean : String) (args : List (String × Json)) : Json :=
  ((SessionTools.run tool (Json.mkObj (("lean", Json.str lean) :: args))).getD (.error "no tool")).toOption.getD Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def texts (j : Json) (k : String) : List String := (j.getObjValAs? (List String) k).toOption.getD []
def ask (lean f : String) (states : Nat := 20000) : Json :=
  run "session_ctl" lean [("formula", Json.str f), ("limits", Json.mkObj [("states", toJson states)])]
def verdict (lean f : String) : String := str (ask lean f) "verdict"
def issue (lean : String) : String := "; ".intercalate (texts (run "session_check" lean []) "issues")

/-- A shop: orders beside the conversation, each packed in the back after it is taken. -/
def shop (head : String := "accept until Logout") : String :=
  "protocol Shop (C, S, B) {\n  Login from C to S;\n  " ++ head ++ " {\n    o: Order from C to S;\n    m: Made from S to C cause o;\n    Pack from S to B cause o;\n  }\n  Logout from C to S;\n  Bye from S to C;\n}"

#guard issue (shop) == ""
-- the promise, and that it fails without until
#guard verdict shop "(stronglyImplies (on Logout) (never (or (on Order) (on Made))))" == "proved"
#guard verdict (shop "accept") "(stronglyImplies (on Logout) (never (or (on Order) (on Made))))" == "disproved"
-- the sender waits for the answers it is owed, so an order is still answered
#guard verdict shop "(stronglyImplies (on Order) (allUnless (not stop) (on Made)))" == "proved"
#guard verdict shop "(leadsTo (on Order) (on Made))" == "proved"
-- what other roles do goes on, and the conversation can end
#guard verdict shop "(possibly (and (on Logout) (possibly (on Pack))))" == "proved"
#guard verdict shop "(always (possibly stop))" == "proved"
#guard verdict shop "(possibly (on Order))" == "proved"
#guard verdict shop "(inevitably (on Order))" == "disproved"

/-- A session with more to say when it is cut off. -/
def chat : String :=
  "protocol Chat (C, S) {\n  Login from C to S;\n  accept until Logout {\n    a: Open from C to S;\n    Opened from S to C cause a;\n    Close from C to S;\n  }\n  Logout from C to S;\n}"
#guard verdict chat "(leadsTo (on Opened) (on Close))" == "disproved"
#guard verdict chat "(always (possibly stop))" == "proved"
#guard verdict chat "(stronglyImplies (on Logout) (never (on Close)))" == "proved"

/-- A block nested in the block ends with it. -/
def nested : String :=
  "protocol Rooms (C, S) {\n  Login from C to S;\n  accept until Logout {\n    j: Join from C to S;\n    Joined from S to C cause j;\n    accept {\n      p: Play from C to S;\n      Played from S to C cause p;\n    }\n  }\n  Logout from C to S;\n}"
#guard issue nested == ""
#guard verdict nested "(stronglyImplies (on Logout) (never (or (on Join) (or (on Play) (on Played)))))" == "proved"
#guard verdict nested "(possibly (on Played))" == "proved"

-- each refusal says what is wrong
def has (s sub : String) : Bool := (s.splitOn sub).length > 1
#guard has (issue (shop "accept until Leave")) "never sends Leave"
#guard has (issue (shop "accept until Order")) "never sends Order"
#guard has (issue "protocol P (C, S) {\n  Hi from C to S;\n  accept until Gone {\n    a: Ask from C to S;\n    Ok from S to C cause a;\n  }\n  Gone at C;\n}") "event at one role"
-- the server cannot know what is on its way to it, so it cannot end them
#guard has (issue (shop "accept until Bye")) "Order"
#guard has (issue "protocol P (C, S) {\n  Hi from C to S;\n  accept until Out {\n    a: Ask from C to S;\n    Ok from S to C cause a;\n    News from S to C;\n  }\n  Out from C to S;\n}") "News"
#guard has (issue "protocol P (C, S, B) {\n  Hi from C to S;\n  accept until Out {\n    a: Ask from S to B;\n    Ok from B to S cause a;\n  }\n  Out from C to S;\n}") "ends nothing"
#guard has (issue "protocol P (C, S) {\n  accept until Out {\n    a: Ask from C to S;\n    Ok from S to C cause a;\n  }\n  Out from C to S;\n}") "begins with"
#guard has (issue "protocol P (C, S) {\n  Hi from C to S;\n  loop L {\n    choice {\n      accept until Out { a: Ask from C to S; Ok from S to C cause a; }\n      continue L;\n    } or {\n      Out from C to S;\n      continue L;\n    } or {\n      Bye from C to S;\n    }\n  }\n}") "again"

-- written back as it was read, and drawn
#guard has (str (run "session_check" shop []) "lean") "accept until Logout {"
#guard has (str (run "session_diagram" shop []) "svg") "until Logout"

-- the smaller models agree with the whole one wherever they answer
def two : String :=
  "protocol W (C, S, B) {\n  Hello from C to S;\n  accept until Logout { o: Order from C to S; Made from S to C cause o; Pack from S to B cause o; }\n  accept { q: Ask from C to S; Told from S to C cause q; }\n  Logout from C to S;\n  Bye from S to C;\n}"
def names : List String := ["Hello", "Order", "Made", "Pack", "Ask", "Told", "Logout", "Bye"]
def questions : List String := names.flatMap fun a => (names.filter (· != a)).flatMap fun b =>
  [s!"(precedes (on {a}) (on {b}))", s!"(leadsTo (on {a}) (on {b}))", s!"(stronglyImplies (on {a}) (allUnless (not stop) (on {b})))",
   s!"(stronglyImplies (on {a}) (never (on {b})))"]
def compared : List (String × String × String) := questions.map fun q => (q, str (ask two q) "verdict", str (ask two q 24) "verdict")
#guard compared.all fun (_, whole, small) => small == "" || small == whole
#guard (compared.filter (·.2.2 != "")).length ≥ 100

-- a question about one ended block is settled by the smaller model that keeps only that block
#guard (["(stronglyImplies (on Order) (allUnless (not stop) (or (on Made) (on Bye))))", "(stronglyImplies (on Bye) (never (or (on Order) (on Made))))"]).all fun q =>
  str (ask two q 24) "verdict" == "proved"

-- the theorem about threads that share nothing is not named for sessions a message ends
#guard let a := ask two "(always (possibly stop))"; str a "verdict" == "proved" && str a "theorem" == "" && has (str a "reading") "ended by Logout"

/-- Logs of a conversation and its tasks, each naming its person by token. -/
def site : String :=
  "structure Login where\n  name : String\nstructure LoggedIn where\n  token : Fresh String\nstructure Logout where\n  token : Link String\nstructure Order where\n  token : Link String\nstructure Made where\n  ok : Bool\n" ++
  "protocol Buy (C, S) given token {\n  o: Order from C to S;\n  m: Made from S to C cause o;\n  Thanks from C to S cause m;\n}\n" ++
  "protocol Site (C, S) {\n  accept {\n    l: Login from C to S;\n    i: LoggedIn from S to C cause l;\n    accept until Logout { include Buy C S with token = i.token; }\n    x: Logout from C to S cause i;\n    Bye from S to C cause x;\n  }\n}"
def ev (id l a b : String) (cause : Option String) (fields : List (String × Json)) (session : Option String := none) : Json :=
  Json.mkObj ([("type", Json.str "leanFM"), ("id", Json.str id), ("label", Json.str l), ("from", Json.str a), ("to", Json.str b)] ++
    (if fields.isEmpty then [] else [("fields", Json.mkObj fields)]) ++
    (cause.map fun c => [("cause", Json.str c)]).getD [] ++ (session.map fun s => [("session", Json.str s)]).getD [])
def log (lean : String) (es : List Json) : Json := run "session_conform" lean [("events", Json.arr es.toArray)]
def t : List (String × Json) := [("token", Json.str "7")]
def login : List Json := [ev "1" "Login" "C" "S" none [("name", Json.str "ann")], ev "2" "LoggedIn" "S" "C" (some "1") t]
def order : Json := ev "3" "Order" "C" "S" none t
def made : Json := ev "4" "Made" "S" "C" (some "3") [("ok", Json.bool true)]
def logout : Json := ev "5" "Logout" "C" "S" (some "2") t
def bye : Json := ev "10" "Bye" "S" "C" (some "5") []

#guard issue site == ""
-- the order's Thanks can no longer come: the session was cut off, and is complete
#guard str (log site (login ++ [order, made, logout, bye])) "verdict" == "conforms"
#guard str (log site (login ++ [order, made])) "verdict" == "violates"
#guard str (log site (login ++ [logout, bye])) "verdict" == "conforms"
-- an order after the end, and an end while the answer was owed
#guard has (str (log site (login ++ [logout, order, made, bye])) "reading") "after Logout"
-- once the conversation is over, its token names nothing
#guard str (log site (login ++ [logout, bye, order, made])) "verdict" == "violates"
#guard has (str (log site (login ++ [order, logout, made, bye])) "reading") "owed no answer"
-- someone else signing out ends nothing of hers
def other : List Json := [ev "6" "Login" "C" "S" none [("name", Json.str "bob")], ev "7" "LoggedIn" "S" "C" (some "6") [("token", Json.str "8")], ev "8" "Logout" "C" "S" (some "7") [("token", Json.str "8")], ev "11" "Bye" "S" "C" (some "8") []]
def thanks : Json := ev "9" "Thanks" "C" "S" (some "4") []
#guard str (log site (login ++ other ++ [order, made, thanks, logout, bye])) "verdict" == "conforms"
-- a log that does not say whose session it is
def plain (rows : List (String × String × String × String × Option String × String)) : Json :=
  log chat (rows.map fun (id, l, a, b, c, s) => ev id l a b c [] (some s))
def whose : Json := plain [("1", "Login", "C", "S", none, "x"), ("2", "Logout", "C", "S", none, "x"), ("3", "Open", "C", "S", none, "y"), ("4", "Opened", "S", "C", some "3", "y"), ("5", "Close", "C", "S", none, "y")]
#guard str whose "verdict" == "conforms"
#guard (texts whose "unchecked").any (has · "does not say")

-- the simulator's logs end there too: every seed conforms, and in some a session was cut short
def simulated (seed : Nat) : Json := ((SessionTools.simulate (Json.mkObj [("lean", Json.str site), ("instances", toJson (4 : Nat)),
  ("spread", toJson (6 : Nat)), ("seed", toJson seed)])).toOption.map (·.getObjValD "events")).getD Json.null
def seeds : List Json := (List.range 20).map simulated
def judged (e : Json) : String := ((SessionTools.conform (Json.mkObj [("lean", Json.str site), ("events", e)])).toOption.map (str · "verdict")).getD "?"
def times (w : String) (e : Json) : Nat := (e.compress.splitOn ("\"label\":\"" ++ w ++ "\"")).length - 1
#guard seeds.all (judged · == "conforms")
#guard seeds.any fun e => times "Thanks" e < times "Made" e
#guard seeds.any fun e => times "Logout" e > 0 && times "Order" e > 0

end LeanFM.SessionCtl.UntilTests
