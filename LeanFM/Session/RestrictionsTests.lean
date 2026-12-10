import LeanFM.SessionTools

/-! Tests of value restrictions in one form (clause selfhost.session.restrictions, decision
session-restrictions). -/

namespace LeanFM.Session.RestrictionsTests

open Lean LeanFM.SessionTools

def ctlOn (text formula : String) : Json :=
  match (run "session_ctl" (Json.mkObj [("lean", Json.str text), ("formula", Json.str formula)])).getD (.error "none") with
  | .ok j => j
  | .error e => Json.str e

def verdictOf (j : Json) : String := ((j.getObjValD "values").getObjValAs? String "verdict").toOption.getD ""

-- the shop: its counterexample and its witness both have values keeping p.amount = q.price
def shop : String := include_str "../../examples/sessions/PlaceOrder.leanfm"
#guard verdictOf (ctlOn shop "(leadsTo (on Pay) (on Receipt))") == "found"
#guard verdictOf (ctlOn shop "(possibly (on Receipt))") == "found"
#guard (((ctlOn shop "(possibly (on Receipt))").getObjValD "values").getObjValD "values").compress.contains "\"amount\":\"2\""

-- a constraint field and a where clause no values can keep together: Pay's amount is at most 10, and
-- must equal a price of 20, so the possibly is possible only in the protocol
def tight : String := "structure Quote where
  price : Nat
  pricey : price >= 20

structure Pay where
  amount : Nat
  capped : amount <= 10

protocol Tight (C, S) {
  q: Quote from S to C;
  p: Pay from C to S cause q where p.amount = q.price;
}"
#guard verdictOf (ctlOn tight "(possibly (on Pay))") == "none found"
#guard (((ctlOn tight "(possibly (on Pay))").getObjValD "values").getObjValAs? String "reading").toOption.any
  (fun r => (r.splitOn "not a proof that no values exist").length > 1)

-- every restriction in one list: the where clause and both constraint fields, as conjuncts
def restrictions (text : String) : List String :=
  match (run "session_check" (Json.mkObj [("lean", Json.str text)])).getD (.error "none") with
  | .ok j => ((j.getObjValD "restrictions").getArr?.toOption.getD #[]).toList.filterMap fun r => (r.getObjValAs? String "conjunct").toOption
  | .error _ => []
#guard restrictions tight == ["p.amount = q.price", "q.price >= 20", "p.amount <= 10"]

-- a where clause can only read declared fields, so a restricted path always has fields to fill
#guard match run "session_check" (Json.mkObj [("lean", Json.str "protocol P (A, B) {
  a: Ask from A to B;
  t: Tell from B to A cause a where t.n = 1;
}")]) with
  | some (.error e) => (e.splitOn "Tell has no field n").length > 1
  | _ => false

-- a path with no restrictions on it
#guard verdictOf (ctlOn "structure Ping where
  n : Nat

protocol Q (A, B) {
  Ping from A to B;
}" "(possibly (on Ping))") == "no restrictions"

-- LeanFM's own: possibly OverBound is decided over the view's thread, whose path starts at Page;
-- Page's bound reads s (Shown), from before that thread, so the values are not decided, naming s
def own : String := include_str "../LLMGenerated/LeanFM.leanfm"
#guard verdictOf (ctlOn own "(possibly (on OverBound))") == "not decided"
#guard (((ctlOn own "(possibly (on OverBound))").getObjValD "values").getObjValAs? String "reading").toOption.any
  (fun r => (r.splitOn "reads s, which this path does not include").length > 1)

-- the where atom (selfhost.logic.where-atom): CTL decides what the protocol says about values. The
-- shop's Charge keeps c.amount = p.amount, whatever the spacing; without the clause it is disproved,
-- with the path to the Charge; a message written in two places keeps only what both keep
def verdict (j : Json) : String := (j.getObjValAs? String "verdict").toOption.getD ""
def chargeKeeps : String := "(always (implies (on Charge) (where \"c.amount = p.amount\")))"
#guard verdict (ctlOn shop chargeKeeps) == "proved"
#guard verdict (ctlOn shop "(always (implies (on Charge) (where \"c.amount=p.amount\")))") == "proved"
#guard let j := ctlOn (shop.replace " where c.amount = p.amount" "") chargeKeeps
  verdict j == "disproved" && ((j.getObjValAs? String "report").toOption.getD "").endsWith "Pay -> Charge"
-- a draft's wheres, however each copy is spaced, are read as one conjunct (parseDraft reads each
-- distinct spelling once): both steps keep it, and a step with another conjunct does not
def spaced : Json := Json.mkObj [("id", "spaced"), ("states", Json.arr #["s0", "s1", "s2", "s3"]), ("initial", "s0"),
  ("terminals", Json.arr #["s3"]), ("transitions", Json.arr #[
    Json.mkObj [("src", "s0"), ("dst", "s1"), ("message", "A"), ("from", "X"), ("to", "Y"), ("wheres", Json.arr #["a.n = 1"])],
    Json.mkObj [("src", "s1"), ("dst", "s2"), ("message", "A"), ("from", "X"), ("to", "Y"), ("wheres", Json.arr #["a.n=1", "(a.n < 5)"])],
    Json.mkObj [("src", "s2"), ("dst", "s3"), ("message", "A"), ("from", "X"), ("to", "Y"), ("wheres", Json.arr #["a.n = 2"])]])]
def onDraft (formula : String) : String :=
  match LeanFM.Logic.checkCtl {} (Json.mkObj [("task", spaced), ("formula", Json.str formula)]) with
  | .ok j => verdict j
  | .error e => e
#guard onDraft "(possibly (and (on A) (where \"a.n  =  1\") (where \"a.n < 5\")))" == "proved"
#guard onDraft "(always (implies (on A) (where \"a.n = 1\")))" == "disproved"
#guard onDraft "(always (implies (on A) (or (where \"a.n = 1\") (where \"a.n = 2\"))))" == "proved"

def twice : String := "structure Ask where
  n : Nat

protocol Two (A, B) {
  choice {
    a: Ask from A to B where a.n = 1;
  } or {
    a: Ask from A to B where a.n = 1 and a.n < 5;
  }
}"
#guard verdict (ctlOn twice "(always (implies (on Ask) (where \"a.n = 1\")))") == "proved"
#guard verdict (ctlOn twice "(always (implies (on Ask) (where \"a.n < 5\")))") == "disproved"

end LeanFM.Session.RestrictionsTests
