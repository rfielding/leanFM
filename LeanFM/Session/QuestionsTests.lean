import LeanFM.SessionTools

/-! Tests for selfhost.session.questions (decision session-questions): what a protocol leaves open is
asked, an answer written as the question says ends it, and no verdict changes. -/
namespace LeanFM.Session.QuestionsTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def has (s part : String) : Bool := (s.splitOn part).length > 1
def checked (t : String) : Json := match check (Json.mkObj [("lean", Json.str t)]) with | .ok j => j | .error e => Json.mkObj [("verdict", Json.str e)]
def str (j : Json) (k : String) : String := (j.getObjValD k).getStr?.toOption.getD ""
def asked (t : String) : List (String × String) := match (checked t).getObjValD "questions" with
  | .arr a => a.toList.map fun q => (str q "kind", str q "text") | _ => [("missing", str (checked t) "verdict")]
def kinds (t : String) : List String := (asked t).map (·.1)

-- when is the rate calculated?
def quote (fields : String) (q s : String := "") : String := "structure Quote where\n  rate : Measure \"{PHP}/{USD}\" Nat\n" ++ fields ++
  "structure Send where\n  paid : Measure \"{USD}\" Nat\n  arrived : Point \"ms@UTC\" Nat\nprotocol Remit (Sender, Provider) {\n  q: Quote from Provider to Sender" ++ q ++ ";\n  s: Send from Sender to Provider cause q" ++ s ++ ";\n}"
#guard kinds (quote "") == ["rate time"] && has (asked (quote "")).head!.2 "Quote.rate turns {USD} into {PHP}"
#guard kinds (quote "  taken : Point \"ms@UTC\" Nat\n") == []
-- a deadline does not say when, whichever way the condition is written
#guard [" where s.arrived <= q.sendBy", " where q.sendBy > s.arrived"].all fun c =>
  let t := quote "  sendBy : Point \"ms@UTC\" Nat\n" "" c
  kinds t == ["rate time"] && has (asked t).head!.2 "sendBy only says when it ends"
#guard kinds (quote "  taken : Point \"ms@UTC\" Nat\n  sendBy : Point \"ms@UTC\" Nat\n" " where q.taken <= q.sendBy" " where s.arrived <= q.sendBy and s.arrived >= q.taken") == []
-- an interval is not a time, and a price per loaf is no exchange
#guard kinds (quote "  lasts : Measure \"ms\" Nat\n") == ["rate time"]
#guard kinds ((quote "").replace "{PHP}/{USD}" "{USD}/{loaf}") == []

-- within what tolerance?
def bolt (cond : String) : String := "structure Plan where\n  cut : Measure \"mm\" Nat\n  parts : Measure \"{part}\" Nat\n  takes : Measure \"s\" Nat\n  start : Point \"ms\" Nat\n  size : Measure \"B\" Nat\nstructure Bolt where\n  cut : Measure \"mm\" Nat\n  cutUm : Measure \"um\" Nat\n  parts : Measure \"{part}\" Nat\n  took : Measure \"s\" Nat\n  ends : Point \"ms\" Nat\n  size : Measure \"B\" Nat\nprotocol Cut (Customer, Shop) {\n  p: Plan from Customer to Shop;\n  b: Bolt from Shop to Customer cause p where " ++ cond ++ ";\n}"
#guard ["b.cut = 100 \"mm\"", "b.cut = p.cut + 1 \"mm\"", "b.took = 30 \"s\"", "b.cut > 0 and not (100 \"mm\" = b.cut)", "b.cut = 0"].all fun c => kinds (bolt c) == ["tolerance"]
#guard has (asked (bolt "b.cut = 100 \"mm\"")).head!.2 "b.cut = 100 \"mm\" compares a measurement exactly"
#guard ["b.cut >= 99 \"mm\" and b.cut <= 101 \"mm\"", "b.cut = p.cut", "b.cutUm = conv(p.cut, mm, um)", "b.parts = 12 \"{part}\"",
  "b.parts = p.parts * 2", "b.size = p.size + 4 \"B\"", "b.ends = p.start + 50 \"ms\"", "b.cut != 0"].all fun c => kinds (bolt c) == []
-- a constraint field is a condition too
def held (c : String) : String := "structure M where\n  cut : Measure \"mm\" Nat\n  exact : " ++ c ++ "\nprotocol P (A, B) {\n  M from A to B;\n}"
#guard kinds (held "cut = 100 \"mm\"") == ["tolerance"] && has (asked (held "cut = 100 \"mm\"")).head!.2 "M: cut = 100 \"mm\"" && kinds (held "cut <= 100 \"mm\"") == []

-- what does it count? One question, naming only fields that can be given a unit
def plain := "structure Inner where\n  depth : Int\nstructure Unused where\n  n : Nat\nstructure M where\n  count : Nat\n  id : Fresh Nat\n  many : List Nat\n  maybe : Option Nat\n  name : String\n  page : QueryParam Nat\n  inner : Inner\nprotocol P (A, B) {\n  M from A to B;\n}"
#guard (asked plain).map (fun (k, t) => (k, (t.splitOn " are numbers").head!)) == [("unit", "M.count, M.page, Inner.depth")]
#guard kinds ((plain.replace "count : Nat" "count : Measure \"1\" Nat").replace "QueryParam Nat" "QueryParam (Measure \"{page}\" Nat)" |>.replace "depth : Int" "depth : Measure \"mm\" Int") == []
-- a plain number said to be one is still a plain number
#guard str (checked ((plain.replace "count : Nat" "count : Measure \"1\" Nat").replace "M from A to B" "m: M from A to B where m.count <= 3")) "verdict" == "ok"

-- nothing else in the answer changes
#guard let a := checked plain
  let b := checked (plain.replace "count : Nat" "count : Measure \"1\" Nat")
  str a "verdict" == "ok" && str a "reading" == str b "reading" && a.getObjValD "issues" == b.getObjValD "issues"
#guard let j := checked "protocol P (A, B) {\n  Ask from A to B;\n}"
  str j "verdict" == "ok" && (j.getObjValD "questions") == Json.arr #[]

end LeanFM.Session.QuestionsTests
