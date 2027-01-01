import LeanFM.KiroView
import LeanFM.Session.Syntax

/-! Tests for selfhost.session.units (decision session-units) and selfhost.requirements.ears.units
(decision requirements-ears-units): what a number is in, held from the sentence to the formula. -/
namespace LeanFM.Session.UnitsTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

def oven (cond : String) : String := "structure Order where
  bake : Measure \"s\" Nat
  sent : Point \"ms\" Nat
structure Done where
  took : Measure \"s\" Nat
  tookMs : Header (Measure \"ms\" Nat)
  mass : Measure \"g\" Nat
  flour : Measure \"g/s\" Nat
  core : Point \"degC\" Int
  outer : Point \"degC\" Int
  kel : Point \"K\" Int
  ended : Point \"ms\" Nat
  loaves : Measure \"{loaf}\" Nat
  n : Nat
protocol Oven (Client, Baker) {
  o: Order from Client to Baker;
  d: Done from Baker to Client cause o where " ++ cond ++ ";
}"
def a (t : String) (extra : List (String × Json) := []) : Json := Json.mkObj ([("lean", Json.str t)] ++ extra)
def has (s part : String) : Bool := (s.splitOn part).length > 1
def reason (r : Except String Json) : String := match r with | .error e => e | .ok _ => ""
def out (r : Except String Json) (k : String) : String := match r with
  | .ok j => (j.getObjValD k).getStr?.toOption.getD "" | .error e => e
def refusal (cond : String) : String := reason (check (a (oven cond)))

-- what makes sense is accepted
#guard ["d.took <= o.bake", "d.took <= o.bake + 300 \"s\"", "d.took <= 2 * o.bake", "d.took > 0",
  "d.mass = d.flour * d.took", "d.mass / d.took <= d.flour", "d.took * d.flour <= 300 \"g\"",
  "d.ended >= o.sent", "d.ended - o.sent <= 5000 \"ms\"", "d.ended = o.sent + d.tookMs",
  "d.core <= 99 \"degC\"", "d.core > -5 \"degC\"", "d.core - d.outer <= 4 \"degC\"", "d.core <= d.outer + 4 \"degC\"",
  "d.tookMs = d.took * 1000 \"ms/s\"", "d.took = d.tookMs / 1000 \"ms/s\"", "d.loaves <= 12 \"{loaf}\"", "d.n * 2 <= 7",
  "not (d.took > 300 \"s\") or d.mass <= 300 \"g\""].filter (refusal · != "") == []
-- what does not is refused, naming both sides
#guard has (refusal "d.took <= d.mass") "d.took is an amount in s and d.mass is an amount in g"
#guard has (refusal "d.took = d.core + d.mass") "d.core is a point in degC and d.mass is an amount in g"
#guard has (refusal "d.took <= 300") "300 is a number with no unit"
#guard has (refusal "d.n <= d.took") "d.n is a number with no unit"
#guard has (refusal "d.tookMs = d.took") "to convert, write conv(d.took, \"s\", \"ms\")"
#guard has (refusal "d.ended + o.sent > 0") "two points are not added"
#guard has (refusal "d.ended * 2 >= o.sent") "* needs amounts"
#guard has (refusal "-d.core < d.outer") "a point has no negative"
#guard has (refusal "d.ended >= d.tookMs") "a point is compared with a point"
#guard has (refusal "d.tookMs - d.ended > 0") "an amount less a point is neither"
#guard has (refusal "d.core <= d.kel") "different zeros"
#guard has (refusal "d.core - d.kel > 0") "different zeros"
#guard has (refusal "d.kel <= 99 \"degC\"") "different zeros"
#guard has (refusal "d.core > 0") "0 is a number with no unit"
#guard has (refusal "d.loaves <= 3 \"{roll}\"") "amount in {roll}"
#guard has (refusal "d.took <= 3 \"sek\"") "sek is not a unit LeanFM knows"
-- nonsense in any part of a condition is found, whatever joins it
#guard has (refusal "d.took > 0 and (d.mass > 0 or not (d.took = d.mass))") "d.took is an amount in s"

-- conv: to a smaller unit, by a whole number, checked against what it is given
#guard ["d.tookMs = conv(d.took, s, ms)", "d.tookMs <= conv(10, sec, msec)", "conv(d.took + 5 \"s\", \"s\", \"ms\") >= d.tookMs",
  "conv(d.flour, \"g/s\", \"mg/s\") * d.took <= 9 \"mg\"", "conv(d.took, s, s) = d.took"].filter (refusal · != "") == []
#guard has (refusal "conv(d.tookMs, ms, s) = d.took") "would round"
#guard has (refusal "conv(d.took, ms, usec) > 0") "d.took is an amount in s, not in ms"
#guard has (refusal "conv(d.n, s, ms) = d.tookMs") "a number with no unit, not in s"
#guard has (refusal "conv(d.took, s, g) = d.mass") "different things" && has (refusal "conv(d.took, sek, ms) > 0") "sek is not a unit"
#guard has (refusal "conv(1, month, day) > 0") "not a fixed number of days"
#guard ["conv d.took", "conv(d.took)", "conv(d.took, s)", "conv(d.took, s, ms", "conv(d.took, s, 3) > 0"].all (refusal · != "")
-- what runs is the multiplication, so a log is judged by it
#guard (Where.parse "conv(d.took, sec, msec) <= 9").toOption.map (·.render) == some "(d.took * 1000) <= 9"
#guard Where.run "conv(d.took, sec, msec) = d.ms" (fun _ => some [("took", .num 3), ("ms", .num 3000)]) == .yes
#guard (Where.parseUnits "conv(d.took, sec, msec) <= 9 \"ms\"").toOption.map (·.render) == some "conv(d.took, \"sec\", \"msec\") <= 9 \"ms\""

-- money for things, exchange, interest and calendars
def shop (cond : String) : String := reason (check (a ("structure Ask where
  loaves : Measure \"{loaf}\" Nat
  price : Measure \"{USD}/{loaf}\" Nat
  euros : Measure \"{EUR}\" Nat
  fx : Measure \"{USD}/{EUR}\" Nat
  balance : Measure \"{USD}\" Nat
  rate : Measure \"%/month\" Nat
  term : Measure \"year\" Nat
  utc : Point \"min@UTC\" Nat
  ny : Point \"min@America/New_York\" Nat
  nyDay : Point \"day@America/New_York\" Nat
  plain : Point \"min\" Nat
structure Pay where
  amount : Measure \"{USD}\" Nat
  utc : Point \"min@UTC\" Nat
  ny : Point \"min@America/New_York\" Nat
  nyDay : Point \"day@America/New_York\" Nat
protocol Shop (A, B) {
  o: Ask from A to B;
  p: Pay from B to A cause o where " ++ cond ++ ";
}")))
#guard ["p.amount = o.price * o.loaves", "p.amount <= o.euros * o.fx", "p.amount * 100 \"%\" <= o.balance * (100 \"%\" + o.rate * 1 \"month\")",
  "conv(o.term, year, month) <= 360 \"month\"", "p.utc - o.utc <= 30 \"min\"", "p.ny >= o.ny", "p.nyDay - o.nyDay <= 30 \"day\"",
  "p.ny <= 900 \"min@America/New_York\"", "conv(p.utc, \"min@UTC\", \"s@UTC\") > 0 \"s@UTC\""].filter (shop · != "") == []
#guard has (shop "p.amount = o.price") "{USD}/{loaf}" && has (shop "p.amount = o.euros") "amount in {EUR}" && has (shop "p.amount = o.euros / o.fx") "p.amount"
#guard has (shop "p.amount = conv(o.euros, \"{EUR}\", \"{USD}\")") "multiply by a field that is a rate"
#guard has (shop "p.amount * 100 \"%\" <= o.balance * (100 \"%\" + o.rate)") "o.rate is an amount in %/month"
#guard has (shop "o.term <= 365 \"day\"") "a month is not a fixed number of days" && has (shop "o.term <= 12 \"month\"") "conv(o.term, \"year\", \"month\")"
#guard has (shop "p.ny >= o.utc") "different zeros" && has (shop "p.ny >= o.plain") "different zeros" && has (shop "p.amount > 3 \"min@UTC\"") "point in min@UTC"
#guard has (shop "p.ny - o.ny <= 30 \"min\"") "may jump" && has (shop "p.ny <= o.ny + 30 \"min\"") "may jump"
#guard has (shop "conv(p.ny, \"min@America/New_York\", \"s@America/New_York\") > 0 \"s@America/New_York\"") "jumps"
#guard ["s@EST", "s@CST", "s@", "g@UTC", "degC@UTC", "s@UTC@UTC", "s@/New_York"].all fun u => !(Units.parse u).isOk

-- a locked exchange rate that nobody can game: the provider stamps the arrival, and both answers are bound
def remit (accepted expired : String) : String := "structure Quote where
  rate : Measure \"{centavo}/{cent}\" Nat
  sendBy : Point \"ms@UTC\" Nat
structure Send where
  paid : Measure \"{cent}\" Nat
structure Accepted where
  arrived : Point \"ms@UTC\" Nat
  payout : Measure \"{centavo}\" Nat
structure Expired where
  arrived : Point \"ms@UTC\" Nat
protocol Remit (Sender, Provider) {
  q: Quote from Provider to Sender;
  s: Send from Sender to Provider cause q;
  choice {
    a: Accepted from Provider to Sender cause s where " ++ accepted ++ ";
  } or {
    e: Expired from Provider to Sender cause s where " ++ expired ++ ";
  }
}"
def honest := remit "a.arrived <= q.sendBy and a.payout = s.paid * q.rate" "e.arrived > q.sendBy"
#guard reason (check (a honest)) == ""
#guard has (reason (check (a (remit "a.arrived <= q.sendBy and a.payout = s.paid" "e.arrived > q.sendBy")))) "amount in {centavo}"
#guard has (reason (check (a (remit "a.arrived <= q.rate" "e.arrived > q.sendBy")))) "point in ms@UTC"
def sent (answer : String) (arrived : Nat) (payout : List (String × Json)) : String :=
  let ev (id l s d : String) (c : List (String × Json)) (f : List (String × Json)) :=
    Json.mkObj ([("id", Json.str id), ("session", "1"), ("label", Json.str l), ("from", Json.str s), ("to", Json.str d), ("fields", Json.mkObj f)] ++ c)
  out (conform (a honest [("events", Json.arr #[ev "1" "Quote" "Provider" "Sender" [] [("rate", 56), ("sendBy", 1000)],
    ev "2" "Send" "Sender" "Provider" [("cause", "1")] [("paid", 100)],
    ev "3" answer "Provider" "Sender" [("cause", "2")] ([("arrived", toJson arrived)] ++ payout)])])) "verdict"
#guard sent "Accepted" 1000 [("payout", 5600)] == "conforms" && sent "Expired" 1001 [] == "conforms"
-- a late send at the old rate, a payout at another rate, and a timely send refused
#guard sent "Accepted" 1001 [("payout", 5600)] != "conforms" && sent "Accepted" 900 [("payout", 5700)] != "conforms" && sent "Expired" 900 [] != "conforms"
#guard out (ctl (a honest [("formula", Json.str "(always (implies (on Accepted) (where \"self.arrived <= q.sendBy\")))")])) "verdict" == "proved"

-- units read as people write them
def same (x y : String) : Bool := match Units.parse x, Units.parse y with | .ok p, .ok q => p == q | _, _ => false
#guard same "m/s/s" "m/s^2" && same "N" "kg*m/s^2" && same "J" "N*m" && same "W" "J/s" && same "V*A" "W" && same "kWh" "1000*W*h" == false
#guard same "kWh" "kW*h" && same "L" "1/1*L" && !same "s" "ms" && !same "degC" "K" && same "Hz" "1/s" && same "Pa" "N/m^2"
#guard ["", "s^", "s^0", "s^x", "{", "{}", "s//m", "sek", "S", "*s"].all fun u => !(Units.parse u).isOk

-- a unit is on one plain number
def field (ty : String) : String := reason (check (a ("structure M where\n  f : " ++ ty ++ "\nprotocol P (A, B) {\n  M from A to B;\n}")))
#guard field "Measure \"s\" Nat" == "" && field "QueryParam (Point \"ms\" Int)" == ""
#guard has (field "Measure \"s\" String") "one plain number"
#guard has (field "Measure \"s\" Bool") "one plain number"
#guard has (field "Measure \"s@UTC\" Nat") "the same in every zone" && field "Header (Point \"ms@Europe/Paris\" Nat)" == ""
#guard ["Measure Nat", "Measure \"s\"", "Measure \"s\" (List Nat)", "Measure \"s\" Fresh", "Fresh (Measure \"s\" Nat)", "Link \"s\" Nat", "Measure \"sek\" Nat", "Option (Measure \"s\" Nat)"].all (field · != "")
-- a constraint field is a condition too
def constrained (c : String) : String := "structure M where\n  took : Measure \"s\" Nat\n  small : " ++ c ++ "\nprotocol P (A, B) {\n  M from A to B;\n}"
#guard reason (check (a (constrained "took <= 300 \"s\""))) == ""
#guard has (reason (check (a (constrained "took <= 300")))) "took is an amount in s and 300 is a number with no unit"

#guard reason (check (a (constrained "conv(took, sec, msec) <= 900 \"ms\""))) == ""
#guard has (reason (check (a (constrained "conv(took, month, day) <= 900")))) "not a fixed number of days"

-- generated code is that of plain numbers, the unit in a comment the .proto gives back
def good := "d.took <= o.bake + 300 \"s\""
#guard has (out (types (a (oven good))) "proto") "// measure s" && has (out (types (a (oven good))) "proto") "// header, measure ms"
#guard (match Text.parse (oven good) with
  -- the messages, without the Event envelope LeanFM writes after them
  | .ok r => match Proto.ofProto (((out (types (a (oven good))) "proto").splitOn "// The event envelope").headD "") with
    | .ok env => r.types.all fun m => (env.find? (·.name == m.name)).any fun m' => m'.fields.map Types.Field.render == m.fields.map Types.Field.render
    | .error _ => false
  | .error _ => false)
def api := out (openapi (a (((oven good).replace "to Baker;" "to Baker route \"POST /orders\";").replace "cause o where" "cause o status 200 where") [("role", "Baker")])) "code"
#guard has api "\"x-unit\": \"s\"" && has api "\"x-unit\": \"degC\"\n          \"x-unit-point\": true" && has api "minimum: 0"
/-- The same protocol with no units at all. -/
def bare := ["Measure \"s\" ", "Measure \"g\" ", "Measure \"g/s\" ", "Point \"ms\" ", "Point \"degC\" ", "Point \"K\" ", "Measure \"{loaf}\" "].foldl (fun t m => t.replace m "")
  ((oven "d.took <= o.bake + 300").replace "Header (Measure \"ms\" Nat)" "Header Nat")
def stripNotes (t : String) : String := "\n".intercalate ((t.splitOn "\n").map fun l => (((l.splitOn " -- ").headD l).splitOn " // ").headD l)
#guard stripNotes (out (types (a (oven good))) "leanTypes") == stripNotes (out (types (a bare)) "leanTypes")
#guard reason (check (a bare)) == ""

-- restated in other units, its numbers converted, no verdict changes
def timed (unit : String) (k : Nat) : String := "structure Order where\n  bake : Measure \"" ++ unit ++ "\" Nat\nstructure Done where\n  took : Measure \"" ++ unit ++ "\" Nat\nprotocol T (A, B) {\n  o: Order from A to B;\n  d: Done from B to A cause o where d.took <= o.bake + " ++ toString (60 * k) ++ " \"" ++ unit ++ "\";\n}"
def run (unit : String) (k bake took : Nat) : Bool :=
  let ev (id l s d : String) (c : List (String × Json)) (f : String) (v : Nat) :=
    Json.mkObj ([("id", Json.str id), ("session", "1"), ("label", Json.str l), ("from", Json.str s), ("to", Json.str d), ("fields", Json.mkObj [(f, toJson (v * k))])] ++ c)
  out (conform (a (timed unit k) [("events", Json.arr #[ev "1" "Order" "A" "B" [] "bake" bake, ev "2" "Done" "B" "A" [("cause", "1")] "took" took])])) "verdict" == "conforms"
#guard [(300, 300), (300, 360), (300, 361), (0, 61), (0, 0)].all fun (b, t) => run "s" 1 b t == run "ms" 1000 b t && run "s" 1 b t == decide (t ≤ b + 60)

-- a bounded loop's copies rename their ids and keep their units
def looped (c : String) := "structure M where\n  took : Measure \"s\" Nat\nprotocol P (A, B) {\n  loop L at most 2 {\n    choice {\n      m: M from A to B where m.took <= " ++ c ++ ";\n      continue L;\n    } or {\n      Stop from A to B;\n    }\n  } otherwise {\n    Full from A to B;\n  }\n}"
#guard reason (check (a (looped "300 \"s\""))) == ""
#guard has (reason (check (a (looped "300 \"g\"")))) "300 \"g\" is an amount in g"

-- CTL: a where atom's units are checked before it is decided (selfhost.requirements.ears.units)
def whole := oven "d.took <= o.bake and d.mass <= 300 \"g\" and d.core <= 99 \"degC\""
def f (w : String) : String := "(leadsTo (on Order) (and (on Done) (where \"" ++ w ++ "\")))"
def decided (w : String) : String := out (ctl (a whole [("formula", Json.str (f w))])) "verdict"
#guard decided "d.mass <= 300 \\\"g\\\"" == "proved" && decided "self.took <= cause.bake" == "proved"
#guard decided "d.mass <= 200 \\\"g\\\"" == "disproved" && decided "d.nope = 3" == "disproved"
#guard has (decided "d.mass <= 300 \\\"s\\\"") "d.mass is an amount in g and 300 \"s\" is an amount in s"
#guard has (decided "d.mass <= 300") "no unit" && has (decided "self.took <= cause.sent") "cause.sent is a point in ms"
-- in a batch only the formula at fault is refused
#guard (ctlMany (a whole) [f "d.mass <= 300 \\\"g\\\"", f "d.mass <= 300", "(leadsTo (on Order) (on Done))"]).map (fun r => match r with | .ok j => out (.ok j) "verdict" | .error _ => "refused") == ["proved", "refused", "proved"]

-- EARS: an amount reaches the formula with its unit, or the sentence stays sorry
def ears (t : String) : Ears.Translation × String × String :=
  let tr := Ears.translate ["Order", "Done"] { id := "1.1", text := t }
  match KiroView.decideAll (a whole) [tr] with | [(v, why, _)] => (tr, v, why) | _ => (tr, "", "")
def sends (r : String) : String := "WHEN `Order` is sent THE SYSTEM SHALL send `Done`" ++ r
#guard (ears (sends " with `mass <= 300 g`")).1.formula == some (f "self.mass <= 300 \\\"g\\\"")
#guard (ears (sends " with `mass <= 300 g`")).2.1 == "proved" && (ears (sends " with `mass <= 200g`")).2.1 == "disproved"
#guard (ears (sends " whose `took <= cause.bake and core <= 99 degC`")).2.1 == "proved"
#guard (ears (sends " with `mass <= 300 s`")).2.1 == "refused" && has (ears (sends " with `mass <= 300 s`")).2.2 "amount in s"
-- a deadline stays one beside a condition
#guard (ears (sends " with `mass <= 300 g` within 5 minutes")).1.deadline == "5 minutes" && (ears (sends " with `mass <= 300 g` within 5 minutes")).2.1 == "sorry"
#guard [" weighing under 300 g", " below 200 degrees", " within 300 g", " at 5% moisture", " with 12 {loaf}"].all fun r =>
  (ears (sends r)).2.1 == "sorry" && has (ears (sends r)).2.2 "states an amount"
#guard [" costing $5", " costing $ 5", " for 5 USD", " for 1,000 dollars", " within 1 month", " for 2 years"].all fun r =>
  (ears (sends r)).2.1 == "sorry" && has (ears (sends r)).2.2 "states an amount"
#guard [" by 09:00", " by 5pm", " by 5 pm", " on 2027-01-01", " by Friday", " before noon"].all fun r =>
  (ears (sends r)).2.1 == "sorry" && (has (ears (sends r)).2.2 "time zone" || has (ears (sends r)).2.2 "time bound")
#guard has (ears (sends " within 2 business days")).2.2 "calendar of holidays" && has (ears (sends " soon")).2.2 "time bound (soon)"
#guard (ears (sends " with `conv(took, sec, msec) <= 900 ms`")).1.formula == some (f "conv(self.took, \\\"sec\\\", \\\"msec\\\") <= 900 \\\"ms\\\"")
#guard [" 3", " to client 2 as well", " in step 1 A"].all fun r => !has (ears (sends r)).2.2 "states an amount"
-- where a guarantee would prove or refute something else, nothing is claimed
#guard ["IF `Order` is sent THEN THE SYSTEM SHALL NOT send `Done` with `mass > 300 g`",
  "WHEN `Order` is sent THE SYSTEM SHALL be able to send `Done` with `mass <= 300 g`",
  "WHEN `Order` with `bake > 0 s` is sent THE SYSTEM SHALL send `Done`",
  sends " with `mass <= 300 foo`", sends " with `Order.bake > 0 s`"].all fun t => (ears t).1.formula.isNone && (ears t).2.1 == "sorry"
-- what LeanFM writes as EARS reads back as the same formula
#guard [" with `mass <= 300 g`", " next with `mass <= 300 g`", " with `mass <= 300 g` within 5 minutes", " before the conversation ends with `took <= 3 s`"].all fun r =>
  let tr := (ears (sends r)).1
  let back := Ears.translate ["Order", "Done"] { id := "1.1", text := Ears.earsOf "x" tr }
  tr.formula.isSome && back.formula == tr.formula && back.deadline == tr.deadline
#guard (Ears.translateScenario ["Order", "Done"] ["- **WHEN** `Order` is sent", "- **THEN** `Done` is sent with `mass <= 300 g`"]).formula == some (f "self.mass <= 300 \\\"g\\\"")
#guard has (Ears.translateScenario ["Order", "Done"] ["- **WHEN** `Order` is sent", "- **THEN** `Done` is sent, weighing 300 g"]).why "300 g"

-- a session-type file with units is Lean
structure Order where
  bake : Measure "s" Nat
  sent : Point "ms" Nat
structure Done where
  took : Header (Measure "s" Nat)
  small : took <= 300 "s"
  exact : conv(took, sec, msec) <= 300000 "ms"
example : conv(10, sec, msec) = 10000 := rfl
example : conv(2 + 3, "h", "min") = 300 := rfl
example : (300 "s" : Nat) = 300 := rfl
example : ({ bake := 3, sent := 4 : Order }).bake + 1 = 4 := rfl
-- a number and a string as two arguments are still two
def two (n : Nat) (s : String) : Nat := n + s.length
example : two 1 "a" = 2 := rfl

end LeanFM.Session.UnitsTests
