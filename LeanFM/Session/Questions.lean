import LeanFM.Session.Types

/-!
# What a protocol leaves open (clause selfhost.session.questions)

A condition can be well typed, its units right, and still leave someone to choose: when the exchange
rate was taken, how near is near enough, what a bare number counts. These are questions for the person
who wrote the requirement, never issues: nothing here refuses a protocol or changes a verdict.
-/

namespace LeanFM.Session.Questions
open Types Where

structure Question where
  kind : String
  about : List String
  text : String
  deriving Repr, BEq

/-- A message of the protocol, as the questions read it. -/
structure Sent where
  label : String
  id : String
  /-- the id of the message it answers -/
  cause : Option String := none
  guard : Option String := none

/-- Names of money, without case: codes, and the words people count it in. -/
def currencies : List String :=
  ["usd", "eur", "gbp", "jpy", "cny", "inr", "php", "mxn", "cad", "aud", "chf", "brl", "krw", "sgd", "hkd", "nzd", "sek", "nok", "dkk", "zar", "thb", "idr", "vnd",
   "dollar", "dollars", "cent", "cents", "euro", "euros", "pound", "pounds", "pence", "penny", "peso", "pesos", "centavo", "centavos",
   "yen", "yuan", "rupee", "rupees", "paisa", "franc", "francs", "won", "real", "baht"]

def isCurrency (dim : String) : Bool :=
  dim.startsWith "{" && currencies.contains ((dim.drop 1).dropEnd 1).toString.toLower

/-- A unit of one currency per another: the currency given and the one it becomes. -/
def exchange (u : Units.Unit) : Option (String × String) := do
  let (to, _) ← u.dims.find? fun (d, n) => isCurrency d && n > 0
  let (src, _) ← u.dims.find? fun (d, n) => isCurrency d && n < 0
  return (src, to)

/-- Whether an amount in this unit is measured, so never exactly met: it has a part that is a mass, a
length, a temperature, an angle or a current, or it is a duration. Counted things are exact. -/
def measured (q : Quantity) : Bool :=
  q.unit.dims.any (fun (d, _) => ["mass", "length", "temperature", "angle", "current"].contains d) ||
    (!q.point && q.unit.dims == [("time", 1)])

/-- A side that only repeats a field. -/
def copied : Expr → Bool
  | .path .. => true
  | .conv e _ _ => copied e
  | _ => false

/-- Every operation in a condition. -/
def operations : Expr → List (String × Expr × Expr)
  | .bin op a b => (op, a, b) :: (operations a ++ operations b)
  | .neg e | .not e | .unit e _ | .conv e _ _ => operations e
  | _ => []

/-- The structures a protocol's messages use, those inside them included. -/
partial def used (env : Env) (labels : List String) (seen : List String := []) : List String :=
  labels.foldl (fun seen l =>
    if seen.contains l then seen else match Types.find env l with
      | none => seen
      | some m => used env (m.fields.filterMap fun f => match f.ty with
          | .msg n | .list (.msg n) | .opt (.msg n) => some n
          | _ => none) (seen ++ [l])) seen

/-- The questions a protocol leaves open. -/
def ask (env : Env) (msgs : List Sent) : List Question := Id.run do
  let named (x : String) : List String := ((msgs.filter (·.id == x)).map (·.label)).eraseDups
  let structures := (used env (msgs.map (·.label)).eraseDups).filterMap (Types.find env ·)
  -- every condition, as written, with what its names mean
  let guards := msgs.filterMap fun m => m.guard.bind fun g => (parseUnits g).toOption.map fun e =>
    (m.label, e, fun (x : String) => if x == "self" then [m.label] else if x == "cause" then (m.cause.map named).getD [] else named x)
  let constraints := structures.flatMap fun m => m.constraints.filterMap fun c =>
    if c.checkable then (parseUnits c.text).toOption.map fun e => (m.name, selfify e, fun (_ : String) => [m.name]) else none
  let conditions := guards ++ constraints
  -- the fields some condition has another value come before: deadlines
  let limits := conditions.flatMap fun (_, e, labelsOf) => (operations e).flatMap fun (op, a, b) =>
    match op, a, b with
    | "<=", _, .path x [f] | "<", _, .path x [f] | ">=", .path x [f], _ | ">", .path x [f], _ => (labelsOf x).map (·, f)
    | _, _, _ => []
  let mut out : List Question := []
  for m in structures do
    let unitOfField (f : Field) := if f.unit.isEmpty then none else (Units.parse f.unit).toOption
    let times := m.fields.filter fun f => f.point && ((unitOfField f).any fun u => u.dims == [("time", 1)] || u.dims == [("month", 1)])
    for f in m.fields do
      let some (src, to) := (unitOfField f).bind exchange | continue
      if times.any fun t => !limits.contains (m.name, t.name) then continue
      let known := if times.isEmpty then s!"nothing in {m.name} says when it was taken"
        else s!"nothing in {m.name} says when it was taken: {", ".intercalate (times.map (·.name))} only says when it ends"
      let text := s!"{m.name}.{f.name} turns {src} into {to}, and {known}. When is the rate calculated? Carry the time beside it, as in taken : Point \"ms@UTC\" Nat"
      out := out ++ [{ kind := "rate time", about := [m.name ++ "." ++ f.name], text }]
  for (label, e, labelsOf) in conditions do
    for (op, a, b) in operations e do
      if op != "=" || (copied a && copied b) then continue
      let (.ok (some qa), .ok (some qb)) := (unitOf env labelsOf a, unitOf env labelsOf b) | continue
      let q := if qa.zero then qb else qa
      if !measured q then continue
      let show_ (e : Expr) : String := e.render.replace "self." ""
      let text := s!"{label}: {show_ (.bin "=" a b)} compares a measurement exactly, and no measurement is exact. Within what tolerance? Write a range, with >= for the least and <= for the most it may be"
      out := out ++ [{ kind := "tolerance", about := [label], text }]
  let bare := structures.flatMap fun m => m.fields.filterMap fun f =>
    if (f.ty == .nat || f.ty == .int) && f.unit.isEmpty && f.mark == .plain then some s!"{m.name}.{f.name}" else none
  if !bare.isEmpty then
    let (is_, its) := if bare.length == 1 then ("is a number", "its unit") else ("are numbers", "their units")
    let text := s!"{", ".intercalate bare} {is_} with no unit. What does {if bare.length == 1 then "it" else "each"} count or measure? Give {its}, as in Measure \"s\" Nat or Measure \"\{loaf}\" Nat; for a plain number write Measure \"1\" Nat"
    out := out ++ [{ kind := "unit", about := bare, text }]
  return out.eraseDups

end LeanFM.Session.Questions
