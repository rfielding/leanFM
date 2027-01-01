/-!
# Units of measure (clause selfhost.session.units)

A unit as text, read into something two units can be compared by: an exact scale, powers of base
dimensions, and the zero a point on its scale counts from.

```
unit   := factor (("*" | "/") factor)* ("@" zone)?
zone   := "UTC" | Area/City
factor := (name | "{" thing "}" | "1") ("^" power)?
```

`/` divides by the one factor after it: `m/s/s` and `m/s^2` are the same unit. A thing in braces is
counted and is a dimension of its own, so loaves and dollars do not mix. A name that is neither
known nor in braces is refused: a misspelt unit must not become a new one.
-/

namespace LeanFM.Session.Units

structure Unit where
  /-- how many of the base units one of this unit is -/
  scale : Rat := 1
  /-- powers of the base dimensions, sorted by name, none of them 0 -/
  dims : List (String × Int) := []
  /-- what a point's 0 is, where two scales of one dimension have different zeros; empty otherwise -/
  zero : String := ""
  deriving BEq, Repr, Inhabited

/-- No unit: a plain number. -/
def one : Unit := {}

def mergeDims (a b : List (String × Int)) : List (String × Int) :=
  let all := ((a ++ b).map (·.1)).eraseDups.mergeSort (· ≤ ·)
  (all.map fun d => (d, (a.lookup d).getD 0 + (b.lookup d).getD 0)).filter (·.2 != 0)

def Unit.mul (a b : Unit) : Unit := { scale := a.scale * b.scale, dims := mergeDims a.dims b.dims }
def Unit.inv (a : Unit) : Unit := { scale := 1 / a.scale, dims := a.dims.map fun (d, n) => (d, -n) }
def Unit.div (a b : Unit) : Unit := a.mul b.inv

/-- The same unit for an amount, whatever a point's zero would be. -/
def Unit.same (a b : Unit) : Bool := a.scale == b.scale && a.dims == b.dims
/-- The same kind of quantity, on whatever scale. -/
def Unit.alike (a b : Unit) : Bool := a.dims == b.dims

def dim (d : String) (scale : Rat := 1) : Unit := { scale, dims := [(d, 1)] }
def rate (scale : Rat := 1) : Unit := { scale, dims := [("time", -1)] }
/-- Energy is mass * length^2 / time^2, with grams as the base mass: a joule is 1000 of them. -/
def energy (joules : Rat) : Unit := { scale := 1000 * joules, dims := [("length", 2), ("mass", 1), ("time", -2)] }
def power (watts : Rat) : Unit := { scale := 1000 * watts, dims := [("length", 2), ("mass", 1), ("time", -3)] }
def pressure (pascals : Rat) : Unit := { scale := 1000 * pascals, dims := [("length", -1), ("mass", 1), ("time", -2)] }
def volts (v : Rat) : Unit := { scale := 1000 * v, dims := [("current", -1), ("length", 2), ("mass", 1), ("time", -3)] }

/-- Every unit with a name. -/
def table : List (String × Unit) :=
  [ ("ns", dim "time" (1 / 1000000000)), ("us", dim "time" (1 / 1000000)), ("ms", dim "time" (1 / 1000)), ("s", dim "time"),
    ("nsec", dim "time" (1 / 1000000000)), ("usec", dim "time" (1 / 1000000)), ("msec", dim "time" (1 / 1000)), ("sec", dim "time"), ("hour", dim "time" 3600),
    -- a month is no fixed number of days, so the calendar is a dimension of its own
    ("month", dim "month"), ("quarter", dim "month" 3), ("year", dim "month" 12),
    ("min", dim "time" 60), ("h", dim "time" 3600), ("day", dim "time" 86400), ("week", dim "time" 604800),
    ("Hz", rate), ("kHz", rate 1000), ("MHz", rate 1000000), ("GHz", rate 1000000000),
    ("ug", dim "mass" (1 / 1000000)), ("mg", dim "mass" (1 / 1000)), ("g", dim "mass"), ("kg", dim "mass" 1000), ("t", dim "mass" 1000000),
    ("um", dim "length" (1 / 1000000)), ("mm", dim "length" (1 / 1000)), ("cm", dim "length" (1 / 100)), ("m", dim "length"), ("km", dim "length" 1000),
    ("mL", { scale := 1 / 1000000, dims := [("length", 3)] }), ("L", { scale := 1 / 1000, dims := [("length", 3)] }),
    ("K", { dim "temperature" with zero := "K" }), ("degC", { dim "temperature" with zero := "degC" }),
    ("degF", { dim "temperature" (5 / 9) with zero := "degF" }),
    ("deg", dim "angle"),
    ("mA", dim "current" (1 / 1000)), ("A", dim "current"), ("mV", volts (1 / 1000)), ("V", volts 1),
    ("N", { scale := 1000, dims := [("length", 1), ("mass", 1), ("time", -2)] }),
    ("Pa", pressure 1), ("kPa", pressure 1000), ("bar", pressure 100000),
    ("J", energy 1), ("kJ", energy 1000), ("Wh", energy 3600), ("kWh", energy 3600000),
    ("mW", power (1 / 1000)), ("W", power 1), ("kW", power 1000), ("MW", power 1000000),
    ("bit", dim "data" (1 / 8)), ("B", dim "data"), ("kB", dim "data" 1000), ("MB", dim "data" 1000000), ("GB", dim "data" 1000000000),
    ("KiB", dim "data" 1024), ("MiB", dim "data" 1048576), ("GiB", dim "data" 1073741824),
    ("%", { scale := 1 / 100 }) ]

def names : String := ", ".intercalate (table.map (·.1))

def maxText : Nat := 60

/-- One factor: a name, a thing in braces or 1, and its power. -/
def factor (text : String) : Except String Unit := do
  let (name, n) ← match text.splitOn "^" with
    | [a] => pure (a, (1 : Int))
    | [a, p] => match p.toInt? with
      | some k => if k == 0 || k.natAbs > 9 then throw s!"the power {p} is not a whole number from 1 to 9, or its negative" else pure (a, k)
      | none => throw s!"the power {p} is not a whole number"
    | _ => throw s!"{text} has two powers"
  let u ← if name == "1" then pure one
    else if name.startsWith "{" && name.endsWith "}" then do
      let thing := ((name.drop 1).dropEnd 1).toString
      if thing.isEmpty || !(thing.all fun c => c.isAlphanum || c == '_') then
        throw s!"{name}: a thing counted is letters, digits and _, as in \{loaf}"
      pure (dim name)
    else match table.lookup name with
      | some u => pure u
      | none =>
        if name.isEmpty then throw "a unit is missing beside * or /"
        else throw s!"{name} is not a unit LeanFM knows; the known ones are {names}; a thing counted goes in braces, as in \{{name}}"
  if n == 1 then return u
  let base := if n < 0 then u.inv else u
  return (List.replicate (n.natAbs - 1) base).foldl Unit.mul { base with zero := "" }

/-- Read a unit without a zone. -/
def parsePlain (text : String) : Except String Unit := do
  if text.length > maxText then throw s!"a unit is over {maxText} characters"
  let text := text.trimAscii.toString
  if text.isEmpty then throw "the unit is empty; write one, as in \"s\""
  -- split at * and /, remembering which came before each factor
  let parts := text.toList.foldl (fun (acc : List (Char × String)) c =>
    if c == '*' || c == '/' then (c, "") :: acc
    else match acc with
      | (o, w) :: rest => (o, w.push c) :: rest
      | [] => [('*', c.toString)]) [('*', "")]
  match parts.reverse with
  | [(_, only)] => factor only
  | many => many.foldlM (fun acc (o, w) => do
      let u ← factor w.trimAscii.toString
      return if o == '/' then acc.div u else acc.mul u) one

/-- The unit's text without its zone. -/
def withoutZone (text : String) : String := (text.splitOn "@").headD text

/-- A zone's name: UTC, or an Area/City of the time zone database, by its form. -/
def zone (z : String) : Except String String := do
  if z == "UTC" then return z
  let parts := z.splitOn "/"
  if parts.length ≥ 2 && parts.all fun p => (p.toList.head?.map Char.isAlpha).getD false && p.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '+' then return z
  throw s!"{z} does not name one time zone (an abbreviation such as CST is used by several); write UTC or a place, as in s@America/New_York"

/-- Read a unit. An error says what is wrong with it. A zone after @ is where a point of time counts
from: a wall clock there. -/
def parse (text : String) : Except String Unit := do
  match text.splitOn "@" with
  | [_] => parsePlain text
  | [u, z] =>
    let u ← parsePlain u
    if u.dims != [("time", 1)] && u.dims != [("month", 1)] then throw s!"{text}: only a time has a zone"
    return { u with zero := "@" ++ (← zone z.trimAscii.toString) }
  | _ => throw s!"{text} names two zones"

/-- A wall clock that may jump: a zone other than UTC. -/
def Unit.localClock (u : Unit) : Bool := u.zero.startsWith "@" && u.zero != "@UTC"

/-- How many of `b` are in one `a`, a fixed whole number, or why there is none. -/
def factorOf (a b : String) : Except String Nat := do
  let ua ← parse a
  let ub ← parse b
  let calendar (u : Unit) := u.dims.any (·.1 == "month")
  if !ua.alike ub then
    if calendar ua != calendar ub then throw s!"{a} does not convert to {b}: a month is not a fixed number of days"
    throw s!"{a} does not convert to {b} by any constant: they measure different things; multiply by a field that is a rate, as in Measure \"{b}/{a}\" Nat"
  let k := ua.scale / ub.scale
  if k.den == 1 then return k.num.natAbs
  if (1 / k).den == 1 then throw s!"{a} is smaller than {b}, so converting to {b} would round; convert the other side to {a}"
  throw s!"one {a} is {k.num}/{k.den} of {b}, not a whole number, so converting would round"

end LeanFM.Session.Units
