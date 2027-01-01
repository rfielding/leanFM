import Lean.Data.Json
import LeanFM.Session.Where
import LeanFM.Session.Units

/-!
# Message types (clause selfhost.session.types)

Every message of a protocol has a type. The protocol text declares them as Lean structures, before
the protocols that use them:

```
structure Pay where
  amount : Nat
  card_secr : String
```

A message whose label names a structure carries that structure; a message whose label names none
carries nothing (the empty structure), and so does an event. Field types are `Nat`, `Int`,
`String`, `Bool`, another structure, or `List T` / `Option T` of one of those.
Fields are numbered in the order written, which is their protobuf number: add new fields at the
end.

The types decide three things. A `where` condition must be well typed against them before anything
runs (`checkCondition`): it reads single fields that exist, compares like with like, and is true or
false. A logged event's fields must be fields of its message, of their declared types
(`checkFields`). And the generated outputs (protobuf, Lean, OpenAPI schemas, the Python and
TypeScript message classes) are written from them.

Negative requirements: a type that names no structure, a structure that contains itself, two
structures or two fields with one name, a field name that is a keyword of Lean, Python,
TypeScript or protobuf, a `List` or `Option` of a `List` or `Option`, and more than 256 structures or
64 fields in one are errors. A condition that reads a field whose name ends in `_secr` is refused,
because the fields conditions read are logged; a logged event that carries a `_secr` field, or a
field its message does not declare, is refused. An event (a step at one role) carries the structure
of its name like a message, and no fields when no structure has its name.
-/

namespace LeanFM.Session.Types
open Where

inductive Ty where
  | nat | int | str | bool
  | msg (name : String)
  | list (t : Ty)
  | opt (t : Ty)
  deriving BEq, Repr, Inhabited

/-- A field's part in session identity (selfhost.session.identity.marks): `Fresh T` is minted by the
message that carries it and names a new session; `Link T` names a session minted earlier and takes part in it; `Ref T` names an id a live session
minted and takes no part in it (selfhost.session.identity.ref). -/
inductive Mark where
  | plain | fresh | link
  /-- names an id a live session minted, without taking part in it (selfhost.session.identity.ref) -/
  | ref
  /-- repeats the field of its name in the message this one answers (selfhost.session.identity.echo) -/
  | echo
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Where a field travels: a header is visible to every process that handles the message without
reading its body; path and query are URL parameters; the rest is the body. -/
inductive Place where
  | body | header | path | query
  deriving BEq, Repr, Inhabited, DecidableEq

def Mark.wrapper : Mark → Option String
  | .plain => none | .fresh => some "Fresh" | .link => some "Link" | .ref => some "Ref" | .echo => some "Echo"

def Place.wrapper : Place → Option String
  | .body => none | .header => some "Header" | .path => some "PathParam" | .query => some "QueryParam"

def Place.name : Place → String
  | .body => "body" | .header => "header" | .path => "path" | .query => "query"

def Mark.name : Mark → String
  | .plain => "plain" | .fresh => "fresh" | .link => "link" | .ref => "ref" | .echo => "echo"

/-- The wrapper names a field type may carry, and what each means. -/
def markOf (w : String) : Option Mark :=
  match w with | "Fresh" => some .fresh | "Link" => some .link | "Ref" => some .ref | "Echo" => some .echo | _ => none
def placeOf (w : String) : Option Place :=
  match w with | "Header" => some .header | "PathParam" => some .path | "QueryParam" => some .query | _ => none

structure Field where
  name : String
  ty   : Ty
  /-- Fresh, Link or neither (selfhost.session.identity.marks) -/
  mark : Mark := .plain
  /-- where it travels; body unless the type says Header, PathParam or QueryParam -/
  place : Place := .body
  /-- what the number is measured in, as written; empty for a plain number (selfhost.session.units) -/
  unit : String := ""
  /-- a place on the unit's scale (Point) rather than an amount (Measure) -/
  point : Bool := false
  /-- the protobuf field number a .proto gave it; 0 when numbered by position -/
  number : Nat := 0
  /-- the field's name in the .proto when it differs from `name`, its JSON name -/
  protoName : String := ""
  deriving BEq, Repr, Inhabited

/-- A constraint field: a proposition about the structure's own fields (`bounded : amount <= 10000`).
It is not sent; a value of the structure cannot be made without it holding. When the proposition is
in LeanFM's condition language it is also checked on every logged message, given to generated
code as a check at construction and to OpenAPI as bounds; otherwise only Lean proves it. -/
structure Constraint where
  name : String
  text : String
  /-- the condition language reads it, so the tools check it too -/
  checkable : Bool
  deriving BEq, Repr, Inhabited

structure Message where
  name   : String
  fields : List Field
  doc    : String := ""
  /-- constraint fields, in the order written -/
  constraints : List Constraint := []
  /-- the constructor's name when the structure names one (`mk ::`), and whether it is private:
  a private constructor means only a smart constructor, which checks first, makes values -/
  ctor : String := ""
  privateCtor : Bool := false
  deriving BEq, Repr, Inhabited

/-- The structures a text declares, in the order written. -/
abbrev Env := List Message

def maxMessages : Nat := 256
def maxFieldsPer : Nat := 64

def builtins : List (String × Ty) :=
  [("Nat", .nat), ("Int", .int), ("String", .str), ("Bool", .bool)]

/-- A plain type name as written: a builtin, or a structure's name. -/
def Ty.ofName (n : String) : Ty := (builtins.lookup n).getD (.msg n)

def Ty.render : Ty → String
  | .nat => "Nat" | .int => "Int" | .str => "String" | .bool => "Bool"
  | .msg n => n
  | .list t => "List " ++ t.render
  | .opt t => "Option " ++ t.render

/-- A field's type as protocol text writes it, marks and placement included: `Link String`,
`Header (Link String)`, `QueryParam Nat`. -/
def Field.render (f : Field) : String :=
  let inner := match f.mark.wrapper with
    | some w => s!"{w} {f.ty.render}"
    | none => if f.unit.isEmpty then f.ty.render else s!"{if f.point then "Point" else "Measure"} \"{f.unit}\" {f.ty.render}"
  match f.place.wrapper with
  | some w => if f.mark == .plain && f.unit.isEmpty then s!"{w} {inner}" else s!"{w} ({inner})"
  | none => inner

/-- The marks and placement as a comment for generated code, which carries plain values. -/
def Field.note (f : Field) : String :=
  let parts := (if f.mark == .plain then [] else [f.mark.name]) ++ (if f.place == .body then [] else [f.place.name]) ++
    (if f.unit.isEmpty then [] else [s!"{if f.point then "point" else "measure"} {f.unit}"])
  if parts.isEmpty then "" else " -- " ++ ", ".intercalate parts

/-- Words that cannot be field names in some generated language. -/
def reserved : List String :=
  [ "and", "as", "assert", "async", "await", "break", "case", "catch", "class", "const", "continue",
    "def", "default", "del", "delete", "do", "elif", "else", "end", "enum", "except", "export",
    "extends", "false", "finally", "for", "from", "fun", "function", "global", "if", "import", "in",
    "instance", "interface", "is", "lambda", "let", "match", "message", "namespace", "new", "none",
    "nonlocal", "not", "null", "open", "option", "optional", "or", "package", "pass", "raise",
    "repeated", "return", "self", "structure", "switch", "syntax", "then", "this", "throw", "true",
    "try", "type", "typeof", "var", "void", "where", "while", "with", "yield", "None", "True", "False",
    -- Lean's own words, since a structure declaration is Lean (selfhost.session.lean-syntax)
    "at", "by", "have", "show", "deriving", "theorem", "example", "variable", "universe", "mut", "abbrev",
    "inductive", "mutual", "section", "private", "protected", "unless", "calc", "suffices", "nomatch",
    "Type", "Prop", "Sort" ]

def isAsciiIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && c.toNat < 128 && cs.all fun d => (d.isAlphanum || d == '_') && d.toNat < 128
  | [] => false

def isSecret (name : String) : Bool := name.endsWith "_secr"

def find (env : Env) (name : String) : Option Message := env.find? (·.name == name)

/-- The fields a label carries: its structure's, or none when no structure has that name. -/
def fieldsOf (env : Env) (label : String) : List Field := ((find env label).map (·.fields)).getD []

/-- The secret fields a message carries, as paths (`card.number_secr`), nested structures included. -/
partial def secretPaths (env : Env) (label : String) (fuel : Nat := 16) : List String :=
  match fuel with
  | 0 => []
  | fuel + 1 => (fieldsOf env label).flatMap fun f =>
    if isSecret f.name then [f.name] else
    let inner := match f.ty with
      | .msg m | .opt (.msg m) | .list (.msg m) => secretPaths env m fuel
      | _ => []
    inner.map (f.name ++ "." ++ ·)

def fieldNames (env : Env) (label : String) : String :=
  match fieldsOf env label with
  | [] => s!"{label} carries no fields; declare them, as in structure {label} where amount : Nat"
  | fs => s!"the fields of {label} are {", ".intercalate (fs.map (·.name))}"

/-! ## Checking the declarations -/

/-- The structures a type refers to. -/
def Ty.refs : Ty → List String
  | .msg n => [n]
  | .list t | .opt t => t.refs
  | _ => []

/-- Structures in an order where each comes after every structure it uses; an error names a cycle. -/
partial def ordered (env : Env) : Except String (List Message) := do
  let rec visit (path : List String) (done : List String) (n : String) : Except String (List String) := do
    if done.contains n then return done
    if path.contains n then throw s!"structure {n} contains itself (through {" -> ".intercalate ((path.reverse.dropWhile (· != n)) ++ [n])})"
    let some m := find env n | return done
    let mut d := done
    for f in m.fields do
      for r in f.ty.refs do d ← visit (n :: path) d r
    return d ++ [n]
  let mut done : List String := []
  for m in env do done ← visit [] done m.name
  return done.filterMap (find env)

/-! ## Conditions -/

inductive Base where
  | num | str | bool
  deriving BEq, Repr, Inhabited

def Base.render : Base → String
  | .num => "a number" | .str => "a string" | .bool => "true or false"

def baseOf : Value → Base
  | .num _ => .num | .str _ => .str | .bool _ => .bool

/-- The scalar type at a field path of a label's structure. `forLog` changes only the wording. -/
partial def leaf (env : Env) (label : String) (path : List String) : Except String Ty := do
  let rec go (owner : String) (seen : List String) : List String → Except String Ty
    | [] => throw s!"{label}.{".".intercalate seen} is a whole structure; read one of its fields"
    | f :: rest => do
      let some fld := (fieldsOf env owner).find? (·.name == f)
        | throw s!"{owner} has no field {f}; {fieldNames env owner}"
      let here := ".".intercalate (seen ++ [f])
      let t := match fld.ty with | .opt t => t | t => t
      match t, rest with
      | .list _, _ => throw s!"{label}.{here} is a list; a condition or log reads single values"
      | .msg m, [] => throw s!"{label}.{here} is a {m}; read one of its fields"
      | .msg m, _ => go m (seen ++ [f]) rest
      | _, [] => return t
      | _, _ => throw s!"{label}.{here} is {t.render}, which has no fields"
  go label [] path

def Ty.base : Ty → Base
  | .str => .str | .bool => .bool | _ => .num

/-- The type of a condition, given the labels each message id can have. -/
partial def typeOf (env : Env) (labelsOf : String → List String) : Expr → Except String Base
  | .lit v => return baseOf v
  | .path x f => do
    let ls := labelsOf x
    if ls.isEmpty then throw s!"{x} is not a message id of this protocol"
    if f.isEmpty then throw s!"{x} is a whole message; read one of its fields, as in {x}.amount"
    -- a condition may read a secret: the _secr mark is a question protocol tests ask (session_ctl's
    -- secret atom), not a rule every project keeps
    let mut found : Option Base := none
    for l in ls do
      let b := (← leaf env l f).base
      if let some b0 := found then
        if b0 != b then throw s!"{x}.{".".intercalate f} is {b0.render} in one message and {b.render} in another"
      found := some b
    return found.getD .num
  | .neg e => do
    let t ← typeOf env labelsOf e
    if t != .num then throw s!"- needs a number, and {e.render} is {t.render}"
    return .num
  | .not e => do
    let t ← typeOf env labelsOf e
    if t != .bool then throw s!"not needs true or false, and {e.render} is {t.render}"
    return .bool
  | .unit e _ => typeOf env labelsOf e
  | .conv e a b => do
    match ← typeOf env labelsOf e with
    | .num => return .num
    | _ => throw s!"conv({e.render}, {a}, {b}): {e.render} is not a number"
  | .bin op a b => do
    let ta ← typeOf env labelsOf a
    let tb ← typeOf env labelsOf b
    let both (t : Base) : Bool := ta == t && tb == t
    match op with
    | "and" | "or" => if both .bool then return .bool else throw s!"{op} needs true or false on both sides: {a.render} is {ta.render}, {b.render} is {tb.render}"
    | "+" | "-" | "*" | "/" => if both .num then return .num else throw s!"{op} needs numbers: {a.render} is {ta.render}, {b.render} is {tb.render}"
    | "=" | "!=" => if ta == tb then return .bool else throw s!"{a.render} is {ta.render} and {b.render} is {tb.render}; {op} compares like with like"
    | _ => if both .num || both .str then return .bool else throw s!"{op} compares two numbers or two strings: {a.render} is {ta.render}, {b.render} is {tb.render}"

/-! ## What a number is in (selfhost.session.units) -/

/-- A number's unit, and whether it is a place on that unit's scale or an amount. -/
structure Quantity where
  unit : Units.Unit := {}
  /-- as people write it, for messages; empty when it was computed -/
  text : String := ""
  point : Bool := false
  /-- the number 0 with no unit, which is as good an amount in any unit -/
  zero : Bool := false
  /-- a number written with its unit: an amount, or beside a point a place on the same scale (99 "degC") -/
  written : Bool := false
  deriving Repr, Inhabited

def Quantity.plain (q : Quantity) : Bool := !q.point && q.unit.same Units.one

def Quantity.render (q : Quantity) : String :=
  if q.plain then "a number with no unit"
  else
    let u := if !q.text.isEmpty then q.text else
      let dims := ", ".intercalate (q.unit.dims.map fun (d, n) => if n == 1 then d else s!"{d}^{n}")
      let ds := if dims.isEmpty then "a ratio" else dims
      if q.unit.scale == 1 then ds else s!"{ds}, scale {(Where.Value.num q.unit.scale).render}"
    if q.point then s!"a point in {u}" else s!"an amount in {u}"

/-- The field at a path of a label's structure, when there is one. -/
partial def fieldAt (env : Env) (label : String) : List String → Option Field
  | [] => none
  | f :: rest => do
    let fld ← (fieldsOf env label).find? (·.name == f)
    if rest.isEmpty then return fld
    match fld.ty with
    | .msg m | .opt (.msg m) => fieldAt env m rest
    | _ => none

/-- How to write `b` (`text`) in `a`'s unit, when they differ only in scale. -/
def conversion (a b : Quantity) (text : String) : String :=
  if a.text.isEmpty || b.text.isEmpty || a.unit.zero != b.unit.zero || (b.point && b.unit.localClock) then "" else
  match Units.factorOf b.text a.text with
  | .ok _ => s!"; to convert, write conv({text}, \"{b.text}\", \"{a.text}\")"
  | .error _ => if a.unit.dims.any (·.1 == "month") != b.unit.dims.any (·.1 == "month") && (a.unit.dims ++ b.unit.dims).any (·.1 == "time")
      then "; a month is not a fixed number of days" else ""

/-- What a condition's number is in; `none` for a string or a truth value. The condition is already
well typed (`typeOf`). An error names both sides and what each is in. -/
partial def unitOf (env : Env) (labelsOf : String → List String) : Expr → Except String (Option Quantity)
  | .lit (.num q) => return some { zero := q == 0 }
  | .lit _ => return none
  | .unit _ u => do
    let unit ← Units.parse u
    -- a time with a zone is a place on that zone's clock, never an amount
    let zoned := unit.zero.startsWith "@"
    return some { unit, text := u, point := zoned, written := !zoned }
  | .conv e a b => do
    let some q ← unitOf env labelsOf e | return none
    let ua ← Units.parse a
    let ub ← Units.parse b
    -- a number alone is in the unit conv says; anything else has to be in it already
    let q : Quantity := match e with
      | .lit _ => { unit := ua, text := a, written := true }
      | _ => q
    let name := s!"conv({e.render}, {a}, {b})"
    if !(q.unit.same ua) then throw s!"{name}: {e.render} is {q.render}, not in {a}"
    if q.point && q.unit.zero != ub.zero then throw s!"{name}: {e.render} is {q.render}, and {b} counts from a different zero"
    if q.point && q.unit.localClock && !(ua.same ub) then throw s!"{name}: a clock in {(q.unit.zero.drop 1).toString} jumps, so its times convert by no constant; use UTC"
    return some { q with unit := ub, text := b }
  | .path x f => do
    let mut found : Option Quantity := none
    for l in labelsOf x do
      let some fld := fieldAt env l f | continue
      let q : Quantity ← if fld.unit.isEmpty then pure {} else do
        pure { unit := ← Units.parse fld.unit, text := fld.unit, point := fld.point }
      if let some q0 := found then
        if !(q0.unit == q.unit && q0.point == q.point) then
          throw s!"{".".intercalate (x :: f)} is {q0.render} in one message and {q.render} in another"
      found := some q
    return some (found.getD {})
  | .neg e => do
    let q ← unitOf env labelsOf e
    if let some q := q then
      if q.point then throw s!"{e.render} is {q.render}, and a point has no negative; subtract another point to get an amount"
    return q
  | .not e => do discard <| unitOf env labelsOf e; return none
  | .bin op a b => do
    let (some qa, some qb) := (← unitOf env labelsOf a, ← unitOf env labelsOf b) | return none
    let sides := s!"{a.render} is {qa.render} and {b.render} is {qb.render}"
    let declare := if qa.plain != qb.plain then
        s!"; declare the unit, as in Measure \"s\" Nat, or write it after a number, as in 300 \"s\""
      else ""
    let convert := if qa.unit.scale ≤ qb.unit.scale then conversion qa qb b.render else conversion qb qa a.render
    -- the unit both are in, a bare 0 taking the other's
    let sameUnit : Except String Quantity :=
      if qa.zero && !qb.point then .ok qb
      else if qb.zero && !qa.point then .ok qa
      else if qa.unit.same qb.unit then .ok (if qa.text.isEmpty then qb else qa)
      else .error (declare ++ convert)
    let sameZero := qa.unit.zero == qb.unit.zero
    -- a local clock finer than a day jumps, so nothing is measured along it
    let jumps (q : Quantity) : Bool := q.point && q.unit.localClock && q.unit.dims == [("time", 1)] && q.unit.scale < 86400
    match op with
    | "*" | "/" =>
      if qa.point || qb.point then throw s!"{sides}; {op} needs amounts, and a point less another point is one"
      if qb.plain then return some { qa with zero := false, written := false }
      if qa.plain && op == "*" then return some { qb with zero := false, written := false }
      return some { unit := if op == "*" then qa.unit.mul qb.unit else qa.unit.div qb.unit }
    | "+" | "-" =>
      let u ← sameUnit.mapError fun why => s!"{sides}; {op} needs both in one unit{why}"
      if let some q := [qa, qb].find? jumps then
        throw s!"{sides}; a clock in {(q.unit.zero.drop 1).toString} may jump, so {op} on its times is not an amount of time; use UTC"
      match qa.point, qb.point with
      | false, false => return some { u with zero := qa.zero && qb.zero, written := false }
      | true, false => return some qa
      | false, true =>
        if op == "+" then return some qb
        throw s!"{sides}; an amount less a point is neither"
      | true, true =>
        if op == "+" then throw s!"{sides}; two points are not added, but one less the other is an amount"
        if !sameZero then throw s!"{sides}; they count from different zeros"
        return some { unit := { qa.unit with zero := "" }, text := Units.withoutZone qa.text }
    | "and" | "or" => return none
    | _ =>
      discard <| sameUnit.mapError fun why => s!"{sides}; {op} compares two numbers in one unit{why}"
      -- a number with its unit, beside a point, is a place on that point's scale
      let mixed := qa.point != qb.point && !(qa.written || qb.written)
      if mixed then throw s!"{sides}; a point is compared with a point, and an amount with an amount"
      if (qa.point || qb.point) && !sameZero then throw s!"{sides}; they count from different zeros"
      return none

/-- A condition's text, parsed and typed: it must be true or false. -/
def checkCondition (env : Env) (labelsOf : String → List String) (text : String) : Except String Expr := do
  let e ← (Where.parseUnits text).mapError fun m => s!"where {text}: {m}"
  match typeOf env labelsOf e with
  | .ok .bool =>
    -- well typed, so now what each number is in (selfhost.session.units)
    discard <| (unitOf env labelsOf e).mapError fun m => s!"where {text}: {m}"
    return e.erase
  | .ok t => throw s!"where {text}: the condition is {t.render}, not true or false"
  | .error m => throw s!"where {text}: {m}"

/-! ## Integers on the wire (selfhost.session.envelope) -/

/-- The largest integer a double holds exactly: 2^53 - 1. Beyond it a JSON number is not exact in
most languages, so integers travel as decimal strings. -/
def maxSafe : Nat := 9007199254740991

/-- A decimal string as an integer: an optional `-` and 1 to 20 digits, nothing else. -/
def decimal? (s : String) : Option Int :=
  let (neg, ds) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  if ds.isEmpty || ds.length > 20 || !ds.all Char.isDigit then none
  else
    let n : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
    some (if neg then -(n : Int) else n)

/-- An integer as JSON gives it: a decimal string, or a number that is a whole number within 2^53 - 1. -/
def integer? (v : Value) : Except String Int :=
  match v with
  | .str t => match decimal? t with
    | some n => .ok n
    | none => .error s!"{v.render} is not a decimal integer"
  | .num q =>
    if q.den != 1 then .error s!"{v.render} is not a whole number"
    else if q.num.natAbs > maxSafe then .error s!"{v.render} is beyond 2^53 - 1, where JSON numbers are not exact; send it as a decimal string"
    else .ok q.num
  | _ => .error s!"{v.render} is not an integer"

/-! ## Constraint fields -/

/-- A constraint's condition with each bare field name read as a field of the message itself
(`amount` becomes `self.amount`). -/
partial def selfify : Where.Expr -> Where.Expr
  | .path x f => .path "self" (x :: f)
  | .neg e => .neg (selfify e)
  | .not e => .not (selfify e)
  | .unit e u => .unit (selfify e) u
  | .conv e a b => .conv (selfify e) a b
  | .bin op a b => .bin op (selfify a) (selfify b)
  | e => e

/-- `given` are the fields some protocol of the text is given (selfhost.session.identity.scopes):
the include binds the field that mints each, so its Link needs no Fresh field of its own name. -/
def check (env : Env) (givens : List String := []) : Except String Unit := do
  if env.length > maxMessages then throw s!"at most {maxMessages} structures"
  for m in env do
    if !isAsciiIdent m.name then throw s!"structure {m.name}: a structure's name is letters, digits and _ (it names a protobuf message)"
    if (builtins.lookup m.name).isSome || ["List", "Option", "Array", "Measure", "Point"].contains m.name then
      throw s!"structure {m.name}: {m.name} is a built-in type"
    if (env.filter (·.name == m.name)).length > 1 then throw s!"structure {m.name} is declared twice"
    if m.fields.length > maxFieldsPer then throw s!"structure {m.name} has more than {maxFieldsPer} fields"
    for f in m.fields do
      if !isAsciiIdent f.name then throw s!"{m.name}.{f.name}: a field name is letters, digits and _"
      if reserved.contains f.name then throw s!"{m.name}.{f.name}: {f.name} is a keyword in a generated language; choose another name"
      if (m.fields.filter (·.name == f.name)).length > 1 then throw s!"{m.name} has two fields named {f.name}"
      match f.ty with
      | .list (.list _) | .list (.opt _) | .opt (.list _) | .opt (.opt _) =>
        throw s!"{m.name}.{f.name}: {f.ty.render} has no protobuf form; a List or Option holds one plain type"
      | _ => pure ()
      for r in f.ty.refs do
        if (find env r).isNone then throw s!"{m.name}.{f.name}: {r} is not a declared structure or a built-in type (Nat, Int, String, Bool)"
      -- a unit is on one plain number (selfhost.session.units)
      if !f.unit.isEmpty || f.point then
        match Units.parse f.unit with
        | .error e => throw s!"{m.name}.{f.name}: {e}"
        | .ok u => if !f.point && u.zero.startsWith "@" then throw s!"{m.name}.{f.name}: an amount of time is the same in every zone; write Measure \"{Units.withoutZone f.unit}\", or Point \"{f.unit}\" for a time there"
        if f.ty != .nat && f.ty != .int then throw s!"{m.name}.{f.name}: {f.render} puts a unit on a {f.ty.render}; a unit is on one plain number, Nat or Int"
        if f.mark != .plain then throw s!"{m.name}.{f.name}: an id has no unit; it is {f.mark.name} or it is measured"
      -- identity marks and placement go on one plain value (selfhost.session.identity.marks)
      if f.mark != .plain || f.place != .body then
        match f.ty with
        | .nat | .int | .str | .bool => pure ()
        | _ => throw s!"{m.name}.{f.name}: {f.render} marks a {f.ty.render}; a Fresh, Link, Ref, Echo, Header, PathParam or QueryParam field holds one plain value (Nat, Int, String or Bool)"
  -- a Link names a session some message mints: a Fresh field of its name and type must exist
  for m in env do
    for f in m.fields do
      if (f.mark == .link || f.mark == .ref) && !givens.contains f.name && !(env.any fun m2 => m2.fields.any fun g => g.mark == .fresh && g.name == f.name && g.ty == f.ty) then
        throw s!"{m.name}.{f.name}: {if f.mark == .ref then "Ref" else "Link"} {f.ty.render} names a session no message mints; declare {f.name} : Fresh {f.ty.render} on the message that starts it"
  discard <| ordered env
  -- what the numbers of each constraint are in (selfhost.session.units)
  for m in env do
    for c in m.constraints do
      -- a conversion that does not read is an error, never a constraint carried unread
      if (c.text.splitOn "conv(").length > 1 then
        if let .error why := Where.parseUnits c.text then throw s!"{m.name}.{c.name}: {c.text}: {why}"
      if let .ok e := Where.parseUnits c.text then
        if let .error why := unitOf env (fun _ => [m.name]) (selfify e) then
          throw s!"{m.name}.{c.name}: {c.text}: {why.replace "self." ""}"

/-- What a constraint calls the length of a raw body in bytes (selfhost.session.wire-constraints). -/
def sizeName : String := "size"

/-- Whether a message's constraints read the length of its raw body. -/
def readsSize (m : Message) : Bool :=
  !(m.fields.any (·.name == sizeName)) &&
    m.constraints.any fun c => ((Where.parse c.text).toOption.map fun ex => ex.paths.any (·.1 == sizeName)).getD false

/-- A Header field's header, in the usual HTTP form: the name split before each capital that starts
a word (a run of capitals is one word) and at each _, each part capitalised and joined by -:
cacheControl is Cache-Control, xRequestId is X-Request-Id, xAPIKey is X-Api-Key, id is Id. HTTP
compares header names without regard to case (selfhost.session.wire-constraints). -/
def headerName (field : String) : String := Id.run do
  let cs := field.toList.toArray
  let mut words : Array String := #[]
  let mut cur : String := ""
  for i in [0:cs.size] do
    let c := cs[i]!
    if c == '_' then
      if !cur.isEmpty then words := words.push cur
      cur := ""
      continue
    let prevLower := i > 0 && (cs[i-1]!.isLower || cs[i-1]!.isDigit)
    let nextLower := i + 1 < cs.size && cs[i+1]!.isLower
    let prevUpper := i > 0 && cs[i-1]!.isUpper
    if c.isUpper && !cur.isEmpty && (prevLower || (prevUpper && nextLower)) then
      words := words.push cur
      cur := ""
    cur := cur.push c
  if !cur.isEmpty then words := words.push cur
  return "-".intercalate (words.toList.map fun w =>
    match w.toList with
    | [] => ""
    | c :: rest => String.ofList (c.toUpper :: rest.map Char.toLower))

/-- A message's fields as the condition language reads them: integers sent as decimal strings
become numbers, by the field's declared type. -/
def constraintValues (m : Message) (fields : List (String × Value)) : List (String × Value) :=
  fields.map fun (k, v) =>
    -- a raw body's size is a whole number of bytes, however the log wrote it
    let declared : Option Ty := if k == sizeName && readsSize m then some Ty.nat else (m.fields.find? (·.name == k)).map (·.ty)
    match declared, v with
    | some Ty.nat, .str t | some Ty.int, .str t => match decimal? t with
      | some n => (k, .num n)
      | none => (k, v)
    | _, _ => (k, v)

/-- The first checkable constraint of a message that its fields break, with what was read; a
constraint that reads a field the fields lack is not decided here. -/
def brokenConstraint (m : Message) (fields : List (String × Value)) : Option (Constraint × String) := Id.run do
  let vals := constraintValues m fields
  let look : Where.Lookup := fun x => if x == "self" then some vals else none
  for c in m.constraints do
    if !c.checkable then continue
    let .ok ex := Where.parse c.text | continue
    match Where.value look (selfify ex) with
    | .ok (.bool false) =>
      let read := ", ".intercalate (ex.paths.eraseDups.filterMap fun (x, _) => (vals.lookup x).map fun v => s!"{x} = {v.render}")
      return some (c, read)
    | _ => pure ()
  return none

/-- Whether a logged message is one its constructor could have made: the first broken constraint,
as a violation to report (not a malformed log, which `checkFields` refuses). -/
def constraintProblem (env : Env) (label : String) (fields : List (String × Value)) : Option String := do
  let m ← find env label
  let top := fields.filter (fun (k, _) => !(k.contains '.'))
  let (c, read) ← brokenConstraint m top
  return s!"{label}.{c.name} does not hold: {c.text} ({read}); no {label} can be made with these fields"

/-! ## Logged fields -/

/-- A logged event's fields against its message's structure. -/
def checkFields (env : Env) (label : String) (isAct : Bool) (fields : List (String × Value)) : Except String Unit := do
  if fields.isEmpty then return
  -- an event carries the structure of its name, the record of its local step, or nothing
  if isAct && (find env label).isNone then
    throw s!"{label} is an event no structure names, and such an event carries no fields"
  for (k, v) in fields do
    let path := k.splitOn "."
    -- a raw body's length, when its structure's constraints read it (selfhost.session.wire-constraints)
    if k == sizeName && ((find env label).map readsSize).getD false then
      match integer? v with
      | .ok n => if n < 0 then throw s!"{label}.size is a length in bytes, and the log has {v.render}"
      | .error why => throw s!"{label}.size is a length in bytes, and {why}"
      continue
    -- a log may carry secrets (such a log is sensitive); a secret sent across the network is what
    -- session_review reports, with a counterexample
    let t ← leaf env label path
    match t, v with
    | .nat, .num _ | .nat, .str _ | .int, .num _ | .int, .str _ =>
      match integer? v with
      | .ok n => if t == .nat && n < 0 then throw s!"{label}.{k} is a Nat, and the log has {v.render}"
      | .error why => throw s!"{label}.{k} is {t.render}, and {why}"
    | .str, .str _ | .bool, .bool _ => pure ()
    | _, _ => throw s!"{label}.{k} is {t.render}, and the log has {v.render}"


/-- Logged fields with integers as exact numbers, after `checkFields` has accepted them. -/
def coerceFields (env : Env) (label : String) (fields : List (String × Value)) : List (String × Value) :=
  fields.map fun (k, v) =>
    match leaf env label (k.splitOn "."), integer? v with
    | .ok .nat, .ok n | .ok .int, .ok n => (k, .num n)
    | _, _ => (k, v)

/-! ## Generated forms -/

/-- The structures every label of the protocol needs: the declared ones in dependency order, then an
empty one for each label that names no structure. -/
def complete (env : Env) (labels : List String) (onlyUsed : Bool := false) : Except String (List Message) := do
  let ord ← ordered env
  -- the structures the labels reach through their fields
  let rec reach (fuel : Nat) (seen : List String) (todo : List String) : List String :=
    match fuel, todo with
    | 0, _ | _, [] => seen
    | f + 1, n :: rest =>
      if seen.contains n then reach f seen rest
      else reach f (n :: seen) (rest ++ (fieldsOf env n).flatMap (·.ty.refs))
  let used := reach (maxMessages * (maxFieldsPer + 1) + labels.length) [] labels
  let ord := if onlyUsed then ord.filter (used.contains ·.name) else ord
  let extra := labels.eraseDups.filter (fun l => (find env l).isNone) |>.map fun l => ({ name := l, fields := [] } : Message)
  return ord ++ extra

def protoScalar : Ty → String
  | .nat => "uint64" | .int => "int64" | .str => "string" | .bool => "bool"
  | .msg n => n | .list t | .opt t => protoScalar t

def protoField (f : Field) (n : Nat) : String :=
  let pre := match f.ty with | .list _ => "repeated " | .opt _ => "optional " | _ => ""
  -- marks and placement travel as a comment: implementations carry plain values
  s!"  {pre}{protoScalar f.ty} {if f.protoName.isEmpty then f.name else f.protoName} = {if f.number != 0 then f.number else n};{f.note.replace " -- " " // "}"

/-- A label as a protobuf message name: letters, digits and _ only. -/
def protoName (s : String) : String :=
  let t := String.ofList (s.toList.map fun c => if (c.isAlphanum || c == '_') && c.toNat < 128 then c else '_')
  if (t.toList.head?.map Char.isDigit).getD true then "M" ++ t else t

/-- The first payload field of the envelope: fields 1 to 15 are the header's (selfhost.session.versions). -/
def firstPayloadField : Nat := 16

/-- Each label's payload field number in the envelope's oneof: its place in the history (labels in
order of first appearance across the versions), then the labels the history lacks, from
`firstPayloadField`. One definition, so a role's view and the proto file cannot disagree. -/
def payloadNumbers (labels : List String) (history : List String := []) : List (String × Nat) :=
  let order := if history.isEmpty then labels.eraseDups else history ++ labels.eraseDups.filter (fun l => !history.contains l)
  order.zipIdx.map fun (l, i) => (l, i + firstPayloadField)

/-- The messages as a proto3 file. `history` is every label of every version of the protocol in
order of first appearance (selfhost.session.versions): a label's payload field is its place there,
so it keeps its number in every version, and a label the newest version dropped is reserved. -/
def proto (env : Env) (labels : List String) (package : String) (history : List String := [])
    (media : List (String × String) := []) : Except String String := do
  let ms ← complete env labels
  let names := ms.map (protoName ·.name)
  if names.eraseDups.length != names.length then throw "two labels have the same protobuf name"
  -- a message with a media type carries its bytes after its fields (selfhost.session.types)
  for m in ms do
    if (media.lookup m.name).isSome && m.fields.any (·.name == "body") then
      throw s!"{m.name} is sent as {(media.lookup m.name).getD ""}, so its bytes are its body field; rename its field body"
  let body := ms.map fun m =>
    let doc := if m.doc.isEmpty then [] else (m.doc.splitOn "\n").map ("// " ++ ·.trimAscii.toString)
    let raw := match media.lookup m.name with
      | some t => [s!"  bytes body = {m.fields.length + 1}; // the {t} bytes"]
      | none => []
    "\n".intercalate (doc ++ [s!"message {protoName m.name} \{"] ++
      (m.fields.zipIdx.map fun (f, i) => protoField f (i + 1)) ++ raw ++ ["}"])
  if names.contains "Event" then throw "a message named Event would collide with the event envelope; rename it"
  -- the envelope every event travels and is logged in (selfhost.session.envelope)
  let snake (n : String) : String := String.ofList (n.toList.zipIdx.flatMap fun (c, i) =>
    if c.isUpper then (if i == 0 then [c.toLower] else ['_', c.toLower]) else [c])
  let numbered := payloadNumbers labels history
  let oneof := (numbered.filter fun (l, _) => labels.contains l).map fun (l, k) =>
    s!"    {protoName l} {snake (protoName l)} = {k};"
  -- a dropped label's number and name stay reserved, so no later label can be misread as it
  let retired := numbered.filter fun (l, _) => !labels.contains l
  let reservedLines := retired.map fun (l, k) =>
    s!"  reserved {k}; reserved \"{snake (protoName l)}\"; // {l}, dropped by a later version"
  let envelope := "\n".intercalate ([
    "// The event envelope: every event of the protocol, as it is carried and logged. Integers travel",
    "// as decimal strings in JSON (the protobuf JSON mapping), so nanosecond timestamps stay exact.",
    "message Event {",
    "  uint64 ts = 1;        // nanoseconds; unique in its stream, and its identity",
    "  string id = 2;        // the event's name, in a log that names events",
    "  string session = 3;   // the session, or its key's value when the accept block names one",
    "  string from = 4;      // the sending actor: Role, or Role/instance",
    "  string to = 5;        // the receiving actor",
    "  string label = 6;",
    "  string cause = 7;     // the id or ts of the event this one answers",
    "  string prev = 8;      // the id or ts of the previous event the same actor sent",
    "  uint64 sent_at = 9;   // the sender's clock when it sent, ns; compared only with that clock",
    "  uint64 received_at = 10; // the receiver's clock when it received, ns",
    "  string protocol = 11; // the protocol this event belongs to",
    "  uint32 version = 12;  // its version; 0 when the protocol has none (fields 13 to 15 are kept for the header)"] ++
    reservedLines ++
    (if oneof.isEmpty then [] else ["  oneof payload {"] ++ oneof ++ ["  }"]) ++ ["}"])
  return "\n".intercalate ([ "// Generated by LeanFM from the message types of the protocol; regenerate it rather than editing.",
    "syntax = \"proto3\";", "", s!"package {package};", ""]) ++ "\n" ++ "\n\n".intercalate (body ++ [envelope]) ++ "\n"

/-- A condition as a Lean proposition about `v`, in ASCII: `v.amount <= 10000 /\ 0 < v.amount`. -/
partial def leanProp (v : String) : Where.Expr -> String
  | .lit l => l.render
  | .path x f => ".".intercalate (v :: x :: f)
  | .neg e => s!"(-{leanProp v e})"
  | .not e => s!"Not ({leanProp v e})"
  | .unit e _ => leanProp v e
  | .conv e a b => leanProp v (Where.converted e a b)
  | .bin op a b =>
    let o := match op with | "and" => "/\\" | "or" => "\\/" | "!=" => "!=" | o => o
    if op == "!=" then s!"Not ({leanProp v a} = {leanProp v b})" else s!"({leanProp v a} {o} {leanProp v b})"

/-- A condition as a Python expression over `self` (a frozen dataclass checks it in __post_init__). -/
partial def pyCond : Where.Expr -> String
  | .lit (.bool b) => if b then "True" else "False"
  | .lit l => l.render
  | .path x f => ".".intercalate ("self" :: x :: f)
  | .neg e => s!"(-{pyCond e})"
  | .not e => s!"(not {pyCond e})"
  | .unit e _ => pyCond e
  | .conv e a b => pyCond (Where.converted e a b)
  | .bin op a b =>
    let o := match op with | "=" => "==" | o => o
    s!"({pyCond a} {o} {pyCond b})"

/-- A condition as a TypeScript expression over `m`; integers are bigint, so literals carry n. -/
partial def tsCond : Where.Expr -> String
  | .lit (.num q) => if q.den == 1 then s!"{q.num}n" else Where.Value.render (.num q)
  | .lit l => l.render
  | .path x f => ".".intercalate ("m" :: x :: f)
  | .neg e => s!"(-{tsCond e})"
  | .not e => s!"(!{tsCond e})"
  | .unit e _ => tsCond e
  | .conv e a b => tsCond (Where.converted e a b)
  | .bin op a b =>
    let o := match op with | "=" => "===" | "!=" => "!==" | "and" => "&&" | "or" => "||" | o => o
    s!"({tsCond a} {o} {tsCond b})"

/-- A message's checkable constraints, parsed: (name, text, condition). -/
def Message.checks (m : Message) : List (String × String × Where.Expr) :=
  m.constraints.filterMap fun c => if c.checkable then (Where.parse c.text).toOption.map (c.name, c.text, ·) else none

/-- Whether a constraint reads the raw body's size rather than only fields. -/
def Message.onSize (m : Message) (ex : Where.Expr) : Bool :=
  !(m.fields.any (·.name == sizeName)) && ex.paths.any (·.1 == sizeName)

/-- The checks generated code makes on a value's fields: those that read the body's size are checked
on the bytes, so code built from the fields leaves them out. -/
def Message.fieldChecks (m : Message) : List (String × String × Where.Expr) :=
  m.checks.filter fun (_, _, ex) => !m.onSize ex

/-- The bounds a constraint puts on single integer fields: (field, operator, n) for each `field op n`
or `n op field`, through `and`. -/
partial def simpleBounds : Where.Expr -> List (String × String × Int)
  | .bin "and" a b => simpleBounds a ++ simpleBounds b
  | .bin op (.path x []) (.lit (.num q)) => if q.den == 1 then [(x, op, q.num)] else []
  | .bin op (.lit (.num q)) (.path x []) =>
    let flip := match op with | "<" => ">" | "<=" => ">=" | ">" => "<" | ">=" => "<=" | o => o
    if q.den == 1 then [(x, flip, q.num)] else []
  | _ => []

/-- One indexed form of a message (selfhost.session.dependent): the earlier messages it is indexed by
(none for the message's own constraints), the message's own named constraints, read through the
value, and the conjuncts that read earlier messages, rendered over a value named by the argument. -/
structure Form where
  name : String
  ctor : String
  params : List (String × String) := []
  own : List (String × Where.Expr) := []
  dep : String → List String := fun _ => []
  depText : String := ""

/-- A form as Lean: a structure whose private constructor holds the value and a proof of every bound
(one field per own constraint, by its name; `bound` for the conjuncts that read earlier messages), and
the checking constructor, which answers the typed value or a refusal naming every condition. -/
def withinLean (label : String) (f : Form) : List String :=
  let props (v : String) : List String :=
    f.own.map (fun (_, ex) => leanProp v ex) ++ (match f.dep v with | [] => [] | ds => [" /\\ ".intercalate ds])
  let fieldNames := f.own.map (·.1) ++ (if (f.dep "val").isEmpty then [] else ["bound"])
  let n := fieldNames.length
  let proofs := match n with
    | 0 => ""
    | 1 => ", h"
    | n => ", " ++ ", ".intercalate ((List.range n).map fun i =>
        if i == n - 1 then "h" ++ String.join (List.replicate (n - 1) ".2") else "h" ++ String.join (List.replicate i ".2") ++ ".1")
  let conj (v : String) := if n == 0 then "True" else " /\\ ".intercalate (props v)
  let params := " ".intercalate (f.params.map fun (y, l) => s!"({y} : {l})")
  let args := " ".intercalate (f.params.map (·.1))
  let sp (t : String) := if t.isEmpty then "" else " " ++ t
  let needs := f.own.map (fun (c, ex) => s!"{c}: {ex.render}") ++ (if f.depText.isEmpty then [] else [f.depText])
  let quote (t : String) := (t.replace "\\" "\\\\").replace "\"" "\\\""
  let what := if f.params.isEmpty then "every constraint holds"
    else if f.own.isEmpty then s!"bounds from earlier messages hold ({f.depText})"
    else s!"constraints and bounds from earlier messages hold ({f.depText})"
  ["", s!"/-- A {label} whose {what}: only {f.ctor} builds one. -/",
   s!"structure {f.name}{sp params} where", "  private mk ::", s!"  val : {label}"] ++
  (fieldNames.zip (props "val")).map (fun (fn, pr) => s!"  {fn} : {pr}") ++
  ["", s!"/-- Check a raw {label}: the typed value, or a refusal naming what it needs. -/",
   s!"def {f.ctor}{sp params} (raw : {label}) : Except String ({f.name}{sp args}) :=",
   s!"  if {if n == 0 then "_h" else "h"} : {conj "raw"} then .ok ⟨raw{proofs}⟩",
   s!"  else .error \"{label} refused: it needs {quote ("; ".intercalate needs)}\""]

/-- A message's own constraints as its form `Label.Within` (no parameters), with comments for the
constraints only Lean proves and those that read a raw body's size. The wire form (with JSON) stays
the plain structure; only a checked value can be handed on. -/
def ownLean (name : String) (m : Message) : List String :=
  let cs := m.fieldChecks.map fun (n, _, ex) => (n, ex)
  let onSize := m.checks.filter fun (_, _, ex) => m.onSize ex
  let leanOnly := m.constraints.filter (!·.checkable)
  let notes := (leanOnly.map fun c => s!"-- {name}.{c.name} : {c.text} is proved in the spec itself, by Lean") ++
    (onSize.map fun (n, t, _) => s!"-- {name}.{n} : {t} reads the body's length in bytes; check it on the bytes")
  if cs.isEmpty then (if notes.isEmpty then [] else [""] ++ notes) else
  [""] ++ notes ++ (withinLean name { name := s!"{name}.Within", ctor := s!"{name}.within", own := cs }).drop 1

def leanField (f : Field) : String := s!"  {f.name} : {f.ty.render}{f.note}"

/-- The messages as Lean structures with JSON conversions. -/
def lean (env : Env) (labels : List String) (ns : String) (extra : List String := []) : Except String String := do
  let ms ← complete env labels
  let body := ms.map fun m =>
    let name := if isAsciiIdent m.name then m.name else "«" ++ m.name ++ "»"
    let doc := if m.doc.isEmpty then [] else [s!"/-- {m.doc} -/"]
    let derive := "  deriving Repr, BEq, Lean.ToJson, Lean.FromJson"
    "\n".intercalate (doc ++ (if m.fields.isEmpty then [s!"structure {name}"] else [s!"structure {name} where"] ++ m.fields.map leanField) ++ [derive] ++ ownLean name m)
  return "\n".intercalate ([ "import Lean.Data.Json", "",
    "/-! Generated by LeanFM from the message types of the protocol; regenerate it rather than editing. -/", "", s!"namespace {ns}", "", "\n\n".intercalate body] ++ extra ++ ["", s!"end {ns}", ""])

/-- A field's JSON schema, as the protobuf JSON mapping writes it. -/
partial def Ty.schema : Ty → Lean.Json
  | .nat => Lean.Json.mkObj [("type", "integer"), ("minimum", (0 : Nat))]
  | .int => Lean.Json.mkObj [("type", "integer")]
  | .str => Lean.Json.mkObj [("type", "string")]
  | .bool => Lean.Json.mkObj [("type", "boolean")]
  | .msg n => Lean.Json.mkObj [("$ref", Lean.Json.str ("#/components/schemas/" ++ n))]
  | .list t => Lean.Json.mkObj [("type", "array"), ("items", t.schema)]
  | .opt t => t.schema

/-- A literal as JSON: a whole number, a string or true or false; nothing else is a schema value. -/
def litJson : Where.Value → Option Lean.Json
  | .num q => if q.den == 1 then some (Lean.toJson q.num) else none
  | .str s => some (Lean.Json.str s)
  | .bool b => some (Lean.Json.bool b)

/-- The values a constraint fixes for one field: `field = v` as one value, `field = a or field = b`
as several (an enum); none when it says anything else. -/
partial def equalities : Where.Expr -> Option (String × List Lean.Json)
  | .bin "=" (.path x []) (.lit v) | .bin "=" (.lit v) (.path x []) => (litJson v).map fun j => (x, [j])
  | .bin "or" a b => do
    let (x, as) ← equalities a
    let (y, bs) ← equalities b
    if x == y then some (x, as ++ bs) else none
  | _ => none

/-- A constraint split at `and` into its parts. -/
partial def conjuncts : Where.Expr -> List Where.Expr
  | .bin "and" a b => conjuncts a ++ conjuncts b
  | e => [e]

/-- The bounds a message's constraints give one field, applied to a schema: <=, <, >= and > against
a whole number as maximum, exclusiveMaximum, minimum and exclusiveMinimum, = as const, equalities
joined by or as enum (selfhost.session.wire-constraints). Constraints only Lean decides give none. -/
def Message.bound (m : Message) (name : String) (base : Lean.Json) : Lean.Json :=
  let parts := m.checks.flatMap fun (_, _, ex) => conjuncts ex
  let ranged := (parts.flatMap simpleBounds).foldl (fun (j : Lean.Json) (x, op, n) =>
      if x != name then j else match op with
      | "<=" => j.setObjVal! "maximum" (Lean.toJson n)
      | "<" => j.setObjVal! "exclusiveMaximum" (Lean.toJson n)
      | ">=" => j.setObjVal! "minimum" (Lean.toJson n)
      | ">" => j.setObjVal! "exclusiveMinimum" (Lean.toJson n)
      | _ => j) base
  parts.foldl (fun (j : Lean.Json) e => match equalities e with
      | some (x, [v]) => if x == name then j.setObjVal! "const" v else j
      | some (x, vs) => if x == name then j.setObjVal! "enum" (Lean.Json.arr vs.toArray) else j
      | none => j) ranged

/-- A field's schema with the bounds its message's constraints give it. -/
def Message.fieldSchema (m : Message) (f : Field) : Lean.Json :=
  let j := m.bound f.name f.ty.schema
  -- its unit, and whether it is a place on the scale (selfhost.session.units)
  let j := if f.unit.isEmpty then j else j.setObjVal! "x-unit" (Lean.Json.str f.unit)
  if f.point then j.setObjVal! "x-unit-point" (Lean.Json.bool true) else j

/-- A message's JSON schema: its fields, the ones that are not Option required, nothing else. -/
def Message.schema (m : Message) : Lean.Json :=
  let fieldSchema (f : Field) : Lean.Json := m.fieldSchema f
  let constraints := m.constraints.map fun c => Lean.Json.str s!"{c.name}: {c.text}"
  Lean.Json.mkObj ([("type", Lean.Json.str "object"), ("title", Lean.Json.str m.name),
    ("properties", Lean.Json.mkObj (m.fields.map fun f => (f.name, fieldSchema f))),
    ("required", Lean.Json.arr (m.fields.filterMap (fun f => match f.ty with | .opt _ => none | _ => some (Lean.Json.str f.name))).toArray),
    ("additionalProperties", Lean.Json.bool false)] ++
    (if m.doc.isEmpty then [] else [("description", Lean.Json.str m.doc)]) ++
    (if constraints.isEmpty then [] else [("x-leanfm-constraints", Lean.Json.arr constraints.toArray)]))

/-- An example of a field's JSON value, as an event logs it and conformance reads it: integers as
decimal strings (the protobuf JSON mapping's form for 64-bit integers), strings empty, a list with
one element, a nested message filled in to `fuel` levels. -/
partial def Ty.example (env : Env) (fuel : Nat) : Ty → Lean.Json
  | .nat | .int => Lean.Json.str "0"
  | .str => Lean.Json.str ""
  | .bool => Lean.Json.bool false
  | .list t => Lean.Json.arr #[Ty.example env fuel t]
  | .opt t => Ty.example env fuel t
  | .msg n => match fuel, find env n with
    | f + 1, some m => Lean.Json.mkObj (m.fields.map fun x => (x.name, Ty.example env f x.ty))
    | _, _ => Lean.Json.mkObj []

/-- An example payload of a message: every field, nested messages to four levels. -/
def Message.example (env : Env) (m : Message) : Lean.Json :=
  Lean.Json.mkObj (m.fields.map fun f => (f.name, Ty.example env 4 f.ty))

/-- The block `message Name { ... }` of a proto file, as it is written there. -/
def protoBlock (proto name : String) : Option String := Id.run do
  let lines := proto.splitOn "\n"
  let head := s!"message {protoName name} " ++ "{"
  let mut out : List String := []
  let mut inside := false
  for l in lines do
    if !inside && l.startsWith head then inside := true
    if inside then
      out := out ++ [l]
      if l == "}" then return some ("\n".intercalate out)
  return none

end LeanFM.Session.Types
