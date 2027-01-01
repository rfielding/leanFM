import LeanFM.Session.Units

/-!
# Where conditions, run (clause selfhost.session.where)

A `where` condition on a message is an expression over the message ids in scope and their fields,
such as `p.amount = q.price`. LeanFM parses it into a closed `Expr` and runs it with an interpreter
over logged payloads: there is no constructor that holds code, so protocol text from any client
cannot execute anything. A condition that cannot be decided (a missing field, a message that has not
happened, mismatched types, division by zero, text outside this language) is `unknown`, with the
reason, never silently true.

Grammar, loosest first:
  or  := and (("or" | "||" | "∨" | "\\/") and)*
  and := not (("and" | "&&" | "∧" | "/\\") not)*
  not := ("not" | "Not" | "!" | "¬") not | cmp
  cmp := sum (("=" | "==" | "!=" | "≠" | "<" | "<=" | "≤" | ">" | ">=" | "≥") sum)?
  sum := prod (("+" | "-") prod)*
  prod := unary (("*" | "/") unary)*
  unary := "-" unary | atom
  atom := number "unit"? | "conv" "(" or "," unit "," unit ")" | "string" | true | false | path | "(" or ")"
  path := ident ("." ident)*

A number's unit, `300 "s"`, is for the check before anything runs (selfhost.session.units):
`parseUnits` keeps it and `parse`, which everything that runs or generates code uses, erases it.
-/

namespace LeanFM.Session.Where

inductive Value where
  | num (q : Rat)
  | str (s : String)
  | bool (b : Bool)
  deriving BEq, Repr, Inhabited

def Value.render : Value → String
  | .num q => if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"
  | .str s => "\"" ++ s ++ "\""
  | .bool b => if b then "true" else "false"

inductive Expr where
  | lit (v : Value)
  | path (id : String) (field : List String)
  | neg (e : Expr)
  | bin (op : String) (a b : Expr)
  | not (e : Expr)
  /-- a number written with its unit, `300 "s"`; `parse` never returns one -/
  | unit (e : Expr) (u : String)
  /-- `conv(e, sec, msec)`: e, in the first unit, as a number of the second; `parse` never returns one -/
  | conv (e : Expr) (src dst : String)
  deriving Repr, Inhabited

/-! ## Tokens -/

inductive Tok where
  | num (q : Rat) | str (s : String) | ident (s : String) | sym (s : String)
  deriving BEq, Repr, Inhabited

def maxText : Nat := 200

partial def lexDigits (cs : List Char) (acc : String := "") : String × List Char :=
  match cs with
  | c :: rest => if c.isDigit then lexDigits rest (acc.push c) else (acc, cs)
  | [] => (acc, [])

partial def lexIdent (cs : List Char) (acc : String := "") : String × List Char :=
  match cs with
  | c :: rest => if c.isAlphanum || c == '_' then lexIdent rest (acc.push c) else (acc, cs)
  | [] => (acc, [])

partial def lexString (cs : List Char) (acc : String := "") : Option (String × List Char) :=
  match cs with
  | '"' :: rest => some (acc, rest)
  | c :: rest => lexString rest (acc.push c)
  | [] => none

def symbols : List String := ["/\\", "\\/", "==", "!=", "<=", ">=", "&&", "||", "≠", "≤", "≥", "∧", "∨", "¬", "=", "<", ">", "+", "-", "*", "/", "(", ")", ".", "!", ","]

/-- What a condition can say instead of calling a function (selfhost.session.where). -/
def instead : String :=
  "a condition compares message fields (p.amount), numbers, strings, true and false with = != < <= > >=, " ++
  "computes with + - * /, and joins conditions with and, or and not; conv(10, sec, msec) changes a number's unit"

/-- The refusal of a word written as a function: conditions have no functions. -/
def noFunction (shape : String) : String :=
  s!"{shape} is a function call, and where conditions have no functions; {instead}"

partial def lex (cs : List Char) (acc : Array Tok := #[]) : Except String (Array Tok) :=
  match cs with
  | [] => .ok acc
  | c :: rest =>
    if c.isWhitespace then lex rest acc
    else if c.isDigit then
      let (whole, r1) := lexDigits cs
      let (frac, r2) := match r1 with
        | '.' :: d :: r => if d.isDigit then lexDigits (d :: r) else ("", r1)
        | _ => ("", r1)
      let n := whole.toNat!
      let q : Rat := if frac.isEmpty then (n : Rat)
        else (n : Rat) + (frac.toNat! : Rat) / ((10 ^ frac.length : Nat) : Rat)
      lex r2 (acc.push (.num q))
    else if c == '"' then
      match lexString rest with
      | some (s, r) => lex r (acc.push (.str s))
      | none => .error "a string is not closed"
    else if c.isAlpha || c == '_' then
      let (w, r) := lexIdent cs
      lex r (acc.push (.ident w))
    else
      let two := String.ofList (cs.take 2)
      match symbols.find? (fun s => s == two || s == c.toString) with
      | some s => lex (cs.drop s.length) (acc.push (.sym s))
      | none => .error s!"unexpected character {c}"

/-! ## Parser -/

structure P where
  toks : Array Tok
  pos : Nat := 0

abbrev Parse := StateT P (Except String)

def peek : Parse (Option Tok) := do let s ← get; return s.toks[s.pos]?
def advance : Parse Unit := modify fun s => { s with pos := s.pos + 1 }
def isSym (t : Option Tok) (xs : List String) : Option String :=
  match t with | some (.sym s) => if xs.contains s then some s else none | _ => none
def isWord (t : Option Tok) (xs : List String) : Option String :=
  match t with | some (.ident s) => if xs.contains s then some s else none | _ => none

mutual
partial def pOr : Parse Expr := do
  let mut e ← pAnd
  repeat
    let t ← peek
    if (isWord t ["or"]).isSome || (isSym t ["||", "∨", "\\/"]).isSome then advance; e := .bin "or" e (← pAnd) else break
  return e

partial def pAnd : Parse Expr := do
  let mut e ← pNot
  repeat
    let t ← peek
    if (isWord t ["and"]).isSome || (isSym t ["&&", "∧", "/\\"]).isSome then advance; e := .bin "and" e (← pNot) else break
  return e

partial def pNot : Parse Expr := do
  let t ← peek
  if (isWord t ["not", "Not"]).isSome || (isSym t ["!", "¬"]).isSome then advance; return .not (← pNot)
  pCmp

partial def pCmp : Parse Expr := do
  let a ← pSum
  match isSym (← peek) ["=", "==", "!=", "≠", "<", "<=", "≤", ">", ">=", "≥"] with
  | some op =>
    advance
    let op := match op with | "==" => "=" | "≠" => "!=" | "≤" => "<=" | "≥" => ">=" | o => o
    return .bin op a (← pSum)
  | none => return a

partial def pSum : Parse Expr := do
  let mut e ← pProd
  repeat
    match isSym (← peek) ["+", "-"] with
    | some op => advance; e := .bin op e (← pProd)
    | none => break
  return e

partial def pProd : Parse Expr := do
  let mut e ← pUnary
  repeat
    match isSym (← peek) ["*", "/"] with
    | some op => advance; e := .bin op e (← pUnary)
    | none => break
  return e

partial def pUnary : Parse Expr := do
  if (isSym (← peek) ["-"]).isSome then advance; return .neg (← pUnary)
  pAtom

partial def pAtom : Parse Expr := do
  match ← peek with
  | some (.num q) =>
    advance
    match ← peek with
    | some (.str u) => advance; return .unit (.lit (.num q)) u
    | _ => return .lit (.num q)
  | some (.str s) => advance; return .lit (.str s)
  | some (.ident "true") => advance; return .lit (.bool true)
  | some (.ident "false") => advance; return .lit (.bool false)
  | some (.ident "conv") =>
    advance
    if (isSym (← peek) ["("]).isNone then throw "conv is written conv(10, sec, msec): a number, the unit it is in, and the unit to give it in"
    advance
    let e ← pSum
    let comma : Parse Unit := do
      if (isSym (← peek) [","]).isNone then throw "conv takes a number and two units, as in conv(10, sec, msec)"
      advance
    let name : Parse String := do
      match ← peek with
      | some (.str u) | some (.ident u) => advance; return u
      | _ => throw "conv's units are names or strings, as in conv(10, sec, msec) or conv(p.price, \"g/s\", \"mg/s\")"
    comma
    let a ← name
    comma
    let b ← name
    if (isSym (← peek) [")"]).isNone then throw "conv takes a number and two units, and its ( is not closed after them"
    advance
    match Units.factorOf a b with
    | .ok _ => return .conv e a b
    | .error why => throw why
  | some (.ident x) =>
    advance
    let mut field : List String := []
    repeat
      if (isSym (← peek) ["."]).isSome then
        advance
        match ← peek with
        | some (.ident f) => advance; field := field ++ [f]
        | _ => throw s!"a field name must follow {x}."
      else break
    let name := ".".intercalate (x :: field)
    -- a word written as a function, max(a, b) or abs x: say there are none, and what there is
    match ← peek with
    | some (.sym "(") => throw (noFunction s!"{name}(...)")
    | some (.ident y) =>
      if field.isEmpty && !["and", "or", "not", "Not"].contains y then
        -- the argument as written: y and its fields, y.f.g
        let toks := (← get).toks
        let rec arg (i : Nat) (acc : String) (fuel : Nat) : String := match fuel, toks[i]?, toks[i + 1]? with
          | f + 1, some (.sym "."), some (.ident g) => arg (i + 2) (acc ++ "." ++ g) f
          | _, _, _ => acc
        throw (noFunction s!"{name} {arg ((← get).pos + 1) y 16}")
      else pure ()
    | some (.num _) | some (.str _) => if field.isEmpty then throw (noFunction s!"{name} followed by a value") else pure ()
    | _ => pure ()
    return .path x field
  | some (.sym "(") =>
    advance
    let e ← pOr
    if (isSym (← peek) [")"]).isNone then throw "a ( is not closed"
    advance
    return e
  | some (.sym ",") => throw s!"a comma separates nothing in a condition: there are no functions or lists; {instead}"
  | some t => throw s!"unexpected {repr t}"
  | none => throw "the condition ends too early"
end

/-- A conversion as it runs: a multiplication by a whole number. -/
def converted (e : Expr) (a b : String) : Expr :=
  match Units.factorOf a b with
  | .ok 1 | .error _ => e
  | .ok k => .bin "*" e (.lit (.num k))

/-- The condition without its units, as it runs. -/
def Expr.erase : Expr → Expr
  | .lit v => .lit v
  | .path x f => .path x f
  | .neg e => .neg e.erase
  | .not e => .not e.erase
  | .unit e _ => e.erase
  | .conv e a b => converted e.erase a b
  | .bin op a b => .bin op a.erase b.erase

/-- Parse a condition's text, keeping the units of its numbers. Text outside the language is an error
naming why. -/
def parseUnits (text : String) : Except String Expr := do
  if text.length > maxText then throw s!"a condition is over {maxText} characters"
  let toks ← lex text.toList
  let (e, s) ← pOr.run { toks }
  if s.pos != toks.size then
    match toks[s.pos]? with
    | some (.sym ",") => throw s!"a comma separates nothing in a condition: there are no functions or lists; {instead}"
    | _ => throw s!"unexpected text after the condition"
  return e

/-- Parse a condition's text as it runs: numbers without their units. -/
def parse (text : String) : Except String Expr := (parseUnits text).map Expr.erase

/-- Every (message id, field path) a condition reads. -/
def Expr.paths : Expr → List (String × String)
  | .lit _ => []
  | .path x f => [(x, ".".intercalate f)]
  | .neg e | .not e | .unit e _ | .conv e _ _ => e.paths
  | .bin _ a b => a.paths ++ b.paths

/-- The condition as text that parses back to it: operands that are themselves operations are
parenthesized. -/
partial def Expr.render : Expr → String
  | .lit v => v.render
  | .path x f => ".".intercalate (x :: f)
  | .neg e => "-" ++ sub e
  | .not e => "not " ++ sub e
  | .unit e u => s!"{e.render} \"{u}\""
  | .conv e a b => s!"conv({e.render}, \"{a}\", \"{b}\")"
  | .bin op a b => s!"{sub a} {op} {sub b}"
where
  sub : Expr → String
    | e@(.lit _) | e@(.path ..) | e@(.unit ..) | e@(.conv ..) => e.render
    | e => "(" ++ e.render ++ ")"

/-- The condition with its message ids renamed (copies of a bounded loop rename their ids). -/
def Expr.mapIds (r : String → String) : Expr → Expr
  | .lit v => .lit v
  | .path x f => .path (r x) f
  | .neg e => .neg (e.mapIds r)
  | .not e => .not (e.mapIds r)
  | .unit e u => .unit (e.mapIds r) u
  | .conv e a b => .conv (e.mapIds r) a b
  | .bin op a b => .bin op (a.mapIds r) (b.mapIds r)

/-! ## Interpreter -/

inductive Verdict where
  | yes | no | unknown (why : String)
  deriving BEq, Repr, Inhabited

/-- Fields of a message id in scope, as dotted keys; `none` when that message has not happened. -/
abbrev Lookup := String → Option (List (String × Value))

/-- A value, or why there is none; with the (path, value) pairs read on the way, for reports. -/
partial def value (look : Lookup) : Expr → Except String Value
  | .lit v => .ok v
  | .path x f =>
    match look x with
    | none => .error s!"{x} has not happened in this session"
    | some fs =>
      let key := ".".intercalate f
      match fs.lookup key with
      | some v => .ok v
      | none => .error s!"{x}.{key} is not in the log"
  | .neg e => do
    match ← value look e with
    | .num q => return .num (-q)
    | _ => throw s!"- needs a number"
  | .not e => do
    match ← value look e with
    | .bool b => return .bool (!b)
    | _ => throw "not needs true or false"
  | .unit e _ => value look e
  | .conv e a b => value look (converted e a b)
  | .bin op a b => do
    let va ← value look a
    -- and/or decide on the left when they can, so a false guard is not hidden by a missing field
    if op == "and" && va == .bool false then return .bool false
    if op == "or" && va == .bool true then return .bool true
    let vb ← value look b
    match op, va, vb with
    | "and", .bool x, .bool y => return .bool (x && y)
    | "or", .bool x, .bool y => return .bool (x || y)
    | "+", .num x, .num y => return .num (x + y)
    | "-", .num x, .num y => return .num (x - y)
    | "*", .num x, .num y => return .num (x * y)
    | "/", .num x, .num y => if y == 0 then throw "division by zero" else return .num (x / y)
    | "=", x, y => if sameType x y then return .bool (x == y) else throw s!"{x.render} and {y.render} are different types"
    | "!=", x, y => if sameType x y then return .bool (x != y) else throw s!"{x.render} and {y.render} are different types"
    | "<", .num x, .num y => return .bool (x < y)
    | "<=", .num x, .num y => return .bool (x ≤ y)
    | ">", .num x, .num y => return .bool (x > y)
    | ">=", .num x, .num y => return .bool (x ≥ y)
    | "<", .str x, .str y => return .bool (x < y)
    | "<=", .str x, .str y => return .bool (x == y || x < y)
    | ">", .str x, .str y => return .bool (y < x)
    | ">=", .str x, .str y => return .bool (x == y || y < x)
    | o, x, y => throw s!"{o} does not apply to {x.render} and {y.render}"
where
  sameType : Value → Value → Bool
    | .num _, .num _ | .str _, .str _ | .bool _, .bool _ => true
    | _, _ => false

/-- Run a condition's text against the session's logged fields. -/
def run (text : String) (look : Lookup) : Verdict :=
  match parse text with
  | .error e => .unknown s!"not in the condition language ({e})"
  | .ok e => match value look e with
    | .ok (.bool true) => .yes
    | .ok (.bool false) => .no
    | .ok v => .unknown s!"the condition gives {v.render}, not true or false"
    | .error why => .unknown why

/-- The values a condition read, for the report when it is false: `p.amount = 12, q.price = 10`. -/
def readings (text : String) (look : Lookup) : String :=
  match parse text with
  | .error _ => ""
  | .ok e => ", ".intercalate (e.paths.eraseDups.filterMap fun (x, f) =>
      (look x).bind (fun fs => fs.lookup f) |>.map fun v => s!"{x}.{f} = {v.render}")

end LeanFM.Session.Where
