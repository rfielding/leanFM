import Lean.Data.Json
import LeanFM.CallLimits
import LeanFM.Drawing.Chart

/-! # reduce_run: descriptive numbers and charts from a run
(clause selfhost.mcp.logic.reduce; decision logic-reduce; hazards reduce.*)

A chart's reducer is a small program that runs, not a sentence. The language is a sandboxed Lisp:
`define` names values and functions, numbers are exact rationals, and names resolve only to a fixed
primitive list, the program's defines and parameters. It has no IO, no clock, no randomness and no
way to turn a string into code, so the same program over the same run gives the same answer.

Requirements this module is held to:
* positive (AG): every output is the value of its form over the run; every chart carries its data,
  title and units; the answer says how many ticks it used.
* negative (never): a name outside the list; a division by zero answered as a number; a program past
  its tick budget, its depth bound or the bit bound on numbers; a chart over maxPoints drawn whole. -/

namespace LeanFM.Reduce
open Lean

def maxDepth : Nat := 10000
def maxBits : Nat := 4096
def maxPoints : Nat := 2000
def defaultTicks : Nat := 1000000

/-- The tick budget: LEANFM_REDUCE_TICKS at startup, else `defaultTicks`. No call raises it. -/
initialize tickBudget : IO.Ref Nat ← IO.mkRef defaultTicks

def parseTicks (raw : Option String) : Except String Nat :=
  match raw with
  | none => .ok defaultTicks
  | some r => match r.trimAscii.toString.toNat? with
    | some n => if n ≥ 1 then .ok n else .error "LEANFM_REDUCE_TICKS must be a whole number of at least 1"
    | none => .error "LEANFM_REDUCE_TICKS must be a whole number of at least 1 (reduce_run's tick budget)"

/-- Read LEANFM_REDUCE_TICKS once at startup; a malformed value stops startup. -/
def configureFromEnv : IO Unit := do
  match parseTicks (← IO.getEnv "LEANFM_REDUCE_TICKS") with
  | .ok n => tickBudget.set n
  | .error e => throw (IO.userError e)

/-! ## Reading -/

inductive Sx where
  | atom (s : String)
  | str (s : String)
  | list (xs : List Sx)
  deriving Repr, Inhabited, BEq

partial def Sx.text : Sx → String
  | .atom s => s
  | .str s => "\"" ++ s ++ "\""
  | .list xs => "(" ++ " ".intercalate (xs.map Sx.text) ++ ")"

inductive Tok | lp | rp | atom (s : String) | str (s : String)
  deriving Repr, BEq

def tokenize (s : String) : Except String (List Tok) := do
  let mut out : Array Tok := #[]
  let mut cs := s.toList
  let mut fuel := cs.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match cs with
    | [] => break
    | c :: rest =>
      if c == '(' then out := out.push .lp; cs := rest
      else if c == ')' then out := out.push .rp; cs := rest
      else if c.isWhitespace then cs := rest
      else if c == ';' then cs := rest.dropWhile (· != '\n')
      else if c == '"' then
        let mut acc : Array Char := #[]
        let mut r := rest
        let mut closed := false
        let mut f2 := r.length + 1
        while f2 > 0 do
          f2 := f2 - 1
          match r with
          | [] => break
          | '"' :: r' => closed := true; r := r'; break
          | '\\' :: x :: r' => acc := acc.push x; r := r'
          | x :: r' => acc := acc.push x; r := r'
        unless closed do throw "a string is not closed with \""
        out := out.push (.str (String.ofList acc.toList)); cs := r
      else
        let word := cs.takeWhile fun x => !(x.isWhitespace || x == '(' || x == ')' || x == '"' || x == ';')
        out := out.push (.atom (String.ofList word)); cs := cs.drop word.length
  return out.toList

partial def parseOne : List Tok → Except String (Sx × List Tok)
  | [] => .error "the program ends before a form is complete"
  | .rp :: _ => .error "a ) closes nothing"
  | .atom s :: r => .ok (.atom s, r)
  | .str s :: r => .ok (.str s, r)
  | .lp :: r => do
    let mut acc : Array Sx := #[]
    let mut rest := r
    repeat
      match rest with
      | .rp :: r' => return (.list acc.toList, r')
      | [] => throw "a ( is not closed"
      | _ =>
        let (x, r') ← parseOne rest
        acc := acc.push x
        rest := r'
    throw "a ( is not closed"

def read (s : String) : Except String (List Sx) := do
  let mut toks ← tokenize s
  let mut out : Array Sx := #[]
  let mut fuel := toks.length + 1
  while !toks.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let (x, r) ← parseOne toks
    out := out.push x
    toks := r
  return out.toList

/-- A number written as an integer, a decimal (0.25) or a fraction (1/20), exactly. -/
def parseNum (s : String) : Option Rat :=
  let neg := s.startsWith "-"
  let body := if neg then (s.drop 1).toString else s
  let sign : Rat := if neg then -1 else 1
  if body.isEmpty || !(body.front.isDigit) then none else
  match body.splitOn "/" with
  | [a, b] => match a.toNat?, b.toNat? with
    | some x, some y => if y == 0 then none else some (sign * (x : Rat) / (y : Rat))
    | _, _ => none
  | [a] => match a.splitOn "." with
    | [w] => w.toNat?.map fun n => sign * (n : Rat)
    | [w, f] => match w.toNat?, f.toNat? with
      | some x, some y => some (sign * ((x : Rat) + (y : Rat) / ((10 ^ f.length : Nat) : Rat)))
      | _, _ => none
    | _ => none
  | _ => none

/-! ## Values -/

inductive Value where
  | num (q : Rat)
  | str (s : String)
  | bool (b : Bool)
  | list (xs : List Value)
  | event (i : Nat)
  | closure (params : List String) (body : Sx) (scope : List (String × Value))
  | prim (name : String)
  | chart (spec : Json)
  deriving Inhabited

/-- One event of the run. -/
structure Ev where
  id : String
  label : String
  time : Rat
  fields : List (String × Value)
  cause : Option Nat
  /-- the session its event line names, or the empty string -/
  session : String := ""
  /-- the calls open when its call started (selfhost.mcp.logic.usl), set by withLoads -/
  load : Nat := 0
  deriving Inhabited

def ratText (q : Rat) : String := if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"
def ratFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

def jsonRat (n : JsonNumber) : Rat := (n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat)

partial def ofJson : Json → Value
  | .num n => .num (jsonRat n)
  | .str s => .str s
  | .bool b => .bool b
  | .arr a => .list (a.toList.map ofJson)
  | .null => .list []
  | j => .str j.compress

def primitives : List String :=
  ["+", "-", "*", "/", "=", "<", "<=", ">", ">=", "not", "zero?", "list", "cons", "first", "rest", "empty?",
   "length", "append", "map", "filter", "fold", "sum", "count", "min", "max", "countBy", "sumBy", "field",
   "has?", "label", "time", "cause", "caused?", "session", "inFlight", "uslFit", "uslAt", "events", "pie", "xy", "histogram", "scatter", "stacked", "gantt", "usl"]

def special : List String := ["define", "lambda", "if", "let", "and", "or"]

/-- Each chart primitive with the form it takes, as the tool's description shows it; every chart
primitive is here and nothing else (ReduceTests checks it), so the description cannot drift. -/
def chartForms : List (String × String) :=
  [("pie", "(pie title unit pairs)"), ("xy", "(xy title xunit yunit points)"),
   ("histogram", "(histogram title unit width values)"), ("scatter", "(scatter title xunit yunit points)"),
   ("stacked", "(stacked title xunit yunit series), each series (name points) over the same x values"),
   ("gantt", "(gantt title unit bars), each bar (group label start end)"),
   ("usl", "(usl title xunit yunit points), (load throughput) points with the fitted scalability curve")]

/-- reduce_run's description for MCP clients, its names taken from `primitives` and `chartForms`. -/
def description : String :=
  let plain := primitives.filter fun n => !chartForms.any (·.1 == n)
  s!"Compute descriptive numbers and charts ({", ".intercalate (chartForms.map (·.1))}) from one recorded run with a small sandboxed Lisp, so a chart's reducer is a program that runs. " ++
  "(define name expr) and (define (f x ...) body) name things; lambda, if, let, and, or; numbers are exact rationals (1/3 stays 1/3, 0.25 is 1/4, and a zero is found exactly). " ++
  s!"Names: {" ".intercalate plain}, and the charts {", ".intercalate (chartForms.map (·.2))}. " ++
  "(events) is the run in order, (events \"Pay\") the Pay events; (field e \"amount\"), (time e) in seconds, (cause e) the event e answers, (caused? e) whether it names one, (session e) its session, (inFlight e) the calls open when its call started. " ++
  "(uslFit points) fits the Universal Scalability Law to (load throughput) points, answering (lambda sigma kappa peak), peak false when kappa is 0; (uslAt fit n) is the fitted throughput at load n. " ++
  "A field an event line writes as a decimal integer string is read as that number. Every top-level form that is not a define is an output. Pure: no files, clock, network or eval. " ++
  "A division by zero, a name outside the list, a program past its tick budget (set by the operator, not the call), 10000 nested calls or a number over 4096 bits is refused, naming it. " ++
  "Example: (define (amount e) (field e \"amount\")) (pie \"money\" \"$\" (sumBy label amount (events \"Pay\")))"

/-! ## Names

A program's names are checked before it runs (unbound), and resolved while it runs (resolve); both
are total, and LeanFM/ReduceProofs.lean proves what they let through. -/

/-- A name the check accepts where `bound` are the names in scope. -/
def allowed (defs bound : List String) (a : String) : Bool :=
  (parseNum a).isSome || a == "true" || a == "false" || bound.contains a || defs.contains a || primitives.contains a

def paramNames (ps : List Sx) : List String := ps.filterMap fun | .atom p => some p | _ => none

mutual
/-- The first name a form uses that is not a number, true or false, bound, a define, a primitive or
a special form, checked over the whole program before anything runs, so a name outside the list never
reaches evaluation (decision logic-reduce). -/
def unbound (defs bound : List String) : Sx → Option String
  | .str _ => none
  | .atom a => if allowed defs bound a then none else some a
  | .list [.atom "lambda", .list ps, body] => unbound defs (paramNames ps ++ bound) body
  | .list [.atom "let", .list binds, body] => unboundLet defs bound binds body
  | .list (.atom s :: rest) =>
    if special.contains s || allowed defs bound s then unboundAll defs bound rest else some s
  | .list xs => unboundAll defs bound xs
termination_by x => sizeOf x
def unboundAll (defs bound : List String) : List Sx → Option String
  | [] => none
  | x :: xs => (unbound defs bound x).orElse fun _ => unboundAll defs bound xs
termination_by xs => sizeOf xs
/-- A let's bindings in order, each name in scope for the ones after it and the body; a binding that
is not (name expr) is checked as a form. -/
def unboundLet (defs bound : List String) : List Sx → Sx → Option String
  | [], body => unbound defs bound body
  | .list [.atom n, e] :: bs, body => (unbound defs bound e).orElse fun _ => unboundLet defs (n :: bound) bs body
  | b :: bs, body => (unbound defs bound b).orElse fun _ => unboundLet defs bound bs body
termination_by bs body => sizeOf bs + sizeOf body
end

/-- What a name means while the program runs: a number, true or false, a local, a define, or a
primitive, and nothing else. -/
def resolve (scope : List (String × Value)) (globals : Std.HashMap String Value) (a : String) : Option Value :=
  match parseNum a with
  | some q => some (.num q)
  | none =>
    if a == "true" then some (.bool true)
    else if a == "false" then some (.bool false)
    else match scope.lookup a with
      | some v => some v
      | none => match globals.get? a with
        | some v => some v
        | none => if primitives.contains a then some (.prim a) else none

/-! ## Evaluation -/

structure St where
  ticks : Nat := 0
  budget : Nat
  globals : Std.HashMap String Value := {}

abbrev M := ExceptT String (StateM St)

def tick (k : Nat := 1) : M Unit := do
  let s ← get
  if s.ticks + k > s.budget then
    throw s!"the program ran past its tick budget of {s.budget} steps; it may loop or recurse without end (the operator can raise the budget with LEANFM_REDUCE_TICKS)"
  set { s with ticks := s.ticks + k }

def bitsOk (q : Rat) : Bool := q.num.natAbs.log2 < maxBits && q.den.log2 < maxBits

def numV (q : Rat) (what : String) : M Value :=
  if bitsOk q then pure (.num q)
  else throw s!"{what} gives a number over {maxBits} bits; a reducer never needs one so large"

def typeName : Value → String
  | .num _ => "a number" | .str _ => "a string" | .bool _ => "a boolean" | .list _ => "a list"
  | .event _ => "an event" | .closure .. | .prim _ => "a function" | .chart _ => "a chart"

def asNum (what : String) : Value → M Rat
  | .num q => pure q
  | v => throw s!"{what} needs a number, not {typeName v}"
def asList (what : String) : Value → M (List Value)
  | .list xs => pure xs
  | v => throw s!"{what} needs a list, not {typeName v}"
def asStr (what : String) : Value → M String
  | .str s => pure s
  | v => throw s!"{what} needs a string, not {typeName v}"
def asBool (what : String) : Value → M Bool
  | .bool b => pure b
  | v => throw s!"{what} needs true or false, not {typeName v}"

partial def valueEq : Value → Value → Bool
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .bool a, .bool b => a == b
  | .event a, .event b => a == b
  | .list a, .list b => a.length == b.length && (a.zip b).all fun (x, y) => valueEq x y
  | _, _ => false

partial def keyText : Value → String
  | .num q => ratText q
  | .str s => s
  | .bool b => toString b
  | .event i => s!"event {i}"
  | .list xs => "(" ++ " ".intercalate (xs.map keyText) ++ ")"
  | _ => "?"

/-- Points of a chart, cut at maxPoints. -/
def cutPoints (xs : List Json) : Json × Nat :=
  if xs.length > maxPoints then (Json.arr (xs.take maxPoints).toArray, xs.length - maxPoints) else (Json.arr xs.toArray, 0)

def numJson (q : Rat) : Json := Json.mkObj [("exact", Json.str (ratText q)), ("value", toJson (ratFloat q))]

/-! ## Throughput by load (clause selfhost.mcp.logic.usl) -/

/-- The fitted Universal Scalability Law throughput at load n. -/
def uslAt (lam sigma kappa n : Rat) : Rat :=
  let d := 1 + sigma * (n - 1) + kappa * n * (n - 1)
  if d == 0 then 0 else lam * n / d

/-- The whole load where the fitted curve is highest: none without crosstalk (κ = 0), 1 when σ ≥ 1,
else the better of ⌊√((1-σ)/κ)⌋ and the load after it, the lower on a tie. -/
def uslPeak (lam sigma kappa : Rat) : Option Nat :=
  if kappa ≤ 0 then none
  else if sigma ≥ 1 then some 1
  else
    let k := Nat.sqrt ((1 - sigma) / kappa).floor.toNat
    let a := max 1 k
    let b := a + 1
    some (if uslAt lam sigma kappa b > uslAt lam sigma kappa a then b else a)

/-- λ, σ, κ from (load, throughput) points: λ the mean throughput at load 1, σ and κ the least-squares
fit, neither below zero, of Nλ/X - 1 = σ(N-1) + κN(N-1) over the other points. -/
def uslFitOf (pts : List (Rat × Rat)) : Except String (Rat × Rat × Rat) := do
  for (n, x) in pts do
    if n < 1 then throw s!"a load must be at least 1, not {ratText n} (point {ratText n} {ratText x})"
    if x ≤ 0 then throw s!"a throughput must be above 0, not {ratText x} (point {ratText n} {ratText x})"
  let ones := pts.filter (·.1 == 1)
  if ones.isEmpty then throw "the fit needs a point at load 1 (lambda, the throughput of one call alone)"
  let lam := (ones.foldl (fun a p => a + p.2) 0) / (ones.length : Rat)
  let rest := pts.filter (·.1 != 1)
  if (rest.map (·.1)).eraseDups.length < 2 then
    throw "the fit needs points at two different loads above 1, to tell contention (sigma) from crosstalk (kappa)"
  let rows := rest.map fun (n, x) => (n - 1, n * (n - 1), n * lam / x - 1)
  let sum := fun (f : Rat × Rat × Rat → Rat) => rows.foldl (fun acc r => acc + f r) 0
  let saa := sum fun (a, _, _) => a * a
  let sab := sum fun (a, b, _) => a * b
  let sbb := sum fun (_, b, _) => b * b
  let say := sum fun (a, _, y) => a * y
  let sby := sum fun (_, b, y) => b * y
  let det := saa * sbb - sab * sab
  let resid := fun (sg kp : Rat) => sum fun (a, b, y) => (y - sg * a - kp * b) * (y - sg * a - kp * b)
  let sigma := (say * sbb - sab * sby) / det
  let kappa := (saa * sby - sab * say) / det
  if sigma ≥ 0 && kappa ≥ 0 then return (lam, sigma, kappa)
  let c1 : Rat × Rat := (max 0 (say / saa), 0)
  let c2 : Rat × Rat := (0, max 0 (sby / sbb))
  let (sg, kp) := if resid c2.1 c2.2 < resid c1.1 c1.2 then c2 else c1
  return (lam, sg, kp)

/-- The values in `xs` at or below `t`, `xs` sorted: one binary search. -/
def countLe (xs : Array Rat) (t : Rat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := xs.size
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if xs[mid]! ≤ t then lo := mid + 1 else hi := mid
  return lo


mutual
partial def eval (run : Array Ev) (scope : List (String × Value)) (d : Nat) (x : Sx) : M Value := do
  tick
  if d > maxDepth then
    throw s!"the program nests calls more than {maxDepth} deep, which could exhaust the server's stack; recurse over a shorter list or use fold"
  match x with
  | .str s => pure (.str s)
  | .atom a =>
    match resolve scope (← get).globals a with
    | some v => return v
    | none => throw s!"{a} is not defined here"
  | .list [] => pure (.list [])
  | .list (.atom "if" :: rest) =>
    match rest with
    | [c, t, e] => if ← asBool s!"the test of {x.text}" (← eval run scope d c) then eval run scope d t else eval run scope d e
    | _ => throw s!"if takes a test, a then and an else: {x.text}"
  | .list (.atom "and" :: rest) =>
    for r in rest do
      unless ← asBool s!"and in {x.text}" (← eval run scope d r) do return .bool false
    return .bool true
  | .list (.atom "or" :: rest) =>
    for r in rest do
      if ← asBool s!"or in {x.text}" (← eval run scope d r) then return .bool true
    return .bool false
  | .list [.atom "lambda", .list ps, body] =>
    let names ← ps.mapM fun | .atom p => pure p | p => throw s!"a parameter is a name, not {p.text}"
    return .closure names body scope
  | .list [.atom "let", .list binds, body] =>
    let mut sc := scope
    for b in binds do
      match b with
      | .list [.atom n, e] => sc := (n, ← eval run sc d e) :: sc
      | _ => throw s!"let binds (name expr) pairs: {b.text}"
    eval run sc d body
  | .list (.atom "define" :: _) => throw s!"define is a top-level form: {x.text}"
  | .list (f :: args) =>
    let fv ← eval run scope d f
    let avs ← args.mapM (eval run scope d)
    apply run fv avs (d + 1) x

partial def apply (run : Array Ev) (f : Value) (args : List Value) (d : Nat) (at_ : Sx) : M Value := do
  match f with
  | .closure ps body sc =>
    if ps.length != args.length then
      throw s!"{at_.text} gives {args.length} arguments to a function of {ps.length}"
    eval run (ps.zip args ++ sc) d body
  | .prim p => prim run p args d at_
  | v => throw s!"{at_.text}: {typeName v} is not a function"

partial def prim (run : Array Ev) (p : String) (args : List Value) (d : Nat) (at_ : Sx) : M Value := do
  let w := at_.text
  let nums := fun (xs : List Value) => xs.mapM (asNum w)
  let evOf (v : Value) : M Ev := match v with
    | .event i => pure run[i]!
    | v => throw s!"{w} needs an event, not {typeName v}"
  let uslPoints (ps : Value) : M (List (Rat × Rat)) := do
    (← asList w ps).mapM fun pr => do match pr with
      | .list [x, y] => pure (← asNum w x, ← asNum w y)
      | v => throw s!"{w}: a scalability fit takes (load throughput) points, not {typeName v}"
  let uslFitPts (ps : Value) : M (Rat × Rat × Rat) := do
    let pts ← uslPoints ps
    tick pts.length
    match uslFitOf pts with
    | .ok r => pure r
    | .error e => throw s!"{w}: {e}"
  match p, args with
  | "+", xs => do numV ((← nums xs).foldl (· + ·) 0) w
  | "*", xs => do numV ((← nums xs).foldl (· * ·) 1) w
  | "-", [a] => do numV (-(← asNum w a)) w
  | "-", a :: bs => do numV ((← nums bs).foldl (· - ·) (← asNum w a)) w
  | "/", [a, b] => do
    let y ← asNum w b
    if y == 0 then throw s!"{w} divides by zero; test the divisor with zero? first"
    numV ((← asNum w a) / y) w
  | "=", [a, b] => pure (.bool (valueEq a b))
  | "<", [a, b] => do pure (.bool ((← asNum w a) < (← asNum w b)))
  | "<=", [a, b] => do pure (.bool ((← asNum w a) ≤ (← asNum w b)))
  | ">", [a, b] => do pure (.bool ((← asNum w a) > (← asNum w b)))
  | ">=", [a, b] => do pure (.bool ((← asNum w a) ≥ (← asNum w b)))
  | "not", [a] => do pure (.bool !(← asBool w a))
  | "zero?", [a] => do pure (.bool ((← asNum w a) == 0))
  | "list", xs => do tick xs.length; pure (.list xs)
  | "cons", [a, b] => do pure (.list (a :: (← asList w b)))
  | "first", [a] => do match ← asList w a with
    | x :: _ => pure x | [] => throw s!"{w}: first of an empty list"
  | "rest", [a] => do match ← asList w a with
    | _ :: xs => pure (.list xs) | [] => throw s!"{w}: rest of an empty list"
  | "empty?", [a] => do pure (.bool (← asList w a).isEmpty)
  | "length", [a] => do pure (.num (← asList w a).length)
  | "count", [a] => do pure (.num (← asList w a).length)
  | "append", [a, b] => do
    let xs ← asList w a; let ys ← asList w b
    tick xs.length; pure (.list (xs ++ ys))
  | "map", [f, xs] => do pure (.list (← (← asList w xs).mapM fun x => apply run f [x] d at_))
  | "filter", [f, xs] => do
    pure (.list (← (← asList w xs).filterM fun x => do asBool w (← apply run f [x] d at_)))
  | "fold", [f, init, xs] => do (← asList w xs).foldlM (fun acc x => apply run f [acc, x] d at_) init
  | "sum", [xs] => do
    let qs ← nums (← asList w xs); tick qs.length; numV (qs.foldl (· + ·) 0) w
  | "min", [xs] => do match ← nums (← asList w xs) with
    | q :: qs => tick qs.length; pure (.num (qs.foldl min q)) | [] => throw s!"{w}: min of an empty list"
  | "max", [xs] => do match ← nums (← asList w xs) with
    | q :: qs => tick qs.length; pure (.num (qs.foldl max q)) | [] => throw s!"{w}: max of an empty list"
  | "countBy", [f, xs] => do
    let mut acc : Array (Value × Nat) := #[]
    for x in ← asList w xs do
      let k ← apply run f [x] d at_
      tick acc.size
      match acc.findIdx? (fun (k', _) => valueEq k k') with
      | some i => acc := acc.modify i fun (k', n) => (k', n + 1)
      | none => acc := acc.push (k, 1)
    pure (.list (acc.toList.map fun (k, n) => .list [k, .num n]))
  | "sumBy", [f, g, xs] => do
    let mut acc : Array (Value × Rat) := #[]
    for x in ← asList w xs do
      let k ← apply run f [x] d at_
      let v ← asNum w (← apply run g [x] d at_)
      tick acc.size
      match acc.findIdx? (fun (k', _) => valueEq k k') with
      | some i => acc := acc.modify i fun (k', n) => (k', n + v)
      | none => acc := acc.push (k, v)
    pure (.list (← acc.toList.mapM fun (k, n) => do pure (.list [k, ← numV n w])))
  | "field", [e, n] => do
    let ev ← evOf e; let name ← asStr w n
    match ev.fields.lookup name with
    | some v => pure v
    | none => throw s!"{w}: event {ev.id} ({ev.label}) has no field {name}; test with has? first"
  | "has?", [e, n] => do pure (.bool ((← evOf e).fields.lookup (← asStr w n)).isSome)
  | "label", [e] => do pure (.str (← evOf e).label)
  | "session", [e] => do pure (.str (← evOf e).session)
  | "caused?", [e] => do pure (.bool (← evOf e).cause.isSome)
  | "time", [e] => do pure (.num (← evOf e).time)
  | "inFlight", [e] => do pure (.num ((← evOf e).load : Rat))
  | "uslFit", [ps] => do
    let (lam, sg, kp) ← uslFitPts ps
    pure (.list [← numV lam w, ← numV sg w, ← numV kp w, match uslPeak lam sg kp with | some k => .num (k : Rat) | none => .bool false])
  | "uslAt", [f, n] => do match ← asList w f with
    | lam :: sg :: kp :: _ => numV (uslAt (← asNum w lam) (← asNum w sg) (← asNum w kp) (← asNum w n)) w
    | _ => throw s!"{w}: uslAt takes the list uslFit answers, (lambda sigma kappa peak)"
  | "usl", [t, xu, yu, ps] => do
    let pts ← uslPoints ps
    let (lam, sg, kp) ← uslFitPts ps
    let peak := uslPeak lam sg kp
    let top := max (pts.foldl (fun m p => max m p.1.ceil.toNat) 1) (2 * peak.getD 0)
    tick top
    let curve ← (List.range top).mapM fun i => do
      let n : Rat := (i + 1 : Nat)
      pure (Json.mkObj [("x", numJson n), ("y", numJson (← asNum w (← numV (uslAt lam sg kp n) w)))])
    let (cdata, ccut) := cutPoints curve
    let (data, cut) := cutPoints (pts.map fun (x, y) => Json.mkObj [("x", numJson x), ("y", numJson y)])
    pure (.chart (Json.mkObj [("kind", "usl"), ("title", Json.str (← asStr w t)), ("xunit", Json.str (← asStr w xu)),
      ("yunit", Json.str (← asStr w yu)), ("data", data), ("cut", cut), ("curve", cdata), ("curveCut", ccut),
      ("lambda", numJson lam), ("sigma", numJson sg), ("kappa", numJson kp),
      ("peak", match peak with | some k => toJson k | none => Json.bool false),
      ("peakBeyondData", Json.bool (match peak with | some k => (k : Rat) > pts.foldl (fun m p => max m p.1) 0 | none => false))]))
  | "cause", [e] => do
    let ev ← evOf e
    match ev.cause with
    | some i => pure (.event i)
    | none => throw s!"{w}: event {ev.id} ({ev.label}) names no cause"
  | "events", [] => do tick run.size; pure (.list ((List.range run.size).map Value.event))
  | "events", [l] => do
    let lab ← asStr w l; tick run.size
    pure (.list (((List.range run.size).filter fun i => run[i]!.label == lab).map Value.event))
  | "pie", [t, u, ps] => do
    let pairs ← (← asList w ps).mapM fun pr => do match pr with
      | .list [k, v] => do
        let q ← asNum w v
        if q < 0 then throw s!"{w}: a pie slice cannot be negative ({keyText k} is {ratText q})"
        pure (Json.mkObj [("label", Json.str (keyText k)), ("value", numJson q)])
      | v => throw s!"{w}: a pie takes (label value) pairs, not {typeName v}"
    let (data, cut) := cutPoints pairs
    pure (.chart (Json.mkObj [("kind", "pie"), ("title", Json.str (← asStr w t)), ("unit", Json.str (← asStr w u)), ("data", data), ("cut", cut)]))
  | "xy", [t, xu, yu, ps] => do
    let pts ← (← asList w ps).mapM fun pr => do match pr with
      | .list [x, y] => do pure (Json.mkObj [("x", numJson (← asNum w x)), ("y", numJson (← asNum w y))])
      | v => throw s!"{w}: an xy chart takes (x y) points, not {typeName v}"
    let (data, cut) := cutPoints pts
    pure (.chart (Json.mkObj [("kind", "xy"), ("title", Json.str (← asStr w t)), ("xunit", Json.str (← asStr w xu)),
      ("yunit", Json.str (← asStr w yu)), ("data", data), ("cut", cut)]))
  | "scatter", [t, xu, yu, ps] => do
    let pts ← (← asList w ps).mapM fun pr => do match pr with
      | .list [x, y] => do pure (Json.mkObj [("x", numJson (← asNum w x)), ("y", numJson (← asNum w y))])
      | v => throw s!"{w}: a scatter plot takes (x y) points, not {typeName v}"
    let (data, cut) := cutPoints pts
    pure (.chart (Json.mkObj [("kind", "scatter"), ("title", Json.str (← asStr w t)), ("xunit", Json.str (← asStr w xu)),
      ("yunit", Json.str (← asStr w yu)), ("data", data), ("cut", cut)]))
  | "stacked", [t, xu, yu, ss] => do
    let series ← (← asList w ss).mapM fun sr => do match sr with
      | .list [n, ps] => do
        let pts ← (← asList w ps).mapM fun pr => do match pr with
          | .list [x, y] => do pure (← asNum w x, ← asNum w y)
          | v => throw s!"{w}: a series takes (x y) points, not {typeName v}"
        pure (keyText n, pts)
      | v => throw s!"{w}: stacked takes (name points) series, not {typeName v}"
    match series with
    | [] => throw s!"{w}: stacked needs at least one series"
    | (_, first) :: _ =>
      if let some (n, _) := series.find? (fun (_, pts) => pts.map (·.1) != first.map (·.1)) then
        throw s!"{w}: series {n} does not have the same x values, in the same order, as the first series"
      tick (series.length * first.length)
      let rows := series.map fun (n, pts) =>
        let (data, _) := cutPoints (pts.map fun (x, y) => Json.mkObj [("x", numJson x), ("y", numJson y)])
        Json.mkObj [("name", Json.str n), ("data", data)]
      let cut := first.length - min first.length maxPoints
      pure (.chart (Json.mkObj [("kind", "stacked"), ("title", Json.str (← asStr w t)), ("xunit", Json.str (← asStr w xu)),
        ("yunit", Json.str (← asStr w yu)), ("series", Json.arr rows.toArray), ("cut", toJson cut)]))
  | "gantt", [t, u, bs] => do
    let bars ← (← asList w bs).mapM fun br => do match br with
      | .list [g, l, a, b] => do
        let (qa, qb) := (← asNum w a, ← asNum w b)
        if qb < qa then throw s!"{w}: bar {keyText l} ends ({ratText qb}) before it starts ({ratText qa})"
        pure (Json.mkObj [("group", Json.str (keyText g)), ("label", Json.str (keyText l)), ("start", numJson qa), ("end", numJson qb)])
      | v => throw s!"{w}: a gantt chart takes (group label start end) bars, not {typeName v}"
    let (data, cut) := cutPoints bars
    pure (.chart (Json.mkObj [("kind", "gantt"), ("title", Json.str (← asStr w t)), ("unit", Json.str (← asStr w u)), ("data", data), ("cut", cut)]))
  | "histogram", [t, u, width, vs] => do
    let bw ← asNum w width
    if bw ≤ 0 then throw s!"{w}: a histogram's bin width must be above zero"
    let qs ← nums (← asList w vs)
    tick qs.length
    let bins : List (Int × Nat) := qs.foldl (fun acc q =>
      let b := (q / bw).floor
      match acc.lookup b with
      | some _ => acc.map fun (k, n) => if k == b then (k, n + 1) else (k, n)
      | none => acc ++ [(b, 1)]) []
    let sorted := bins.mergeSort (fun a b => a.1 ≤ b.1)
    let rows := sorted.map fun (b, n) => Json.mkObj [("from", numJson ((b : Rat) * bw)), ("to", numJson (((b : Rat) + 1) * bw)), ("count", toJson n)]
    let (data, cut) := cutPoints rows
    pure (.chart (Json.mkObj [("kind", "histogram"), ("title", Json.str (← asStr w t)), ("unit", Json.str (← asStr w u)),
      ("width", numJson bw), ("data", data), ("cut", cut)]))
  | p, args => throw s!"{w}: {p} does not take {args.length} argument{if args.length == 1 then "" else "s"} of these kinds"
end

/-- The value of an output as JSON. -/
partial def render : Value → Json
  | .num q => numJson q
  | .str s => Json.str s
  | .bool b => Json.bool b
  | .list xs => Json.arr (xs.map render).toArray
  | .event i => Json.mkObj [("event", toJson i)]
  | .closure .. | .prim _ => Json.str "a function"
  | .chart j => j


/-! ## The run -/

def nsRat (j : Json) : Option Rat :=
  match j with
  | .num n => some (jsonRat n / 1000000000)
  | .str s => s.toNat?.map fun n => (n : Rat) / 1000000000
  | _ => none

/-- A decimal integer as an event line writes one: an optional minus, then digits with no leading
zero (so "007" or "1e3" stay text). -/
def decimalInt? (t : String) : Option Int :=
  let (neg, d) := if t.startsWith "-" then (true, (t.drop 1).toString) else (false, t)
  if d.isEmpty || !d.all Char.isDigit || (d.length > 1 && d.startsWith "0") then none
  else d.toNat?.map fun n => if neg then -(n : Int) else n

/-- Each event's load (selfhost.mcp.logic.usl): the calls (an event naming a cause, from its cause's
time to its own) open when its call started, at its cause's time, or at its own time when it names
none; an event's own call always counts. Starts and ends sorted once, then one binary search each. -/
def withLoads (evs : Array Ev) : Array Ev :=
  let calls := evs.filterMap fun e => e.cause.map fun c => (evs[c]!.time, e.time)
  let starts := (calls.map (·.1)).qsort (· < ·)
  let ends := (calls.map (·.2)).qsort (· < ·)
  evs.map fun e =>
    let t := match e.cause with | some c => evs[c]!.time | none => e.time
    let own := if e.cause.isSome && e.time ≤ t then 1 else 0
    { e with load := countLe starts t - countLe ends t + own }

/-- The run's events from event objects or leanFM event lines, causes resolved to positions. -/
def runOf (raw : Array Json) : Except String (Array Ev) := do
  let ids := raw.mapIdx fun i j => ((j.getObjValAs? String "id").toOption.getD s!"e{i + 1}")
  let evs ← raw.mapIdxM fun i j => do
    let label ← match j.getObjValD "label" with
      | .str s => pure s
      | _ => throw s!"event {i + 1} has no label"
    let time := match j.getObjValD "t" with
      | .num n => jsonRat n
      | _ => (nsRat (j.getObjValD "ts")).getD 0
    let body := [j.getObjValD "body", j.getObjValD "fields", j.getObjValD "payload"].find? (fun b => match b with | .obj _ => true | _ => false)
    -- event lines write integers as decimal strings (selfhost.project.logs): read them as numbers
    let field := fun (v : Json) => match v with
      | .str t => match decimalInt? t with
        | some n => Value.num n
        | none => ofJson v
      | _ => ofJson v
    let fields := match body with
      | some (.obj kvs) => kvs.toList.map fun (k, v) => (k, field v)
      | _ => []
    let cause := match j.getObjValD "cause" with
      | .str c => ids.findIdx? (· == c)
      | _ => none
    let session := (j.getObjValAs? String "session").toOption.getD ""
    pure ({ id := ids[i]!, label, time, fields, cause, session } : Ev)
  return withLoads evs

def logLines (text : String) : Except String (Array Json) :=
  (text.splitOn "\n").toArray.filterMapM fun line =>
    if line.startsWith "{\"type\":\"leanFM\"" then
      match Json.parse line with
      | .ok j => pure (some j)
      | .error _ => throw s!"an event line is not JSON: {(line.take 60).toString}"
    else pure none

/-! ## The tool -/

/-- Run a program over a run: each non-define form's value, the ticks used. -/
def runProgram (program : String) (run : Array Ev) (budget : Nat) : Except String (List (Sx × Value) × Nat) := do
  let forms ← read program
  if forms.isEmpty then throw "the program has no forms"
  let defName : Sx → Option String
    | .list [.atom "define", .atom n, _] => some n
    | .list (.atom "define" :: .list (.atom n :: _) :: _) => some n
    | _ => none
  let defs := forms.filterMap defName
  for n in defs do
    if primitives.contains n || special.contains n then throw s!"define {n}: {n} is a primitive and cannot be redefined"
  if let some n := defs.find? (fun n => (defs.filter (· == n)).length > 1) then throw s!"{n} is defined twice"
  for f in forms do
    let (bound, body) := match f with
      | .list [.atom "define", .atom _, e] => ([], e)
      | .list [.atom "define", .list (_ :: ps), e] => (ps.filterMap (fun | .atom p => some p | _ => none), e)
      | e => ([], e)
    if let some u := unbound defs bound body then
      throw s!"{u} is not a primitive, a define of this program or a parameter; the names are {", ".intercalate primitives}"
  let go : M (List (Sx × Value)) := do
    -- function defines first, so every define may call any other, itself included
    for f in forms do
      if let .list [.atom "define", .list (.atom n :: ps), body] := f then
        let names ← ps.mapM fun | .atom p => pure p | p => throw s!"a parameter is a name, not {p.text}"
        modify fun s => { s with globals := s.globals.insert n (.closure names body []) }
    let mut outs : Array (Sx × Value) := #[]
    for f in forms do
      match f with
      | .list [.atom "define", .atom n, e] =>
        let v ← eval run [] 0 e
        modify fun s => { s with globals := s.globals.insert n v }
      | .list (.atom "define" :: .list _ :: _) => pure ()
      | .list (.atom "define" :: _) => throw s!"define takes a name and a value, or (name params) and a body: {f.text}"
      | e => outs := outs.push (e, ← eval run [] 0 e)
    return outs.toList
  let (r, st) := (go.run).run { budget }
  match r with
  | .ok outs => return (outs, st.ticks)
  | .error e => throw e

/-- A program's last output as check_signal's samples (selfhost.requirements.signal-reduced): a list
of samples, each a list of (key value) pairs, keys strings, values numbers except (label s), one key t. -/
def samplesOf (v : Value) : Except String Json := do
  let .list xs := v | throw "the program's last output is not a list of samples"
  let one (i : Nat) (s : Value) : Except String Json := do
    let .list ps := s | throw s!"sample {i + 1} is not a list of (key value) pairs"
    let kvs ← ps.mapM fun p => match p with
      | .list [.str "label", .str l] => pure ("label", Json.str l)
      | .list [.str k, .num q] => pure (k, numJson q)
      | .list [.str k, _] => throw s!"sample {i + 1}: the value of {k} is not a number"
      | .list [_, _] => throw s!"sample {i + 1}: a key is not a string"
      | _ => throw s!"sample {i + 1}: an element is not a (key value) pair"
    unless kvs.any (·.1 == "t") do throw s!"sample {i + 1} has no t"
    -- check_signal reads plain numbers: an exact rational is written as its decimal value
    let plain ← kvs.mapM fun (k, j) => match j with
      | .str _ => pure (k, j)
      | _ => match j.getObjValD "value" with
        | .num n => pure (k, Json.num n)
        | _ => throw s!"sample {i + 1}: the value of {k} cannot be written as a JSON number"
    pure (Json.mkObj plain)
  return Json.arr (← xs.zipIdx.mapM fun (s, i) => one i s).toArray

/-- Run a program over a run's raw events and answer its last output as samples, with how many. -/
def reducedSamples (program : String) (raw : Array Json) (budget : Nat := defaultTicks) : Except String (Nat × Json) := do
  let lim := LeanFM.CallLimits.defaultOf "reduceEvents"
  if raw.size > lim then throw s!"the run has {raw.size} events, over reduceEvents {lim}"
  let run ← runOf raw
  let (outs, _) ← runProgram program run budget
  let some (_, v) := outs.getLast? | throw "the program has no output (every form is a define)"
  let s ← samplesOf v
  return ((s.getArr?.toOption.getD #[]).size, s)

def check (args : Json) (budget : Nat := defaultTicks) : Except String Json := do
  let program ← match args.getObjValD "program" with
    | .str s => pure s
    | _ => throw "reduce_run needs a program, such as (pie \"outcomes\" \"events\" (countBy label (events)))"
  let raw ← match args.getObjValD "events", args.getObjValD "log" with
    | .arr a, _ => pure a
    | _, .str l => logLines l
    | _, _ => throw "reduce_run needs events ([{id, label, t or ts, cause?, body?}]), log (event lines) or serverLog"
  let lim := LeanFM.CallLimits.get args "reduceEvents"
  if raw.size > lim then
    throw s!"the run has {raw.size} events, over reduceEvents {lim}; {LeanFM.CallLimits.raise "reduceEvents" lim}"
  let run ← runOf raw
  let (outs, ticks) ← runProgram program run budget
  let theme := (args.getObjValAs? String "theme").toOption
  let outJson := outs.map fun (f, v) =>
    let base := [("form", Json.str f.text), ("value", render v)]
    match v, theme with
    | .chart spec, some t => Json.mkObj (base ++ [("svg", Json.str (Drawing.Chart.svg spec (t == "dark")))])
    | _, _ => Json.mkObj base
  let charts := (outs.filter fun (_, v) => match v with | .chart _ => true | _ => false).length
  return Json.mkObj [("tool", "reduce_run"), ("verdict", "computed"),
    ("reading", Json.str s!"{outs.length} output{if outs.length == 1 then "" else "s"} ({charts} chart{if charts == 1 then "" else "s"}) over {run.size} events in {ticks} ticks of {budget}"),
    ("outputs", Json.arr outJson.toArray), ("events", toJson run.size), ("ticks", toJson ticks), ("tickBudget", toJson budget)]

end LeanFM.Reduce
