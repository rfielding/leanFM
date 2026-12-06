import LeanFM.Logic
import LeanFM.Session.Diagram

/-! # The ratio test: the checker's order of growth, found empirically (clause selfhost.session.ctl-ratio)

Random formulas of growing size are checked over one fixed random model. For each candidate order
g(n) the average times are divided by g(|f|): a ratio that falls toward 0 says g grows too fast, one
that climbs says it grows too slowly, and the order whose ratio stays flat is the one found. "Flat"
is a drift of 0, the drift being the slope of log ratio against log |f| fitted by least squares: signed, so a guess
that grows too fast and one that grows too slowly point in opposite directions. |f| is the number of distinct
subformulas the checker evaluates, read from the formula's DAG. -/

namespace LeanFM.CtlRatio
open Lean LeanFM.Logic LeanFM.Session

/-- A small deterministic generator (64-bit LCG), so every run checks the same formulas. -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ({ s }, (s >>> 33).toNat)

def Rng.below (r : Rng) (n : Nat) : Rng × Nat :=
  let (r, x) := r.next
  (r, if n == 0 then 0 else x % n)

def labels : Array String := #["m0", "m1", "m2", "m3", "m4", "m5", "m6", "m7"]

/-- The roles of the modes run: each step of its model is sent by one and received by another. -/
def roles : Array String := #["A", "B", "C"]

/-- One fixed random task: `n` states, two steps out of each, a few terminals. With `withRoles`, each
step also gets a sender and a different receiver among `roles`, for the coalition and knowledge
operators. -/
def task (n : Nat) (seed : UInt64 := 7) (withRoles : Bool := false) : Option TaskModel := Id.run do
  let mut r : Rng := { s := seed }
  let mut ts : Array Json := #[]
  for i in [0:n] do
    for _ in [0:2] do
      let (r1, d) := r.below n
      let (r2, l) := r1.below labels.size
      r := r2
      let base := [("src", Json.str s!"s{i}"), ("dst", Json.str s!"s{d}"), ("message", Json.str labels[l]!)]
      if withRoles then
        let (r3, a) := r.below roles.size
        let (r4, b) := r3.below (roles.size - 1)
        r := r4
        ts := ts.push (Json.mkObj (base ++ [("from", Json.str roles[a]!), ("to", Json.str roles[(a + 1 + b) % roles.size]!)]))
      else
        ts := ts.push (Json.mkObj base)
  let draft := Json.mkObj [("id", "ratio"), ("states", toJson ((List.range n).map (s!"s{·}"))), ("initial", "s0"),
    ("terminals", toJson ((List.range n).filter (· % 97 == 50) |>.map (s!"s{·}"))), ("transitions", Json.arr ts)]
  match parseDraft draft { bounds with maxDraftStates := n, maxDraftTransitions := 2 * n } with
  | .ok t => some t
  | .error _ => none

/-- The bounds a random task of `n` states is built under: room for every node it can reach. -/
def modelBounds (n : Nat) : Bounds := { bounds with maxModelNodes := 16 * n + 16 }

/-- The model of `task n`. -/
def model (n : Nat) (seed : UInt64 := 7) (withRoles : Bool := false) : Option Model :=
  (task n seed withRoles).bind fun t => buildModel t (modelBounds n)

/-- A model's size as the build ratio test counts it: its nodes plus its steps. -/
def Model.measure (m : Model) : Nat := m.nodes.size + m.succ.foldl (fun a s => a + s.size) 0

/-- A random formula of about `size` nodes. Each new node's children are drawn from the nodes made so
far; the root is the conjunction of every node no other node uses, so every node is reachable. -/
def formula (size : Nat) (seed : UInt64) (modes : Bool := false) : Formula := Id.run do
  let mut r : Rng := { s := seed }
  let mut pool : Array Formula := (labels.map Formula.after) ++ #[.terminal]
  let mut used : Array Bool := Array.replicate pool.size false
  while pool.size < size do
    let (r1, op) := r.below (if modes then 14 else 10)
    let (r2, a) := r1.below pool.size
    let (r3, b) := r2.below pool.size
    -- the modes run also draws a role (and a second one, for a coalition of two)
    let (r4, x) := if modes then r3.below roles.size else (r3, 0)
    let (r5, y) := if modes then r4.below 2 else (r4, 0)
    r := r5
    let fa := pool[a]!
    let fb := pool[b]!
    let rs := if y == 0 then [roles[x]!] else [roles[x]!, roles[(x + 1) % roles.size]!]
    let f : Formula := match op with
      | 0 => .ex fa | 1 => .ax fa | 2 => .ef fa | 3 => .af fa | 4 => .eg fa | 5 => .ag fa
      | 6 => .not fa | 7 => .and [fa, fb] | 8 => .eu fa fb | 9 => .or [fa, fb]
      | 10 => .canNext rs fa | 11 => .canUntil rs fa fb | 12 => .canAlways rs fa | _ => .knowsThat roles[x]! fa
    used := (used.set! a true).set! b true
    pool := pool.push f
    used := used.push false
  let roots := (pool.zip used).toList.filterMap fun (f, u) => if u then none else some f
  return .and roots

/-- The distinct subformulas the checker evaluates. -/
def dagSize (f : Formula) : Nat := (Dag.ofFormula f).size

structure Point where
  asked : Nat
  size : Nat
  ms : Float
  deriving Inhabited

def lg (x : Float) : Float := Float.log x / Float.log 2

/-- The candidate orders. -/
def orders : List (String × (Float → Float)) :=
  [("1", fun _ => 1), ("lg n", fun n => lg n), ("n", fun n => n), ("n lg n", fun n => n * lg n), ("n^2", fun n => n * n)]

/-- The least-squares slope of y against x. -/
def slope (xs ys : List Float) : Float :=
  let n := xs.length.toFloat
  let mx := xs.foldl (· + ·) 0 / n
  let my := ys.foldl (· + ·) 0 / n
  let num := (xs.zip ys).foldl (fun a (x, y) => a + (x - mx) * (y - my)) 0
  let den := xs.foldl (fun a x => a + (x - mx) * (x - mx)) 0
  if den == 0 then 0 else num / den

structure Order where
  name : String
  ratios : List Float
  /-- the drift: the slope of log ratio against log |f|, signed, so the two ways a guess can be wrong
  point in opposite directions (below 0, g grows too fast; above 0, too slowly) -/
  slope : Float
  deriving Inhabited

/-- Each order's ratios (time / g(|f|)) and their drift, the slope on log ratios. -/
def ratios (pts : List Point) : List Order :=
  orders.map fun (name, g) =>
    let rs := pts.map fun p => p.ms / g p.size.toFloat
    let ls := rs.map Float.log
    { name, ratios := rs, slope := slope (pts.map (Float.log ·.size.toFloat)) ls }

/-- What a slope says, in words. -/
def reading (s : Float) : String :=
  if s < -0.2 then "falls toward 0: grows too fast" else if s > 0.2 then "climbs: grows too slowly" else "flat"

/-- The order found: the drift nearest 0. A sum of squares would also be 0 at the right order, but it
loses the sign, so it cannot say which way a wrong guess is wrong. -/
def found (rs : List Order) : String :=
  (rs.foldl (fun (best : Option Order) o =>
    match best with
    | some b => if o.slope.abs < b.slope.abs then some o else best
    | none => some o) none).map (·.name) |>.getD ""

/-- The two neighbouring orders whose drifts change sign, climbing to falling: the true order lies
between them. The orders are listed slowest growing first, so the drifts run from positive to
negative; none when no drift is negative or the first already is. -/
def bracket (rs : List Order) : Option (String × String) :=
  match (rs.zip rs.tail).find? fun (a, b) => a.slope ≥ 0 && b.slope < 0 with
  | some (a, b) => some (a.name, b.name)
  | none => none

/-- The order found in words, with the bracket when it is known. -/
def foundWords (rs : List Order) : String :=
  match bracket rs with
  | some (a, b) => s!"{found rs} (the drift changes sign between {a} and {b})"
  | none => found rs

/-- The three conditions the target holds the result to; the failures, in words. -/
def failures (rs : List Order) : List String :=
  let s (n : String) := ((rs.find? (·.name == n)).map (·.slope)).getD 0
  (if s "n^2" > -0.5 then [s!"n^2's ratio does not fall (slope {s "n^2"})"] else []) ++
  (if s "1" < 0.5 then [s!"1's ratio does not climb (slope {s "1"})"] else []) ++
  (if !["n", "n lg n"].contains (found rs) then [s!"the order found (drift nearest 0) is {found rs}, not n or n lg n"] else []) ++
  (match bracket rs with
   | some (a, b) => if [a, b].contains (found rs) then [] else [s!"the drift changes sign between {a} and {b}, away from the order found, {found rs}"]
   | none => ["no drift changes sign from climbing to falling"])

/-! ## Charts, drawn with the diagram shapes so both themes read -/

def fmt (x : Float) (digits : Nat := 2) : String :=
  let p := (10 : Float) ^ digits.toFloat
  let v := (x * p).round / p
  let s := toString v
  if s.endsWith ".000000" then (s.dropEnd 7).toString else
  match s.splitOn "." with
  | [a, b] => a ++ "." ++ (b.take digits).toString
  | _ => s

def W : Nat := 640
def H : Nat := 400
def left : Nat := 80
def right : Nat := 30
def top : Nat := 30
def bottom : Nat := 60

def px (v lo hi : Float) (a b : Nat) : Nat :=
  let t := if hi == lo then 0 else (v - lo) / (hi - lo)
  (a.toFloat + t * (b.toFloat - a.toFloat)).round.toUInt64.toNat

/-- A round axis end at or above `v`: 1, 2 or 5 times a power of ten, so four ticks read as round. -/
def niceMax (v : Float) : Float := Id.run do
  let mut p : Float := 1e-3
  while p * 10 ≤ v do p := p * 10
  for k in [1, 2, 4, 5, 8, 10] do
    if k.toFloat * p ≥ v then return k.toFloat * p
  return 10 * p

/-- The scatterplot: |f| across, average finish time up, linear axes. -/
def scatter (pts : List Point) (xLabel : String := "|f|, distinct subformulas") : DiagramModel := Id.run do
  let xMax := niceMax ((pts.map (·.size.toFloat)).foldl max 1)
  let yMax := niceMax ((pts.map (·.ms)).foldl max 0.001)
  let x (v : Float) := px v 0 xMax left (W - right)
  let y (v : Float) := px v 0 yMax (H - bottom) top
  let mut sh : Array Shape := #[
    .line "axis" left (H - bottom) (W - right) (H - bottom) .fg "1.5" "" false,
    .line "axis" left top left (H - bottom) .fg "1.5" "" false,
    Diagram.text ((left + W - right) / 2) (H - 18) xLabel "middle" .fg 13,
    Diagram.text 14 (top - 10) "average finish (ms)" "start" .fg 13]
  for i in [0:5] do
    let fx := xMax * i.toFloat / 4
    let fy := yMax * i.toFloat / 4
    sh := sh ++ #[Diagram.text (x fx) (H - bottom + 18) (fmt fx 0) "middle" .muted 11,
      Diagram.text (left - 8) (y fy + 4) (fmt fy 1) "end" .muted 11,
      .line "grid" left (y fy) (W - right) (y fy) .line "1" "2 4" false]
  for p in pts do
    let cx := x p.size.toFloat
    let cy := y p.ms
    sh := sh.push (.path "point" s!"M{cx - 5} {cy} a5 5 0 1 0 10 0 a5 5 0 1 0 -10 0" .arrow .arrow "" false)
  return { width := W, height := H, shapes := sh }

/-- The ratio test: each order's ratios normalised to its first, on a log scale against log |f|;
each line is labelled with its order, its drift and the drift in words. -/
def ratioChart (pts : List Point) (rs : List Order) (xLabel : String := "|f|") : DiagramModel := Id.run do
  let lx := pts.map (Float.log ·.size.toFloat)
  let best := found rs
  let norm := rs.map fun o => (o, o.ratios.map (fun r => Float.log (r / o.ratios.head!)))
  let ys := norm.flatMap (·.2)
  let (ylo, yhi) := (ys.foldl min 0, ys.foldl max 0)
  let (xlo, xhi) := (lx.foldl min 1e9, lx.foldl max 0)
  let W2 := W + 300
  let x (v : Float) := px v xlo xhi left (W - right)
  let y (v : Float) := px v ylo yhi (H - bottom) top
  let mut sh : Array Shape := #[
    .line "axis" left (H - bottom) (W - right) (H - bottom) .fg "1.5" "" false,
    .line "axis" left top left (H - bottom) .fg "1.5" "" false,
    .line "flat" left (y 0) (W - right) (y 0) .muted "1" "4 4" false,
    Diagram.text ((left + W - right) / 2) (H - 18) s!"{xLabel} (log scale)" "middle" .fg 13,
    Diagram.text 14 (top - 10) s!"time / g({xLabel}), relative to the smallest {xLabel} (log scale)" "start" .fg 13]
  for p in pts do
    sh := sh.push (Diagram.text (x (Float.log p.size.toFloat)) (H - bottom + 18) (toString p.size) "middle" .muted 11)
  for (o, v) in norm do
    let won := o.name == best
    let k : Ink := if won then .arrow else if o.slope < 0 then .frame else .muted
    let d := " ".intercalate ((lx.zip v).zipIdx.map fun ((a, b), i) => s!"{if i == 0 then "M" else "L"}{x a} {y b}")
    sh := sh.push (.path "ratio" d .none k "" false)
    let last := v.getLast!
    sh := sh.push (Diagram.text (W - right + 8) (y last + 4)
      s!"{o.name}: drift {fmt o.slope}, {reading o.slope}{if won then ", the order found" else ""}" "start" k 12 won)
  return { width := W2, height := H, shapes := sh }

end LeanFM.CtlRatio
