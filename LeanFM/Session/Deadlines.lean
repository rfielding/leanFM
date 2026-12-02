import LeanFM.Session.Text
import LeanFM.Session.Load

/-! Deadline expectations for a protocol's eventuallies (clause selfhost.session.deadlines,
decision session-deadlines): every message that names a cause is expected to follow it. From a
run's events and their times, each cause pair's latencies; from the protocol's obligations, its
declared deadlines; late occurrences against a deadline. Pure. -/

namespace LeanFM.Session.Deadlines

/-- One event of a run as the deadlines need it: its place in the run (1-based), id, label, the id
of its cause, its time in ms (none when unknown) and the process that wrote it ("" in a simulated
run, where every time is on the run's one clock). -/
structure Ev where
  index : Nat
  id : Nat
  label : String
  cause : Option Nat
  time : Option Float
  writer : String := ""
  deriving Inhabited

/-- One occurrence of a pair: the places of the cause and the answer, and the latency in ms. -/
structure Occ where
  causeAt : Nat
  answerAt : Nat
  ms : Float
  deriving Inhabited

structure Pair where
  cause : String
  answer : String
  occs : Array Occ := #[]
  /-- occurrences whose two events were written by different processes, or lack a time -/
  unmeasured : Nat := 0
  deriving Inhabited

/-- Each cause pair of the run, in order of first occurrence. -/
def pairs (evs : Array Ev) : Array Pair := Id.run do
  let byId : Std.HashMap Nat Ev := evs.foldl (fun m e => m.insert e.id e) {}
  let mut out : Array Pair := #[]
  for e in evs do
    let some c := e.cause | continue
    let some ce := byId.get? c | continue
    let k := match out.findIdx? fun p => p.cause == ce.label && p.answer == e.label with
      | some k => k
      | none => out.size
    if k == out.size then out := out.push { cause := ce.label, answer := e.label }
    match e.time, ce.time with
    | some t, some u =>
      if e.writer == ce.writer then
        out := out.modify k fun p => { p with occs := p.occs.push { causeAt := ce.index, answerAt := e.index, ms := t - u } }
      else out := out.modify k fun p => { p with unmeasured := p.unmeasured + 1 }
    | _, _ => out := out.modify k fun p => { p with unmeasured := p.unmeasured + 1 }
  return out

structure Stats where
  mean : Float
  median : Float
  p95 : Float
  max : Float

def stats (p : Pair) : Option Stats :=
  if p.occs.isEmpty then none else
  let xs := (p.occs.map (·.ms)).qsort (· < ·)
  some { mean := xs.foldl (· + ·) 0 / xs.size.toFloat, median := Load.quantile xs 0.5, p95 := Load.quantile xs 0.95, max := xs.foldl Max.max 0 }

/-- A declared deadline: the obligation's name, the cause's label, the answer's label, and ms. -/
structure Declared where
  name : String
  cause : String
  answer : String
  withinMs : Nat
  deriving Inhabited, BEq

/-- Every statement, nested ones included. -/
partial def flat : List Text.Stmt → List Text.Stmt
  | [] => []
  | s :: rest =>
    let inner := match s with
      | .timed _ m | .valued _ m => flat [m]
      | .weighted _ _ _ bs | .choice bs | .par bs | .join _ bs => bs.flatMap flat
      | .loop _ b | .sessions b | .group _ b => flat b
      | .bounded _ _ b o => flat b ++ flat o
      | _ => []
    s :: inner ++ flat rest

/-- The deadlines the obligations declare: an obligation triggered by clock c = time(id), requiring
labels within d, declares d for each pair (the label of message id, each required label). -/
def declared (body : List Text.Stmt) : List Declared :=
  let ss := flat body
  let labelOf (id : String) : Option String := ss.findSome? fun
    | .msg (some i) l _ _ _ _ _ _ _ => if i == id then some l else none
    | _ => none
  let clocks : List (String × List String) := ss.filterMap fun
    | .clock n refs => some (n, refs)
    | _ => none
  ss.flatMap fun
    | .obligation o =>
      let causes := ((clocks.lookup o.clock).getD [o.clock]).filterMap labelOf
      causes.flatMap fun c => o.labels.map fun a => { name := o.name, cause := c, answer := a, withinMs := o.withinMs }
    | _ => []

/-- The occurrences over a deadline. -/
def late (p : Pair) (deadline : Float) : Array Occ := p.occs.filter (·.ms > deadline)

end LeanFM.Session.Deadlines
