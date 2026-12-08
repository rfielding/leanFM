import LeanFM.Session.HandlerCtl

/-! Tests for CTL over a handler's states and the machine they yield (selfhost.session.handler-ctl,
decision session-handler-ctl). The handlers are counters, so every answer is known by hand. -/

namespace LeanFM.Session.HandlerCtlTests
open LeanFM.Session LeanFM.CTL

/-- A counter modulo 4 that takes `inc` and `reset`. -/
inductive Msg | inc | reset
def mod4 (s : Nat) : Msg → Nat × Unit
  | .inc => ((s + 1) % 4, ())
  | .reset => (0, ())
def ev : Msg → Unit → String | .inc, _ => "Inc" | .reset, _ => "Reset"
def counter : Model Nat Msg Unit := { next := mod4, init := 0, offered := fun _ => [.inc, .reset] }
def g := counter.graph ev 100

-- the start and the five (count, event) nodes a step reaches; every node has both steps
#guard g.nodes.size == 6 && g.complete && g.succ.all (·.size == 2)
#guard g.nodes[0]!.event == none && g.nodes[1]!.event == some "Inc"

/-! The labeller against LeanFM's proved checker (`LeanFM.CTL.label`), node by node, for every
operator over two atoms and for nested formulas. -/

/-- A formula over nodes read over node numbers, for the reference checker. -/
def toIdx {σ : Type} [Inhabited σ] (gr : HandlerGraph σ) : LeanFM.CTL (HandlerNode σ) → LeanFM.CTL Nat
  | .atom p => .atom fun i => p (gr.nodes.getD i default)
  | .neg f => .neg (toIdx gr f)
  | .and f h => .and (toIdx gr f) (toIdx gr h)
  | .ex f => .ex (toIdx gr f)
  | .eu f h => .eu (toIdx gr f) (toIdx gr h)
  | .au f h => .au (toIdx gr f) (toIdx gr h)

/-- Whether the labeller and the reference agree at every node. -/
def agrees {σ : Type} [Inhabited σ] (gr : HandlerGraph σ) (f : LeanFM.CTL (HandlerNode σ)) : Bool :=
  let states := List.range gr.nodes.size
  let ref := LeanFM.CTL.label states (fun i => (gr.succ.getD i #[]).toList) (toIdx gr f)
  let mine := gr.label f
  states.all fun i => mine.getD i false == ref.contains i

def three : LeanFM.CTL (HandlerNode Nat) := inState (· == 3)
def reset : LeanFM.CTL (HandlerNode Nat) := on "Reset"
def ops1 (f : LeanFM.CTL (HandlerNode Nat)) : List (LeanFM.CTL (HandlerNode Nat)) := [.neg f, .ex f, .ax f, .ef f, .af f, .eg f, .ag f]
def ops2 (f h : LeanFM.CTL (HandlerNode Nat)) : List (LeanFM.CTL (HandlerNode Nat)) := [.and f h, .or f h, .eu f h, .au f h, .ew f h, .aw f h]
def cases : List (LeanFM.CTL (HandlerNode Nat)) :=
  ops1 three ++ ops1 reset ++ ops2 three reset ++ ops2 reset three ++
  (ops1 three).flatMap (fun f => ops1 f ++ ops2 f reset)

-- 7 + 7 + 6 + 6 + 7 * 13 formulas, each agreeing at every node
#guard cases.length == 117 && cases.all (agrees g)

/-! Answers known by hand. -/

-- every count can be reached again from anywhere, and a reset is always possible next
#guard counter.ctl ev 100 (always (possibly three)) == some true
#guard counter.ctl ev 100 (always (someNext reset)) == some true
-- a feature, strongly: reaching 3 can happen, and then the next Inc gives 0
#guard counter.ctl ev 100 (stronglyImplies three (allNext (implies (on "Inc") (inState (· == 0))))) == some true
-- not inevitable: the counter can be reset for ever, so 3 need not come
#guard counter.ctl ev 100 (inevitably three) == some false
-- a broken counter that never wraps fails the same feature
def stuck (s : Nat) : Msg → Nat × Unit
  | .inc => (min (s + 1) 3, ())
  | .reset => (0, ())
#guard ({ counter with next := stuck } : Model Nat Msg Unit).ctl ev 100
  (stronglyImplies three (allNext (implies (on "Inc") (inState (· == 0))))) == some false
-- the start is where no step has been taken
#guard counter.ctl ev 100 (.and atStart (allNext (.neg atStart))) == some true

/-! The boundary: a state outside the constraint has no steps, and a cut graph gives no verdict. -/

def capped : Model Nat Msg Unit := { counter with constraint := (· < 2) }
-- 2 is reached but not expanded: from it nothing is inevitable and staying is possible
#guard capped.ctl ev 100 (possibly (.and (inState (· == 2)) (.neg withinConstraint))) == some true
#guard capped.ctl ev 100 (possibly (.and (inState (· == 2)) (inevitably three))) == some false
#guard capped.ctl ev 100 (never three) == some true
-- a bound of 3 nodes cuts the graph: no verdict either way
#guard (counter.graph ev 3).complete == false
#guard counter.ctl ev 3 (always (possibly three)) == none
#guard counter.ctl ev 3 (never three) == none

/-! The machine: nodes no formula over the events and the observation can tell apart are merged. -/

-- with nothing observed, after Inc and after Reset are the only states
#guard (g.quotient (fun _ => "")).rows ==
  ["(transition start Inc Reset)", "(transition Inc Inc Reset)", "(transition Reset Inc Reset)"]
-- observing a full counter splits the Incs by how far from full they are
#guard (g.quotient (fun s => if s == 3 then "full" else "")).rows ==
  ["(transition start Inc#1 Reset)", "(transition Inc#1 Reset Inc#2)", "(transition Reset Inc#1 Reset)",
   "(transition Inc#2 Reset Inc[full])", "(transition Inc[full] Reset Inc#3)", "(transition Inc#3 Inc#1 Reset)"]
-- the machine answers as the graph does, for formulas over what it keeps
def onBoth (f : {τ : Type} → (τ → Bool) → LeanFM.CTL (HandlerNode τ)) : Bool :=
  let q := g.quotient (fun s => if s == 3 then "full" else "")
  g.holds (f (· == 3)) == q.holds (f (· == "full"))
#guard onBoth fun p => always (possibly (inState p))
#guard onBoth fun p => inevitably (inState p)
#guard onBoth fun p => stronglyImplies (inState p) (allNext (implies (on "Inc") (.neg (inState p))))
#guard onBoth fun p => possibly (.and (on "Reset") (someNext (.and (on "Inc") (someNext (inState p)))))
-- a handler with no steps at all ends at once
def still : Model Nat Msg Unit := { counter with offered := fun _ => [] }
#guard ((still.graph ev 10).quotient (fun _ => "")).rows == ["(final start)"]
-- a bounded node is written as such, and drawn dashed
#guard ((capped.graph ev 100).quotient (fun _ => "")).rows.contains "(bounded Inc#2)"
#guard ((capped.graph ev 100).quotient (fun _ => "")).dot.contains "style=dashed"

/-! Assumptions: what the environment is assumed to send. -/

def noReset : Assume Nat Msg := { name := "the counter is never reset", allows := fun _ m => match m with | .reset => false | .inc => true }
def resetOnlyWhenSet : Assume Nat Msg := { name := "a reset is sent only to a counter above 0", allows := fun s m => match m with | .reset => s != 0 | .inc => true }
-- never reset, 3 is inevitable; the answer names the assumption and counts the resets left out:
-- 5 reached nodes, one reset each, 3 of them (from 1, 2 and 3) would have changed the count
#guard counter.check ev 100 [noReset] (inevitably three) ==
  { verdict := some true, assuming := ["the counter is never reset"], droppedSteps := 5, droppedChanging := 3 }
-- with no assumption it is not inevitable, and nothing is left out
#guard counter.check ev 100 [] (inevitably three) ==
  { verdict := some false, assuming := [], droppedSteps := 0, droppedChanging := 0 }
-- leaving out only resets of a counter already at 0 hides no change of state
#guard (counter.check ev 100 [resetOnlyWhenSet] (always (possibly three))).droppedChanging == 0
#guard (counter.check ev 100 [resetOnlyWhenSet] (always (possibly three))).verdict == some true
-- two assumptions together: both named, in order
#guard (counter.check ev 100 [noReset, resetOnlyWhenSet] (inevitably three)).assuming.length == 2

/-! The view within the constraint keeps only expanded nodes and the steps between them. -/
#guard (capped.graph ev 100).within.nodes.all (·.expanded)
#guard ((capped.graph ev 100).within.quotient (fun _ => "")).rows ==
  ["(transition start Inc Reset)", "(transition Inc Reset)", "(transition Reset Inc Reset)"]

/-! The machine as the protocol view is given it (selfhost.mcp.protocol-view.handler-machine). -/
def cappedGraph := capped.graph ev 100
def view : MachineView :=
  { handler := "Counter.onMsg", model := "the capped counter", observation := "nothing",
    explored := cappedGraph.nodes.size, graph := cappedGraph.quotient (fun _ => "") }
def viewJson := view.toJson
#guard viewJson.getObjValD "handler" == Lean.Json.str "Counter.onMsg"
#guard (viewJson.getObjValD "rows") == Lean.toJson view.graph.rows
#guard (match viewJson.getObjValD "nodes", viewJson.getObjValD "edges" with
  | Lean.Json.arr ns, .arr es => ns.size == view.graph.nodes.size && es.all (fun e => match e with
      | Lean.Json.arr #[Lean.Json.num _, Lean.Json.num _] => true | _ => false) && es.size == view.graph.succ.foldl (· + ·.size) 0
  | _, _ => false)
-- negative: the bounded node is written as not expanded
#guard (match viewJson.getObjValD "nodes" with
  | Lean.Json.arr ns => ns.any fun n => n.getObjValD "expanded" == Lean.Json.bool false | _ => false)
#guard (match (machinesJson [view, view]).getObjValD "machines" with | Lean.Json.arr ms => ms.size == 2 | _ => false)
#guard ((machinesJson [view]).getObjValD "provenance").getObjValD "reducer" != Lean.Json.null

/-! Properties written once, read on the machine (selfhost.mcp.protocol-view.handler-properties). -/
open Said in
def threeS : Said Nat := atom "three" (inState (· == 3))
open Said in
def propAlways : Checked Nat := { said := always (possibly threeS), meaning := "3 can always come again", graph := g, expect := some true }
open Said in
def propInev : Checked Nat := { said := inevitably threeS, meaning := "3 inevitably comes", graph := g, expect := some false }
def noResetGraph : HandlerGraph Nat := (counter.assuming [noReset]).graph ev 100
open Said in
def propNoReset : Checked Nat :=
  { said := inevitably threeS, meaning := "3 inevitably comes", expect := some true, graph := noResetGraph, assuming := [noReset.name] }
-- the text is what the combinators built, and it is the formula checked
#guard propAlways.said.text == "(always (possibly three))"
#guard (Said.stronglyImplies (Said.on "Inc") (Said.allNext (Said.neg threeS)) : Said Nat).text == "(stronglyImplies (on Inc) (allNext (not three)))"
#guard propAlways.ok && propInev.ok && propNoReset.ok
-- negative: a wrong expectation is not ok
#guard !({ propInev with expect := some true } : Checked Nat).ok
-- read on the machine with nothing observed (start, Inc, Reset): per node, satisfying of reached
def pv (c : Checked Nat) : Lean.Json := c.view g (fun _ => "")
def marksOf (j : Lean.Json) : List (Nat × Nat) :=
  (((j.getObjValD "marks").getArr?).toOption.getD #[]).toList.filterMap fun m => match m.getArr? with
    | .ok #[a, b] => match a.getNat?, b.getNat? with | .ok x, .ok y => some (x, y) | _, _ => none
    | _ => none
-- 3 can always come again from every one of the 6 nodes: the start, 4 after Inc, 1 after Reset
#guard marksOf (pv propAlways) == [(1, 1), (4, 4), (1, 1)]
-- 3 is inevitable only from 3 itself, which is reached after Inc
#guard marksOf (pv propInev) == [(0, 1), (1, 4), (0, 1)]
-- under no reset, the Reset node is not reached (0 of 0), and 3 is inevitable everywhere else
#guard marksOf (pv propNoReset) == [(1, 1), (4, 4), (0, 0)]
#guard (pv propNoReset).getObjValD "assuming" == Lean.Json.arr #[Lean.Json.str "the counter is never reset"]
-- a machine view carries them
#guard ((MachineView.of "C.on" "the counter" "nothing" g (fun _ => "") [propAlways, propInev]).toJson.getObjValD "properties"
  |>.getArr?.toOption.map (·.size)) == some 2

end LeanFM.Session.HandlerCtlTests
