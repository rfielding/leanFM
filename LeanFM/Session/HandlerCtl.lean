import LeanFM.CTL
import LeanFM.Session.Handler
import Std.Data.HashMap
import Lean.Data.Json

/-! # CTL over a handler's states, and the machine they yield

Clause `selfhost.session.handler-ctl`. `Model.explore` checks one invariant in every reached state,
as TLC does. This file keeps the states it reaches as a graph and checks any CTL formula on it, in
the same words a protocol is checked with (`LeanFM.CTL`: `possibly`, `always`, `leadsTo`,
`stronglyImplies`, `allUnless`, ...), so a handler's requirements are sequencing too.

A node of the graph is a state and the event of the step that reached it, so `on "MovePlayed"`
holds just after a `MovePlayed`, as `(on MovePlayed)` does in a protocol. A state outside the
model's constraint is a node with no steps: there `inevitably` fails and `someAlways` holds, so a
formula that must not depend on the boundary says `withinConstraint`. A graph cut by the bound
gives no verdict at all.

A check can be made under assumptions about the environment (`Assume`, `Model.check`): the
messages it is assumed to send. The answer names them and counts the steps they left out, and how
many of those would have changed the state, so an assumption that only removes refusals is seen to
hide nothing.

`within` keeps the nodes inside the constraint, and `quotient` merges the nodes no CTL formula over the events, an observation of the state and the
constraint can tell apart (bisimulation), and gives a graph of the same kind: the state machine the
handler yields, written as `transition` and `final` rows like a protocol's typestates, or drawn. -/

namespace LeanFM.Session

/-- A node: the state, the event of the step that reached it (none at the start), and whether the
state is within the constraint, so its steps are in the graph. -/
structure HandlerNode (σ : Type) where
  state : σ
  event : Option String
  expanded : Bool
  deriving BEq, Hashable, Repr, Inhabited

/-- A handler's reachable nodes, the start first, with each node's successors (distinct, in the
order found). `complete` says no node was cut by the bound. -/
structure HandlerGraph (σ : Type) where
  nodes : Array (HandlerNode σ)
  succ : Array (Array Nat)
  complete : Bool

variable {σ ι ρ : Type}

/-- The graph of a model: from the start, every offered message in every node within the
constraint, each step labelled `event m r`; at most `bound` nodes. -/
def Model.graph [BEq σ] [Hashable σ] (M : Model σ ι ρ) (event : ι → ρ → String) (bound : Nat) :
    HandlerGraph σ := Id.run do
  let start : HandlerNode σ := { state := M.init, event := none, expanded := M.constraint M.init }
  let mut nodes : Array (HandlerNode σ) := #[start]
  let mut index : Std.HashMap (HandlerNode σ) Nat := ({} : Std.HashMap (HandlerNode σ) Nat).insert start 0
  let mut succ : Array (Array Nat) := #[]
  let mut complete := true
  let mut i := 0
  -- each round expands node i; nodes are appended as found, so the rounds are breadth first
  for _ in [0:max bound 1] do
    if h : i < nodes.size then
      let n := nodes[i]
      let mut out : Array Nat := #[]
      if n.expanded then
        for m in M.offered n.state do
          let (s', r) := M.next n.state m
          let t : HandlerNode σ := { state := s', event := some (event m r), expanded := M.constraint s' }
          match index[t]? with
          | some j => if !out.contains j then out := out.push j
          | none =>
            if nodes.size ≥ max bound 1 then complete := false
            else
              index := index.insert t nodes.size
              out := out.push nodes.size
              nodes := nodes.push t
      succ := succ.push out
      i := i + 1
  if i < nodes.size then complete := false
  -- a node never expanded (only when cut) has no successors listed
  while succ.size < nodes.size do succ := succ.push #[]
  return { nodes, succ, complete }

namespace HandlerGraph

/-- Each node's predecessors. -/
def preds (g : HandlerGraph σ) : Array (Array Nat) := Id.run do
  let mut p : Array (Array Nat) := Array.replicate g.nodes.size #[]
  for h : i in [0:g.succ.size] do
    for j in g.succ[i] do
      p := p.modify j (·.push i)
  return p

/-- Where `f` holds, node by node. Each until is one backward pass over the edges: `someUntil`
spreads from where its goal holds to predecessors where its path condition holds; `allUntil`
counts down each node's successors and takes a node when the last one is taken, so a node with no
successors is taken only by its goal. -/
def labelWith (g : HandlerGraph σ) (pr : Array (Array Nat)) : LeanFM.CTL (HandlerNode σ) → Array Bool
  | .atom p => g.nodes.map p
  | .neg f => (labelWith g pr f).map (!·)
  | .and f h => (labelWith g pr f).zipWith (· && ·) (labelWith g pr h)
  | .ex f => let a := labelWith g pr f; g.succ.map fun ns => ns.any (a.getD · false)
  | .eu f h => Id.run do
    let a := labelWith g pr f
    let mut z := labelWith g pr h
    let mut work := (List.range z.size).filter (z.getD · false)
    while !work.isEmpty do
      let j := work.head!
      work := work.tail
      for p in pr.getD j #[] do
        if !z.getD p false && a.getD p false then
          z := z.set! p true
          work := p :: work
    return z
  | .au f h => Id.run do
    let a := labelWith g pr f
    let mut z := labelWith g pr h
    let mut left := g.succ.map (·.size)
    let mut work := (List.range z.size).filter (z.getD · false)
    while !work.isEmpty do
      let j := work.head!
      work := work.tail
      for p in pr.getD j #[] do
        if !z.getD p false && a.getD p false then
          left := left.modify p (· - 1)
          if left.getD p 0 == 0 then
            z := z.set! p true
            work := p :: work
    return z

/-- Where `f` holds, node by node. -/
def label (g : HandlerGraph σ) (f : LeanFM.CTL (HandlerNode σ)) : Array Bool := g.labelWith g.preds f

/-- Whether `f` holds at the start: none when the bound cut the graph, since a cut node looks
like a dead end and would make the answer wrong. -/
def holds (g : HandlerGraph σ) (f : LeanFM.CTL (HandlerNode σ)) : Option Bool :=
  if g.complete then some ((g.label f).getD 0 false) else none

/-- The graph within the constraint: only the nodes whose steps were explored, and only the steps
between them, so a step that leaves the constraint is not kept. The start is kept even outside it. -/
def within (g : HandlerGraph σ) : HandlerGraph σ := Id.run do
  let keep := (List.range g.nodes.size).filter fun i => i == 0 || ((g.nodes[i]?).map (·.expanded)).getD false
  let mut newIx : Std.HashMap Nat Nat := {}
  for i in keep do newIx := newIx.insert i newIx.size
  let nodes := keep.toArray.filterMap (g.nodes[·]?)
  let succ := keep.toArray.map fun i => (g.succ.getD i #[]).filterMap (newIx[·]?)
  return { nodes, succ, complete := g.complete }

/-- The blocks of the machine the graph yields, and how many: nodes merged while no CTL formula over
the events, `obs` of the state and the constraint tells them apart. Blocks start as the nodes'
(event, observation, expanded) and are split by the blocks their successors reach until no block
splits; the start's block comes first. -/
def blocks (g : HandlerGraph σ) (obs : σ → String) : Array Nat × Nat := Id.run do
  let n := g.nodes.size
  -- the first blocks: one per (event, observation, expanded), numbered in order of first node
  let mut ids : Std.HashMap (Option String × String × Bool) Nat := {}
  let mut block : Array Nat := #[]
  for nd in g.nodes do
    let k := (nd.event, obs nd.state, nd.expanded)
    match ids[k]? with
    | some b => block := block.push b
    | none => block := block.push ids.size; ids := ids.insert k ids.size
  let mut count := ids.size
  -- split by the successors' blocks until the count stops growing (at most n rounds)
  for _ in [0:n] do
    let mut ids2 : Std.HashMap (Nat × List Nat) Nat := {}
    let mut next : Array Nat := #[]
    for h : i in [0:n] do
      let outs := ((g.succ.getD i #[]).toList.map (block.getD · 0)).eraseDups.mergeSort
      let k := (block.getD i 0, outs)
      match ids2[k]? with
      | some b => next := next.push b
      | none => next := next.push ids2.size; ids2 := ids2.insert k ids2.size
    let grew := ids2.size != count
    block := next
    count := ids2.size
    if !grew then break
  return (block, count)

/-- The machine the graph yields (see `blocks`): one node per block, from its first member, and the
steps between blocks. -/
def quotient (g : HandlerGraph σ) (obs : σ → String) : HandlerGraph String := Id.run do
  let n := g.nodes.size
  let (block, count) := g.blocks obs
  -- one node per block, from its first member; edges between blocks
  let mut first : Array (Option Nat) := Array.replicate count none
  for h : i in [0:n] do
    let b := block.getD i 0
    if (first.getD b none).isNone then first := first.set! b (some i)
  let nodes := first.filterMap fun o => o.bind (g.nodes[·]?) |>.map fun nd =>
    ({ state := obs nd.state, event := nd.event, expanded := nd.expanded } : HandlerNode String)
  let succ := first.map fun o =>
    ((g.succ.getD (o.getD 0) #[]).toList.map (block.getD · 0)).eraseDups.mergeSort.toArray
  return { nodes, succ, complete := g.complete }

end HandlerGraph

/-! Atoms, in the words a protocol's formulas use. -/

/-- Just after a step whose event is `e`. -/
def on (e : String) : LeanFM.CTL (HandlerNode σ) := .atom (·.event == some e)

/-- The state satisfies `p`. -/
def inState (p : σ → Bool) : LeanFM.CTL (HandlerNode σ) := .atom (p ·.state)

/-- The state is within the model's constraint, so its steps are in the graph. -/
def withinConstraint : LeanFM.CTL (HandlerNode σ) := .atom (·.expanded)

/-- No step has been taken yet. -/
def atStart : LeanFM.CTL (HandlerNode σ) := .atom (·.event.isNone)

/-! A formula with the text it is written as (clause selfhost.mcp.protocol-view.handler-properties):
each combinator builds the text with the formula, so what is shown is what is checked. -/

/-- A formula and its text. -/
structure Said (σ : Type) where
  text : String
  formula : LeanFM.CTL (HandlerNode σ)

namespace Said
/-- An atom named as it is written. -/
def atom (text : String) (f : LeanFM.CTL (HandlerNode σ)) : Said σ := ⟨text, f⟩
def on (e : String) : Said σ := ⟨s!"(on {e})", Session.on e⟩
def withinConstraint : Said σ := ⟨"withinConstraint", Session.withinConstraint⟩
def neg (a : Said σ) : Said σ := ⟨s!"(not {a.text})", .neg a.formula⟩
def and (a b : Said σ) : Said σ := ⟨s!"(and {a.text} {b.text})", .and a.formula b.formula⟩
def or (a b : Said σ) : Said σ := ⟨s!"(or {a.text} {b.text})", LeanFM.CTL.or a.formula b.formula⟩
def implies (a b : Said σ) : Said σ := ⟨s!"(implies {a.text} {b.text})", LeanFM.CTL.implies a.formula b.formula⟩
def someNext (a : Said σ) : Said σ := ⟨s!"(someNext {a.text})", LeanFM.CTL.someNext a.formula⟩
def allNext (a : Said σ) : Said σ := ⟨s!"(allNext {a.text})", LeanFM.CTL.allNext a.formula⟩
def possibly (a : Said σ) : Said σ := ⟨s!"(possibly {a.text})", LeanFM.CTL.possibly a.formula⟩
def inevitably (a : Said σ) : Said σ := ⟨s!"(inevitably {a.text})", LeanFM.CTL.inevitably a.formula⟩
def always (a : Said σ) : Said σ := ⟨s!"(always {a.text})", LeanFM.CTL.always a.formula⟩
def never (a : Said σ) : Said σ := ⟨s!"(never {a.text})", LeanFM.CTL.never a.formula⟩
def stronglyImplies (a b : Said σ) : Said σ := ⟨s!"(stronglyImplies {a.text} {b.text})", LeanFM.CTL.stronglyImplies a.formula b.formula⟩
def weaklyImplies (a b : Said σ) : Said σ := ⟨s!"(weaklyImplies {a.text} {b.text})", LeanFM.CTL.weaklyImplies a.formula b.formula⟩
end Said

/-- A machine's node name: its event (or start) with its observation when there is one. -/
def HandlerNode.name (nd : HandlerNode String) : String :=
  let e := nd.event.getD "start"
  if nd.state.isEmpty then e else s!"{e}[{nd.state}]"

namespace HandlerGraph

/-- Distinct names for a machine's nodes: a name shared by several nodes gets `#1`, `#2`, ... -/
def names (g : HandlerGraph String) : Array String := Id.run do
  let base := g.nodes.map HandlerNode.name
  let mut seen : Std.HashMap String Nat := {}
  let mut out : Array String := #[]
  for b in base do
    let total := (base.filter (· == b)).size
    let k := seen.getD b 0
    seen := seen.insert b (k + 1)
    out := out.push (if total == 1 then b else s!"{b}#{k + 1}")
  return out

/-- The machine as rows, in the shape of a protocol's typestates: `(transition A B ...)` from a node
with steps to each node a step reaches, `(final A)` where no step is offered, `(bounded A)` where
the constraint stopped the exploration. -/
def rows (g : HandlerGraph String) : List String :=
  let nm := g.names
  (List.range g.nodes.size).map fun i =>
    let a := nm.getD i ""
    if !(g.nodes.getD i default).expanded then s!"(bounded {a})"
    else match (g.succ.getD i #[]).toList with
      | [] => s!"(final {a})"
      | ns => s!"(transition {a} {" ".intercalate (ns.map (nm.getD · ""))})"

/-- The machine for Graphviz: one box per node, the start's doubled, an arrow per step. -/
def dot (g : HandlerGraph String) : String :=
  let nm := g.names
  let q (s : String) := "\"" ++ s.replace "\"" "'" ++ "\""
  let nodeLines := (List.range g.nodes.size).map fun i =>
    let nd := g.nodes.getD i default
    let shape := if i == 0 then "doubleoctagon" else if nd.expanded then "box" else "box, style=dashed"
    s!"  {q (nm.getD i "")} [shape={shape}];"
  let edgeLines := (List.range g.nodes.size).flatMap fun i =>
    (g.succ.getD i #[]).toList.map fun j => s!"  {q (nm.getD i "")} -> {q (nm.getD j "")};"
  "digraph machine {\n  rankdir=LR;\n" ++ "\n".intercalate (nodeLines ++ edgeLines) ++ "\n}\n"

end HandlerGraph

/-! ## A machine for the protocol view

A project names the machines its handlers yield as a definition of type `List MachineView`; its
handler check writes them to `reports/handler-machines.json`, and the protocol view draws each beside
the message whose `handled by` names its handler (clause
`selfhost.mcp.protocol-view.handler-machine`). -/

/-- One machine to show: the handler a protocol binds, the model explored in words (its boundary),
the observation the machine keeps, how many nodes the explored graph had, and the machine. -/
structure MachineView where
  handler : String
  model : String
  observation : String
  explored : Nat
  graph : HandlerGraph String
  /-- Each property, read on the machine: its text, meaning, verdicts, assumptions, and per machine
  node how many merged nodes satisfy it out of how many the property's graph reached. -/
  properties : List Lean.Json := []

/-- A property a handler is checked against (clause selfhost.mcp.protocol-view.handler-properties):
the formula with its text, what it means, the graph it is checked over (the model's, or the
model's under the assumptions named) and the verdict expected. -/
structure Checked (σ : Type) where
  said : Said σ
  meaning : String
  graph : HandlerGraph σ
  expect : Option Bool
  assuming : List String := []

/-- Whether the property's verdict is the one expected. -/
def Checked.ok (c : Checked σ) : Bool := c.graph.holds c.said.formula == c.expect

/-- The property read on the machine of `g` within its constraint by `obs`: each node of the
property's graph found in `g`, then in `g.within`, falls in a machine block; per block, how many
such nodes satisfy the formula and how many there are. -/
def Checked.view [BEq σ] [Hashable σ] (c : Checked σ) (g : HandlerGraph σ) (obs : σ → String) : Lean.Json := Id.run do
  let w := g.within
  let (block, count) := w.blocks obs
  let mut at_ : Std.HashMap (HandlerNode σ) Nat := {}
  for h : i in [0:w.nodes.size] do at_ := at_.insert w.nodes[i] (block.getD i 0)
  let labels := c.graph.label c.said.formula
  let mut marks : Array (Nat × Nat) := Array.replicate count (0, 0)
  for h : i in [0:c.graph.nodes.size] do
    if let some b := at_[c.graph.nodes[i]]? then
      let (yes, all) := marks.getD b (0, 0)
      marks := marks.set! b (if labels.getD i false then yes + 1 else yes, all + 1)
  let verdict := fun (v : Option Bool) => match v with | some b => Lean.Json.bool b | none => Lean.Json.null
  return Lean.Json.mkObj [("text", Lean.Json.str c.said.text), ("meaning", Lean.Json.str c.meaning),
    ("expect", verdict c.expect), ("verdict", verdict (c.graph.holds c.said.formula)),
    ("assuming", Lean.toJson c.assuming),
    ("marks", Lean.Json.arr (marks.map fun (y, a) => Lean.Json.arr #[Lean.toJson y, Lean.toJson a]))]

/-- The machine of `g` within its constraint by `obs`, with its properties read on it. -/
def MachineView.of [BEq σ] [Hashable σ] (handler model observation : String) (g : HandlerGraph σ)
    (obs : σ → String) (props : List (Checked σ)) : MachineView :=
  { handler, model, observation, explored := g.nodes.size, graph := g.within.quotient obs,
    properties := props.map (·.view g obs) }

/-- A machine as the report holds it: its nodes (name, event, observation, whether within the
constraint), its edges as pairs of node numbers, and its rows. -/
def MachineView.toJson (m : MachineView) : Lean.Json :=
  let g := m.graph
  let nm := g.names
  let nodes := (List.range g.nodes.size).map fun i =>
    let nd := g.nodes.getD i default
    Lean.Json.mkObj [("name", Lean.Json.str (nm.getD i "")), ("event", match nd.event with | some e => Lean.Json.str e | none => Lean.Json.null),
      ("observation", Lean.Json.str nd.state), ("expanded", Lean.Json.bool nd.expanded)]
  let edges := (List.range g.nodes.size).flatMap fun i =>
    (g.succ.getD i #[]).toList.map fun j => Lean.Json.arr #[Lean.toJson i, Lean.toJson j]
  Lean.Json.mkObj [("handler", Lean.Json.str m.handler), ("model", Lean.Json.str m.model),
    ("observation", Lean.Json.str m.observation), ("explored", Lean.toJson m.explored),
    ("complete", Lean.Json.bool g.complete), ("nodes", Lean.Json.arr nodes.toArray),
    ("edges", Lean.Json.arr edges.toArray), ("rows", Lean.toJson g.rows),
    ("properties", Lean.Json.arr m.properties.toArray)]

/-- The report of a project's machines, with the view's provenance. -/
def machinesJson (ms : List MachineView) : Lean.Json :=
  Lean.Json.mkObj [("machines", Lean.Json.arr (ms.map (·.toJson)).toArray),
    ("provenance", Lean.Json.mkObj
      [ ("question", "Which steps can follow which in each handler, as far as its events and the observation tell?")
      , ("eventSource", "each handler's Model explored from its start, every offered message in every state within its constraint (LeanFM.Session.Model.graph)")
      , ("reducer", "HandlerGraph.within, then HandlerGraph.quotient by the observation: nodes no CTL formula over the events, the observation and the constraint tells apart are merged")
      , ("unit", "machine nodes, each a block of explored (state, event) nodes; steps")
      , ("boundary", "the states within each model's constraint; each machine's model says what was explored") ])]

/-- Whether `f` holds from the model's start: none when `bound` cut the graph. -/
def Model.ctl [BEq σ] [Hashable σ] (M : Model σ ι ρ) (event : ι → ρ → String) (bound : Nat)
    (f : LeanFM.CTL (HandlerNode σ)) : Option Bool :=
  (M.graph event bound).holds f

/-! ## Assumptions

An assumption says what the handler's environment is assumed to do: in a state, which messages it
sends. A check under assumptions offers only the messages every assumption allows, so behaviour
the requirement need not cover (a client sending nonsense for ever) is left out, and the answer
names each assumption it was checked under. It also counts the steps the assumptions left out and,
of those, the ones that would have changed the state: when that is 0, the assumptions removed only
steps that keep the state (refusals), so no change of state was hidden by assuming. -/

/-- What the environment is assumed to do: the messages it sends in a state, under a name that
every answer checked under it carries. -/
structure Assume (σ ι : Type) where
  name : String
  allows : σ → ι → Bool

/-- The model whose environment keeps the assumptions: only messages every one allows are
offered. -/
def Model.assuming (M : Model σ ι ρ) (as : List (Assume σ ι)) : Model σ ι ρ :=
  { M with offered := fun s => (M.offered s).filter fun m => as.all (·.allows s m) }

/-- A CTL answer under assumptions: the verdict (none when the bound cut the graph), the
assumptions by name, the steps they left out in the reached states within the constraint, and how
many of those would have changed the state. -/
structure CtlAnswer where
  verdict : Option Bool
  assuming : List String
  droppedSteps : Nat
  droppedChanging : Nat
  deriving Repr, BEq

/-- Check `f` from the model's start under the assumptions `as`. -/
def Model.check [BEq σ] [Hashable σ] (M : Model σ ι ρ) (event : ι → ρ → String) (bound : Nat)
    (as : List (Assume σ ι)) (f : LeanFM.CTL (HandlerNode σ)) : CtlAnswer :=
  let g := (M.assuming as).graph event bound
  let dropped := g.nodes.toList.filter (·.expanded) |>.flatMap fun nd =>
    (M.offered nd.state).filter (fun m => !as.all (·.allows nd.state m)) |>.map fun m =>
      !((M.next nd.state m).1 == nd.state)
  { verdict := g.holds f, assuming := as.map (·.name), droppedSteps := dropped.length,
    droppedChanging := dropped.countP id }

end LeanFM.Session
