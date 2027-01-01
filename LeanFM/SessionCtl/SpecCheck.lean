import LeanFM.Logic
import LeanFM.Session.Conform
import LeanFM.Session.Spec

/-!
# Properties stated in Lean are proved (clause selfhost.session.properties)

A `Spec` states temporal properties of its protocol. `Spec.check` decides every one of them over
the protocol's state graph (`Global.stateGraph`, the states conformance explores) with the same
CTL checker the `session_ctl` tool uses, so a property written in Lean and the same property asked
through MCP get the same answer and the same path. A property that is disproved is a finding with
its counterexample; one the protocol graph cannot decide (it names an event only the physics adds,
such as a timer, or the graph exceeds its bound) is a finding that says it was not checked. A
property is never reported as holding without being proved.

Assumptions such as fair delivery are stated on the spec but not yet used by the checker: a
property that needs one is reported disproved, with the path that breaks it.
-/

namespace LeanFM.SessionCtl
open LeanFM.Session
open Lean


/-- The formula as the logic tools read it. -/
def _root_.LeanFM.Session.Prop'.toJson : Prop' → Json
  | .sent l => Json.mkObj [("on", Json.str l)]
  | .terminal => Json.str "stop"
  | .not p => Json.mkObj [("not", p.toJson)]
  | .and p q => Json.mkObj [("and", Json.arr #[p.toJson, q.toJson])]
  | .or p q => Json.mkObj [("or", Json.arr #[p.toJson, q.toJson])]
  | .AG p => Json.mkObj [("always", p.toJson)]
  | .AF p => Json.mkObj [("inevitably", p.toJson)]
  | .EF p => Json.mkObj [("possibly", p.toJson)]
  | .EG p => Json.mkObj [("someAlways", p.toJson)]
  | .allUntil p q => Json.mkObj [("allUntil", Json.arr #[p.toJson, q.toJson])]
  | .someUntil p q => Json.mkObj [("someUntil", Json.arr #[p.toJson, q.toJson])]


/-- The checker's bounds for a protocol's own state graph: Global.stateGraph already stopped at
Conform.graphMaxStates states, so the draft and its model may be as large as that graph. The public
check_ctl tool keeps its smaller bounds for drafts a client sends. -/
def sessionBoundsFor (states : Nat := Conform.graphMaxStates) (formulaNodes : Nat := 65536)
    (truthBytes : Nat := LeanFM.Logic.bounds.maxTruthBytes) : LeanFM.Logic.Bounds :=
  { maxDraftStates := states, maxDraftTransitions := 20 * states,
    maxModelNodes := 20 * states,
    -- a formula is evaluated as its DAG, so the bound counts distinct subformulas (selfhost.session.ctl-scale)
    maxFormulaNodes := formulaNodes, maxTruthBytes := truthBytes, session := true }

def sessionBounds : LeanFM.Logic.Bounds := sessionBoundsFor

/-- session_ctl's bounds for one call: the defaults, changed by the call's `limits`
(selfhost.mcp.limits). -/
def sessionBoundsOf (args : Lean.Json) : LeanFM.Logic.Bounds :=
  let g := LeanFM.CallLimits.get args
  sessionBoundsFor (g "states") (g "formulaNodes") (g "truthBytes")

/-- A CTL formula (the logic tools' JSON) decided over an inline task (their draft form: states,
initial, terminals, transitions): the checker's answer, with `report` naming the path's messages in
order. -/
def checkDraftWith (name : String) (checked : Except String Json) : Except String Json := do
  let answer <- checked
  let reading := (answer.getObjValAs? String "reading").toOption.getD ""
  -- the path in words: the messages in order, and where a lasso repeats
  let evidence := (answer.getObjVal? "evidence").toOption.getD Json.null
  let steps := match evidence.getObjVal? "path" with
    | .ok (.arr a) => a.toList.filterMap fun st => (st.getObjValAs? String "message").toOption
    | _ => []
  let kind := (evidence.getObjValAs? String "kind").toOption.getD "path"
  -- loopsBackTo indexes the path, whose first entry is the start state (no message), so the message
  -- that reached path[i] is steps[i - 1]: the one that comes again after the last
  let loop := match (evidence.getObjValAs? Nat "loopsBackTo").toOption with
    | some 0 => " (then repeats from the start)"
    | some i => if i >= steps.length then " (and stays there)" else s!" (then repeats from {steps.getD (i - 1) ""})"
    | none => ""
  -- a path of no messages is the start itself: say so, rather than an empty report beside a verdict
  let atStart := match evidence.getObjVal? "path" with | .ok (.arr a) => a.size == 1 | _ => false
  let report := if !steps.isEmpty then s!"{kind}: {" -> ".intercalate steps}{loop}"
    else if atStart then s!"{kind}: at the start, before any message"
    -- a claim that some path exists, disproved: no single path shows that, so say how it was decided
    else if kind == "exhaustive" && (answer.getObjValAs? String "verdict").toOption == some "disproved" then
      s!"no path has it: {(evidence.getObjValAs? String "note").toOption.getD "every reachable state was checked"}"
    else ""
  return answer |>.setObjVal! "report" (Json.str report)
    |>.setObjVal! "reading" (Json.str s!"{if reading.startsWith LeanFM.Logic.Assumptions.sentence then LeanFM.Logic.Assumptions.sentence else ""}{name}: {LeanFM.Logic.Assumptions.strip reading}")

/-- One session of a protocol as the logic tools' inline task (their draft form): one transition per
step of Global.stateGraph, with its message, roles and the secret field paths `secretsOf` gives its
label (none unless asked: the secret atom is a question a project's tests ask, not a rule). -/
def _root_.LeanFM.Session.StateGraph.draft (graph : StateGraph) (name : String) (secretsOf : String → List String := fun _ => [])
    (wheresOf : Conform.NextStep → List String := fun _ => []) : Json :=
  let transition (e : String × String × Conform.NextStep) : Json :=
    let (a, b, n) := e
    let secrets := if n.isAct then [] else secretsOf n.label
    -- the where conjuncts its message keeps, for the where atom (selfhost.logic.where-atom)
    let wheres := if n.isAct then [] else wheresOf n
    Json.mkObj ([("src", Json.str a), ("dst", Json.str b), ("message", Json.str n.label), ("from", Json.str n.src)] ++
      (if n.isAct then [] else [("to", Json.str n.dst)]) ++
      (if secrets.isEmpty then [] else [("secrets", Json.arr (secrets.map Json.str).toArray)]) ++
      (if wheres.isEmpty then [] else [("wheres", Json.arr (wheres.map Json.str).toArray)]) ++
      -- a breach message (selfhost.logic.deontic): the atom violated holds after it
      (if n.breach then [("breach", Json.bool true)] else []) ++
      -- who has verified whom (selfhost.session.tls): the atom identified holds after it
      (let who := (if n.verifiedReceiver then ["receiver"] else []) ++ (if n.verifiedSender then ["sender"] else [])
       if who.isEmpty || n.isAct then [] else [("identified", Json.arr (who.map Json.str).toArray)]) ++
      -- what the deployment says of its link (selfhost.transport.plaintext): the atoms onNet and sealed
      (let ls := (if n.onNet then ["onNet"] else []) ++ (if n.sealed then ["sealed"] else [])
       if ls.isEmpty || n.isAct then [] else [("link", Json.arr (ls.map Json.str).toArray)]))
  Json.mkObj [("id", Json.str name), ("states", Json.arr (graph.states.map Json.str).toArray),
    ("initial", "s0"), ("terminals", Json.arr (graph.terminals.map Json.str).toArray),
    ("transitions", Json.arr (graph.edges.map transition).toArray)]

/-- The same, from the protocol: its state graph, then the draft of it, with the graph's size. -/
def _root_.LeanFM.Session.Global.draft (g : Global String) (name : String) (secretsOf : String → List String := fun _ => [])
    (maxStates : Nat := Conform.graphMaxStates) (wheresOf : Conform.NextStep → List String := fun _ => []) : Except String (Json × Nat) := do
  let graph ← g.stateGraph maxStates
  return (graph.draft name secretsOf wheresOf, graph.states.length)

/-- The draft with one role down from wherever it may crash (selfhost.mcp.logic.assumptions-dropped):
a step `crashed R` from every state some path of which still has a step R sends or receives, into a
copy of that state in which R is down. In the copies R sends nothing and takes no local step, a
message to R is the step `lost M` (sent by its sender, received by no one), every other step is
kept with what it carries, and a copy may stop where its original may. The crash step is the
environment's (Logic.Model.environment): no role owns it and none sees it. States are found by one
backward walk, so this is linear in the draft; each crashed role doubles it at most. -/
def withCrash (allowed : List String → Bool) (draft : Json) (r : String) : Json := Id.run do
  let ts : Array Json := match draft.getObjVal? "transitions" with | .ok (.arr a) => a | _ => #[]
  let str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let strs (k : String) : Array Json := match draft.getObjVal? k with | .ok (.arr a) => a | _ => #[]
  let mut preds : Std.HashMap String (Array String) := {}
  for t in ts do
    preds := preds.insert (str t "dst") ((preds.getD (str t "dst") #[]).push (str t "src"))
  -- the states from which R still takes part: sources of R's steps and everything that reaches one
  let mut seen : Std.HashSet String := {}
  let mut stack : Array String := (ts.filter fun t => str t "from" == r || str t "to" == r).map (str · "src")
  while stack.size > 0 do
    let x := stack.back!
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    stack := stack ++ (preds.getD x #[])
  let down (x : String) : String := s!"{x}|{r} down"
  let renamed (t : Json) : Json := t.setObjVal! "src" (Json.str (down (str t "src"))) |>.setObjVal! "dst" (Json.str (down (str t "dst")))
  -- an assumption about which roles are down together keeps only the steps into states it allows,
  -- which removes crash steps and nothing else: the copies of a step keep its roles' down set
  let ok (x : String) : Bool := allowed (LeanFM.Logic.Model.downsOf x)
  let mut copies : Array Json := #[]
  for t in ts do
    if str t "from" == r then continue
    if !ok (down (str t "dst")) then continue
    if str t "to" == r then
      copies := copies.push (Json.mkObj [("src", Json.str (down (str t "src"))), ("dst", Json.str (down (str t "dst"))),
        ("message", Json.str s!"lost {str t "message"}"), ("from", Json.str (str t "from"))])
    else copies := copies.push (renamed t)
  let states := strs "states"
  let mut crashes : Array Json := #[]
  for x in states do
    if let some x := x.getStr?.toOption then
      if seen.contains x && ok (down x) then
        crashes := crashes.push (Json.mkObj [("src", Json.str x), ("dst", Json.str (down x)), ("message", Json.str s!"crashed {r}"),
          ("from", Json.str LeanFM.Logic.Model.environment)])
  let downs (a : Array Json) : Array Json := a.filterMap fun x => x.getStr?.toOption.map (Json.str ∘ down)
  return draft.setObjVal! "states" (Json.arr (states ++ downs states))
    |>.setObjVal! "terminals" (Json.arr (strs "terminals" ++ downs (strs "terminals")))
    |>.setObjVal! "transitions" (Json.arr (ts ++ crashes ++ copies))

/-- The protocol with each message of `lost` able to be lost (selfhost.mcp.logic.assumptions-dropped):
`lost` names labels (every message with that label) or a message's own name (its `a1:`, that one
alone). Every such M becomes a choice nobody makes, M with what follows it, or the environment's step
`lost M` followed by `join 1 of` no branches, which has no step and never finishes. So the thread M
was in stalls there, and nothing else changes: a parallel or join block's other branches go on, and
a join may still finish on its other branches. -/
partial def _root_.LeanFM.Session.Global.losing (lost : List String) : Global String → Global String
  | .msg i k =>
    let k := k.losing lost
    if lost.contains i.label || i.id.any lost.contains then
      .choice [.msg i k, .act LeanFM.Logic.Model.environment s!"lost {i.label}" (.join 1 [] .done)] .done
    else .msg i k
  | .act r l k => .act r l (k.losing lost)
  | .choice bs k => .choice (bs.map (·.losing lost)) (k.losing lost)
  | .par bs k => .par (bs.map (·.losing lost)) (k.losing lost)
  | .join n bs k => .join n (bs.map (·.losing lost)) (k.losing lost)
  | .loop n b => .loop n (b.losing lost)
  | .var n => .var n
  | .sessions b k => .sessions (b.losing lost) (k.losing lost)
  | .box n b k => .box n (b.losing lost) (k.losing lost)
  | .done => .done

/-- The draft with the crash steps an entry's allowing adds (selfhost.mcp.logic.assumptions-dropped):
each crashed role down from wherever it may crash (withCrash, composed: one copy per set of roles
down). `allowed` says which sets of roles may be down together (an entry's assuming); a crash into
any other set is left out. Lost messages are in the protocol before its draft is made (Global.losing). -/
def withDrops (draft : Json) (crashed : List String) (allowed : List String → Bool := fun _ => true) : Json :=
  crashed.foldl (withCrash allowed) draft

def checkDraft (name : String) (draft formula : Json) (b : LeanFM.Logic.Bounds := sessionBounds) : Except String Json :=
  checkDraftWith name (LeanFM.Logic.checkCtl {} (Json.mkObj [("task", draft), ("formula", formula)]) b)

/-- Several formulas over one state graph, its checker model built once (Logic.checkCtlMany); each
answer is the one checkFormulaOn gives alone. -/
def checkFormulasOn (name : String) (draft : Json) (states : Nat) (formulas : List Json)
    (b : LeanFM.Logic.Bounds := sessionBounds) : List (Except String Json) :=
  match LeanFM.Logic.checkCtlMany {} draft formulas b with
  | .error e => formulas.map fun _ => .error e
  | .ok rs => rs.map fun r => (checkDraftWith name r).map (·.setObjVal! "states" (toJson states))

/-- checkFormula over a state graph already built (selfhost.mcp.model-token reuses one). -/
def checkFormulaOn (name : String) (draft : Json) (states : Nat) (formula : Json)
    (b : LeanFM.Logic.Bounds := sessionBounds) : Except String Json := do
  let answer ← checkDraft name draft formula b
  return answer.setObjVal! "states" (toJson states)

/-- A CTL formula (the logic tools' JSON) decided over one session of a protocol: the checker's
answer, with `report` naming the path's messages in order and `states` the graph's size. -/
def _root_.LeanFM.Session.Global.checkFormula (g : Global String) (name : String) (formula : Json)
    (secretsOf : String → List String := fun _ => []) (b : LeanFM.Logic.Bounds := sessionBounds)
    (wheresOf : Conform.NextStep → List String := fun _ => []) : Except String Json := do
  let (draft, states) ← g.draft name secretsOf b.maxDraftStates wheresOf
  checkFormulaOn name draft states formula b



/-- Several formulas over one session, the state graph built once; each answer as checkFormula's,
or the error that formula gave. -/
def _root_.LeanFM.Session.Global.checkFormulas (g : Global String) (name : String) (formulas : List Json)
    (secretsOf : String → List String := fun _ => []) (b : LeanFM.Logic.Bounds := sessionBounds) : Except String (List (Except String Json)) := do
  let (draft, states) ← g.draft name secretsOf b.maxDraftStates
  -- one graph and one checker model for every formula (checkFormulasOn)
  return checkFormulasOn name draft states formulas b

variable {R : Type} [DecidableEq R] [ToString R]

/-- Each property with its verdict: `proved`, `disproved` (with the path in `report`), or the reason
it was not checked. -/
def _root_.LeanFM.Session.Spec.verdicts (s : Spec R) (name : String := "the protocol") : List (Prop' × String × String) :=
  let g := s.global.mapRoles toString
  s.properties.map fun p =>
    match g.checkFormula name p.toJson with
    | .ok a =>
      let verdict := (a.getObjValAs? String "verdict").toOption.getD "unknown"
      -- a list of verdicts states the assumptions once, not on every line
      let reading := LeanFM.Logic.Assumptions.strip ((a.getObjValAs? String "reading").toOption.getD "")
      let report := (a.getObjValAs? String "report").toOption.getD ""
      (p, verdict, if report.isEmpty then reading else s!"{reading}; {report}")
    | .error e => (p, "not checked", e)

/-- Everything wrong with the spec: the structural issues, and every property that is not proved. -/
def _root_.LeanFM.Session.Spec.check (s : Spec R) (name : String := "the protocol") : List String :=
  s.issues ++ (s.verdicts name).filterMap fun (_, verdict, why) =>
    if verdict == "proved" then none
    else if verdict == "disproved" then some s!"property disproved: {why}"
    else some s!"property not checked ({verdict}): {why}"

end LeanFM.SessionCtl
