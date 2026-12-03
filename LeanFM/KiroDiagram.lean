import LeanFM.KiroView
import LeanFM.OpenSpecDecide

/-! # kiro_diagram: a Kiro spec drawn (clause selfhost.requirements.kiro.diagram)

Two drawings from kiro_check's answer, built from the same shapes as session_diagram so the session
view and the book draw them alike in both themes:

- criteria: the protocol's sequence diagram with each message a criterion names tagged at its right
  (`N.k when`, `N.k then`), coloured by verdict and written in words in the legend; with a disproved
  criterion named, the rows of its counterexample boxed and numbered in order.
- trace: requirements, their criteria and the tasks, with each `_Requirements:_` edge; a missing
  criterion is a dashed box and an edge from a ticked task to a criterion not proved is a dashed
  finding.

A verdict is never shown by colour alone: every box and legend line says it in words. -/

namespace LeanFM.KiroDiagram
open Lean LeanFM.Session

def get (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def arr (j : Json) (k : String) : List Json := (((j.getObjValD k).getArr?).toOption.getD #[]).toList
def strs (j : Json) (k : String) : List String := (arr j k).filterMap (·.getStr?.toOption)

/-- The ink of a verdict: proved blue, disproved amber, anything else muted. The words say it too. -/
def inkOf (verdict : String) : Ink :=
  if verdict == "proved" then .arrow else if verdict == "disproved" then .frame else .muted

def charW : Nat := 7

/-- Cut a text to `n` characters, marking the cut. -/
def clip (s : String) (n : Nat) : String := if s.length ≤ n then s else (s.take (n - 1)).toString ++ "…"

/-- The rows of `path`, matched in order: each message to the first row below the last one matched
that carries it. Returns the rows found and the first message with no row, if any. -/
def matchPath (rows : List Diagram.Row) (path : List String) : List Diagram.Row × Option String := Id.run do
  let mut out : Array Diagram.Row := #[]
  let mut lastY := 0
  for m in path do
    match rows.find? (fun r => !r.isAct && r.label == m && (out.isEmpty || r.y > lastY)) with
    | some r => out := out.push r; lastY := r.y
    | none => return (out.toList, some m)
  return (out.toList, none)

/-- The criteria drawing over a protocol's diagram model. `crit` is kiro_check's criteria of one spec;
`focus` a disproved criterion whose path is boxed. Returns the model and what the reading adds. -/
def criteriaModel (m : DiagramModel) (crit : List Json) (focus : Option Json)
    (strike : Option (List Json × String) := none) : DiagramModel × String := Id.run do
  let rows := m.steps.toList.filter (!·.isAct)
  let laneR := (m.lanes.map (·.2)).foldl max 0
  -- the tags start right of everything drawn (frames and activation bars reach past the last lifeline),
  -- so no tag sits on a frame's border
  let rightmost := m.shapes.foldl (fun r sh => match sh with
    | .rect _ x _ w _ _ _ _ => max r (x + w)
    | .line _ x1 _ x2 _ _ _ _ _ => max r (max x1 x2)
    | _ => r) laneR
  let x0 := rightmost + 24
  let guideFrom := rightmost + 6
  -- a row the strategy drops: its message sent by the role that drops it (selfhost.requirements.game.diagram)
  let droppedBy (r : Diagram.Row) : Option String := match strike with
    | some (ds, _) => (ds.find? fun d => get d "drops" == r.label && get d "role" == r.src).map (get · "role")
    | none => none
  let tagsOf (r : Diagram.Row) : List (String × Ink) :=
    (crit.flatMap fun c =>
      (if get c "trigger" == r.label then [(s!"{get c "id"} when", inkOf (get c "verdict"))] else []) ++
      (if get c "response" == r.label then [(s!"{get c "id"} then", inkOf (get c "verdict"))] else [])) ++
    (match droppedBy r with | some role => [(s!"dropped by {role}", Ink.muted)] | none => [])
  let widest := rows.foldl (fun w r => max w ((tagsOf r).foldl (fun a (t, _) => a + t.length * charW + 12) 0)) 0
  let mut shapes : Array Shape := m.shapes
  -- the counterexample's rows, boxed and numbered first so the arrows stay on top
  let mut note := ""
  let mut legendFocus : List String := []
  if let some f := focus then
    let path := strs f "path"
    let (found, missing) := matchPath rows path
    -- each message boxed around its own arrow and label, between its lifelines, so a box crosses no frame
    -- header and no other box; its step number stands just left of it
    let laneAt (role : String) : Nat := (m.lanes.lookup role).getD 0
    let boxes := found.zipIdx.flatMap fun (r, i) =>
      let (a, b) := (laneAt r.src, laneAt r.dst)
      let lo := (min a b) - min (min a b) 16
      let hi := if a == b then a + 120 else max a b + 16
      let top := r.y - min r.y 20
      [Shape.rect "cx" lo top (hi - lo) (r.bottom + 6 - top) 6 .none .frame,
       Diagram.text (lo - min lo 10) (r.y + 4) s!"{i + 1}" "end" .frame 13 true "cx-step"]
    shapes := shapes ++ boxes.toArray
    legendFocus := [s!"Boxed: the counterexample to {get f "id"}, {" -> ".intercalate path}: on this run, {get f "response"} never follows."]
    note := match missing with
      | some x => s!"; the path message {x} has no row in the diagram, so the boxes stop before it"
      | none => s!"; the {found.length} row{if found.length == 1 then "" else "s"} of {get f "id"}'s counterexample {if found.length == 1 then "is" else "are"} boxed in order"
  -- the dropped rows, struck through: a wide dashed grey band over the arrow and a cross at its middle
  let laneX (role : String) : Nat := (m.lanes.lookup role).getD 0
  for r in rows do
    if (droppedBy r).isSome then
      let (a, b) := (laneX r.src, laneX r.dst)
      let (lo, hi) := (min a b, max a b)
      shapes := shapes ++ #[Shape.line "struck" lo r.y hi r.y .muted "7" "8 5" false,
        Diagram.text ((lo + hi) / 2) (r.y + 5) "×" "middle" .muted 15 true "struck-mark"]
  -- the tags, each row's in a line at the right, with a guide back to the rightmost lifeline
  for r in rows do
    let tags := tagsOf r
    if tags.isEmpty then continue
    shapes := shapes.push (Shape.line "guide" guideFrom r.y (x0 - 8) r.y .muted "1" "2 4" false)
    let mut x := x0
    for (t, k) in tags do
      shapes := shapes.push (Diagram.text x (r.y + 4) t "start" k 12 true "tag")
      x := x + t.length * charW + 12
  -- the legend: every criterion with its verdict in words
  let lines := (crit.map fun c =>
    let f := match c.getObjValD "formula" with | .str f => f | _ => s!"no formula: {get c "report"}"
    s!"{get c "id"} {get c "verdict"}: {f}") ++ legendFocus ++ (match strike with | some (_, l) => [l] | none => [])
  let width := max (x0 + widest + 10) (lines.foldl (fun w l => max w (l.length * charW + 40)) 0)
  let legend := lines.zipIdx.map fun (l, i) =>
    let c := crit[i]?
    Diagram.text 20 (m.height + 18 + i * 20) l "start" (match c with | some c => inkOf (get c "verdict") | none => .frame) 12 false "legend"
  return ({ m with width, height := m.height + 20 + lines.length * 20, shapes := shapes ++ legend.toArray }, note)

/-- A dashed rectangle, for a criterion a task names that does not exist. -/
def dashedBox (x y w h : Nat) : Shape := .path "missing" s!"M{x} {y} h{w} v{h} h-{w} z" .none .frame "5 4" false

/-- The trace drawing of one spec from kiro_check's answer. -/
def traceModel (spec : Json) (findings : List String) : DiagramModel := Id.run do
  let game := spec.getObjValD "game"
  let cores : List (List String) := match (game.getObjValD "cores").getArr? with
    | .ok a => a.toList.map fun c => (c.getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
    | .error _ => []
  let players := ((game.getObjValD "system").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  let alone := (game.getObjValD "alone").getArr?.toOption.getD #[]
  let defeated := alone.toList.filterMap fun a => if (a.getObjValAs? Bool "realizable").toOption == some false then some (get a "id") else none
  let badgeOf (id : String) : Option String :=
    match ((cores.filter (·.length > 1)).zipIdx.find? fun (c, _) => c.contains id) with
    | some (_, i) => some s!"core {i + 1}"
    | none => if defeated.contains id then some "environment" else none
  let crit := arr spec "criteria"
  let tasks := arr spec "tasks"
  let external := arr spec "external"
  let known := crit.map (get · "id")
  let ext := external.map (get · "id")
  let refs := (tasks.flatMap (strs · "requirements")).eraseDups
  let missing := refs.filter fun r => !known.contains r && !ext.contains r
  let rowH := 50
  let boxH := 38
  let (xr, wr, xc, wc, xt, wt) := (20, 200, 290, 250, 610, 300)
  let critIds := known ++ ext ++ missing
  let yC (i : Nat) := 40 + i * rowH
  let yOf (id : String) : Nat := yC ((critIds.idxOf id))
  let mut shapes : Array Shape := #[
    Diagram.text (xr + wr / 2) 22 "requirements" "middle" .muted 12 true,
    Diagram.text (xc + wc / 2) 22 "criteria (inside their requirement)" "middle" .muted 12 true,
    Diagram.text (xt + wt / 2) 22 "tasks (cite criteria)" "middle" .muted 12 true]
  -- requirements span their criteria
  let reqs := (crit.map fun c => (get c "requirement", get c "title")).eraseDups
  for (n, title) in reqs do
    let ids := (crit.filter (get · "requirement" == n)).map (get · "id")
    let top := yOf ids.head!
    let bot := yOf ids.getLast! + boxH
    shapes := shapes ++ #[Shape.rect "req" xr top wr (bot - top) 4 .actFill .fg,
      Diagram.text (xr + 10) (top + 16) (clip s!"Requirement {n}" 26) "start" .fg 12 true,
      Diagram.text (xr + 10) (top + 32) (clip title 26) "start" .muted 11]
    for id in ids do
      shapes := shapes.push (Shape.line "edge" (xr + wr) (yOf id + boxH / 2) xc (yOf id + boxH / 2) .line "1.5" "" false)
  -- criteria with their verdicts in words
  for c in crit do
    let y := yOf (get c "id")
    let k := inkOf (get c "verdict")
    shapes := shapes ++ #[Shape.rect "crit" xc y wc boxH 4 .actFill k,
      Diagram.text (xc + 10) (y + 16) s!"{get c "id"} {get c "verdict"}" "start" k 12 true,
      Diagram.text (xc + 10) (y + 31) (clip (if (get c "trigger").isEmpty then get c "report" else s!"{get c "pattern"}: {get c "trigger"} → {get c "response"}") 33) "start" .muted 11]
  -- the game's badges, over the boxes they mark
  for c in crit do
    if let some badge := badgeOf (get c "id") then
      let y := yOf (get c "id")
      shapes := shapes ++ #[Shape.rect "badge" (xc + wc - 8 * badge.length - 14) (y + 4) (8 * badge.length + 8) 16 8 .bg .frame,
        Diagram.text (xc + wc - 10 - 4 * badge.length) (y + 16) badge "middle" .frame 11 true "badge"]
  -- a main-spec scenario a change's task names: solid, its verdict in words, marked main spec
  for e in external do
    let y := yOf (get e "id")
    let k := inkOf (get e "verdict")
    shapes := shapes ++ #[Shape.rect "external" xc y wc boxH 4 .bg k,
      Diagram.text (xc + 10) (y + 16) s!"{get e "id"} {get e "verdict"}" "start" k 12 true,
      Diagram.text (xc + 10) (y + 31) (clip s!"main spec: {get e "title"}" 33) "start" .muted 11]
  for id in missing do
    let y := yOf id
    shapes := shapes ++ #[dashedBox xc y wc boxH, Diagram.text (xc + 10) (y + 23) s!"{id} missing" "start" .frame 12 true]
  -- tasks, one per row, with their edges; a ticked task over a criterion not proved is a finding
  let verdictOf (id : String) := ((crit ++ external).find? (get · "id" == id)).map (get · "verdict")
  let mut nFind := 0
  for (t, i) in tasks.zipIdx do
    let y := yC i
    let done := (t.getObjValAs? Bool "done").toOption.getD false
    shapes := shapes ++ #[Shape.rect "task" xt y wt boxH 4 .actFill .fg,
      Diagram.text (xt + 10) (y + 23) (clip s!"{if done then "[x]" else "[ ]"} {get t "text"}" 40) "start" .fg 12]
    for ref in strs t "requirements" do
      let bad := done && verdictOf ref != some "proved"
      if bad then nFind := nFind + 1
      shapes := shapes.push (Shape.line (if bad then "finding" else "edge") xt (y + boxH / 2) (xc + wc) (yOf ref + boxH / 2)
        (if bad then .frame else .line) (if bad then "2.5" else "1.5") (if bad then "6 4" else "") false)
  let rowsN := max critIds.length tasks.length
  let bottom := 40 + rowsN * rowH
  let who := " and ".intercalate players
  let gameLines := ((cores.filter (·.length > 1)).zipIdx).map (fun (c, i) =>
      s!"core {i + 1}: {", ".intercalate c} conflict; no choice {who} can make satisfies them together, though each smaller set can be") ++
    (if defeated.isEmpty then [] else [s!"environment: {", ".intercalate defeated} cannot be made to hold by {who} alone; the other roles' choices defeat it"]) ++
    (if game == Json.null then [] else [s!"game: {get game "reading"}"])
  let lines := ["Nesting and citing: a requirement box spans the criteria written inside it; a task's edges are the criteria its _Requirements:_ line cites."] ++
    [s!"Dashed amber edges: a ticked task over a criterion that is not proved ({nFind}); dashed box: a criterion a task names that does not exist."] ++
    gameLines ++ findings.map ("finding: " ++ ·)
  let width := max (xt + wt + 20) (lines.foldl (fun w l => max w (l.length * charW + 40)) 0)
  let legend := lines.zipIdx.map fun (l, i) => Diagram.text 20 (bottom + 10 + i * 20) l "start" (if i == 0 then .muted else .frame) 12 false "legend"
  return { width, height := bottom + 20 + lines.length * 20, shapes := shapes ++ legend.toArray }

/-- The drawing in words, for a reader who cannot see it (no commas: the book's alt text is a
key-value argument). -/
def altText (view : String) (spec : Json) (focus : Option Json) : String :=
  let crit := arr spec "criteria"
  let words := crit.map fun c =>
    if (get c "trigger").isEmpty then s!"{get c "id"} {get c "verdict"} ({get c "report"})"
    else s!"{get c "id"} {get c "verdict"} ({get c "trigger"} then {get c "response"})"
  let base := if view == "trace" then s!"Trace of spec {get spec "feature"}: requirements to criteria to tasks; "
    else s!"Sequence diagram of the protocol with the criteria of spec {get spec "feature"} tagged on their messages; "
  let f := match focus with | some f => s!"; boxed the counterexample to {get f "id"}: {" then ".intercalate (strs f "path")}" | none => ""
  (base ++ "; ".intercalate words ++ f ++ ".").replace "," ""

def svgOf (m : DiagramModel) (t : DiagramTheme) : String := m.svg t

/-- The protocol text kiro_check read, read again for the drawing. -/
def protocolText (project file : String) : IO (Option String) := do
  let ps ← ProjectView.projects
  match ps.find? (·.name == project) with
  | some p => return (← OpenSpecView.readText p file).map (·.1)
  | none => return none

/-- One spec of a checked answer (kiro_check's, or openspec_check's with file) drawn: `tool` names the
answer. -/
def drawFrom (tool : String) (body spec : Json) (args : Json) : IO (Except String (String × Json)) := do
  let view := (args.getObjValAs? String "view").toOption.getD "criteria"
  if view != "criteria" && view != "trace" then return .error s!"view {view} is not criteria or trace"
  let crit := arr spec "criteria"
  let mut focus : Option Json := none
  if let some id := (args.getObjValAs? String "criterion").toOption then
    let some c := crit.find? (get · "id" == id)
      | return .error s!"criterion {id} is not one of {", ".intercalate (crit.map (get · "id"))}"
    if get c "verdict" != "disproved" then
      return .error s!"criterion {id} is {get c "verdict"}, so it has no counterexample to draw"
    focus := some c
  let theme := SessionTools.themeOf args
  let mut model : DiagramModel := { width := 0, height := 0, shapes := #[] }
  let mut note := ""
  if view == "trace" then
    let fs := (strs body "findings").filter fun f => f.startsWith s!"{get spec "feature"}:" || f.startsWith s!"change {get spec "feature"}:"
    model := traceModel spec fs
  else
    -- the protocol this area or feature was decided over (its own, when it is named for one)
    let file := if (get spec "protocolFile").isEmpty then get body "file" else get spec "protocolFile"
    let some lean ← protocolText (get body "project") file
      | return .error s!"file {file} could not be read again"
    let pname := if (get spec "protocolName").isEmpty then (args.getObjValAs? String "protocolName").toOption else some (get spec "protocolName")
    let protoArgs := Json.mkObj ([("lean", Json.str lean)] ++
      (match pname with | some n => [("protocolName", Json.str n)] | none => []))
    match SessionTools.parseProtocol protoArgs with
    | .error e => return .error e
    | .ok p =>
      let game := spec.getObjValD "game"
      let players := " and ".intercalate (((game.getObjValD "system").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption))
      let aloneOf (id : String) := ((game.getObjValD "alone").getArr?.toOption.getD #[]).find? (get · "id" == id)
      let strike : Option (List Json × String) := match focus.bind (fun f => aloneOf (get f "id")) with
        | some a =>
          if (a.getObjValAs? Bool "realizable").toOption == some true then
            some ((((a.getObjValD "strategy").getArr?).toOption.getD #[]).toList,
              s!"Struck through: what {players} drops so that {get a "id"} holds alone: {get a "how"}.")
          else none
        | none =>
          if (game.getObjValAs? Bool "realizable").toOption == some true then
            some ((((game.getObjValD "strategy").getArr?).toOption.getD #[]).toList,
              s!"Struck through: what {players} drops so that every criterion holds; {get game "reading"}.")
          else none
      let (m, n) := criteriaModel (SessionTools.annotatedModel p) crit focus strike
      model := m; note := n ++ (match strike with | some (ds, _) => s!"; {ds.length} message{if ds.length == 1 then "" else "s"} struck as dropped by {players}" | none => "")
  let proved := (crit.filter (get · "verdict" == "proved")).length
  let over := if (get spec "protocolName").isEmpty then get body "protocol" else get spec "protocolName"
  let reading := s!"{get spec "feature"} over {over}: {view} drawing of {crit.length} {if crit.length == 1 then "criterion" else "criteria"}, {proved} proved{note}"
  let alt := altText view spec focus
  -- the messages the drawing is about, so the session view opens the frames around them and lights them
  let named := (crit.flatMap fun c => [get c "trigger", get c "response"]).filter (!·.isEmpty)
  let labels := match focus with | some f => (strs f "path" ++ [get f "response"]).eraseDups | none => named.eraseDups
  return .ok (reading ++ "\n" ++ alt, Json.mkObj [("tool", Json.str tool), ("verdict", "drawn"), ("reading", Json.str reading),
    ("alt", Json.str alt), ("feature", spec.getObjValD "feature"), ("view", Json.str view),
    ("labels", toJson (if view == "trace" then [] else labels)),
    ("svg", Json.str (svgOf model theme)), ("diagram", SessionTools.modelJson model)])

/-- kiro_diagram: a Kiro spec of kiro_check's answer, by feature (the first unless named). -/
def answer (args : Json) : IO (Except String (String × Json)) := do
  let body ← match ← KiroView.answer args with
    | .error e => return .error e
    | .ok (_, b) => pure b
  let specs := arr body "specs"
  let feature := (args.getObjValAs? String "feature").toOption
  let spec? := match feature with | some f => specs.find? (get · "feature" == f) | none => specs.head?
  let some spec := spec?
    | return .error (match feature with
        | some f => s!"feature {f} is not one of {", ".intercalate (specs.map (get · "feature"))}"
        | none => s!"{get body "dir"} has no Kiro spec")
  drawFrom "kiro_diagram" body spec args

/-- openspec_diagram: an area of openspec_check's answer with file (the first unless named), or an open
change's scenarios (clause selfhost.requirements.openspec.scenarios). -/
def openspecAnswer (args : Json) : IO (Except String (String × Json)) := do
  if (args.getObjValAs? String "file").toOption.isNone then
    return .error "openspec_diagram needs file, the protocol file the scenarios speak of"
  let body ← match ← OpenSpecDecide.answer args with
    | .error e => return .error e
    | .ok (_, b) => pure b
  let (specs, key, what) := match (args.getObjValAs? String "change").toOption with
    | some c => (arr body "changeSpecs", some c, "open change")
    | none => (arr body "specs", (args.getObjValAs? String "area").toOption, "area")
  let spec? := match key with | some k => specs.find? (get · "feature" == k) | none => specs.head?
  let some spec := spec?
    | return .error (match key with
        | some k => s!"{what} {k} is not one of {", ".intercalate (specs.map (get · "feature"))}"
        | none => s!"{get body "dir"} has no {what} with scenarios")
  drawFrom "openspec_diagram" body spec args

end LeanFM.KiroDiagram
