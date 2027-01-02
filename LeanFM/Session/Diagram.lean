import LeanFM.Session.Global

/-!
# Interaction diagrams drawn from session types (clause selfhost.session.diagram)

`Global.diagram` draws any global type as a standard UML sequence diagram. Every construct has
one notation, so a diagram is a view of the protocol, never a separate drawing:

| protocol                         | diagram                                                    |
|----------------------------------|------------------------------------------------------------|
| `x: L from A to B`               | solid arrow A → B labelled `x: L`                          |
| `... cause y` reaching a call B → A | dotted arrow (round dots): the reply to that call; requests are solid, frame dividers dashed |
| `where e`                        | `[e]` under the arrow                                      |
| `route "POST /orders"`, `status 201` | `· POST /orders`, `· 201` after the label              |
| a request and its responses      | an activation bar on the callee, request to last response  |
| `L at A`                         | action box on A's lifeline                                 |
| `choice { } or { }`              | `choice` frame; its decider sends every branch's first arrow; captioned `race` when none does |
| `parallel { } and { }`                | `parallel` frame with dashed dividers                           |
| `join k of { } and { }`          | `parallel` frame captioned `any k of n`                         |
| `loop N { ... continue N; }`      | `loop N` frame; `continue N` drawn as `↻ continue N`              |
| `accept { }`                   | `accept` frame captioned `one session per request` (or `one session per x.f` when keyed), around one instance |
| `include P ...`                  | `ref P` frame around P's steps                             |

Negative requirements: no construct is dropped (each has an element the tests look for); no arrow
is drawn that is not a message of the protocol (arrows are emitted only from `msg`); every label,
guard and role name is escaped, so protocol text cannot inject markup.
-/

namespace LeanFM.Session

structure DiagramTheme where
  bg : String
  fg : String
  line : String
  arrow : String
  frame : String
  muted : String
  actFill : String
  /-- crash marks, down lifelines and lost messages (selfhost.mcp.protocol-view.crash) -/
  crash : String := "#f87171"
  /-- a property holding at a machine node (selfhost.mcp.protocol-view.handler-properties) -/
  good : String := "#4ade80"

def DiagramTheme.dark : DiagramTheme :=
  { bg := "#111111", fg := "#e5e7eb", line := "#4b5563", arrow := "#93c5fd", frame := "#fbbf24"
    muted := "#9ca3af", actFill := "#1f2937" }

def DiagramTheme.light : DiagramTheme :=
  { bg := "#ffffff", fg := "#111827", line := "#9ca3af", arrow := "#1d4ed8", frame := "#b45309"
    muted := "#4b5563", actFill := "#f3f4f6", crash := "#dc2626", good := "#15803d" }

def diagramEscape (s : String) : String :=
  String.join <| s.toList.map fun c =>
    if c == '&' then "&amp;" else if c == '<' then "&lt;"
    else if c == '>' then "&gt;" else if c == '"' then "&quot;" else c.toString

/-- A colour by role, resolved by a theme: the SVG renderer and the MCP view each map it to their
own palette, so the same drawing reads in dark and light. -/
inductive Ink where
  | none | bg | fg | line | arrow | frame | muted | actFill | crash
  deriving DecidableEq, Repr

def Ink.name : Ink → String
  | .none => "none" | .bg => "bg" | .fg => "fg" | .line => "line" | .arrow => "arrow"
  | .frame => "frame" | .muted => "muted" | .actFill => "actFill" | .crash => "crash"

def DiagramTheme.ink (t : DiagramTheme) : Ink → String
  | .none => "none" | .bg => t.bg | .fg => t.fg | .line => t.line | .arrow => t.arrow
  | .frame => t.frame | .muted => t.muted | .actFill => t.actFill | .crash => t.crash

/-- One drawn element. A diagram is a list of these, so it can be written out as SVG text or handed
to a view as data that the view turns into SVG elements itself, never as markup. -/
inductive Shape where
  | rect (cls : String) (x y w h rx : Nat) (fill stroke : Ink)
  | line (cls : String) (x1 y1 x2 y2 : Nat) (stroke : Ink) (width dash : String) (arrow : Bool)
  | path (cls : String) (d : String) (fill stroke : Ink) (dash : String) (arrow : Bool)
  | text (cls : String) (x y : Nat) (anchor : String) (fill : Ink) (size : Nat) (bold : Bool)
      (content : String)
  deriving Repr

namespace Shape

/-- Messages are drawn thicker than frames, lifelines and dividers, so an arrow stays legible
where it passes a frame's edge. -/
def arrowWidth : String := "2.5"

/-- A reply's stroke: round dots, distinct from the dashes of frame dividers and lifelines, so a
response is never mistaken for a line a choice or parallel frame draws. -/
def replyDash : String := "1 6"

private def clsAttr (c : String) : String := if c == "" then "" else s!" class=\"{c}\""
private def dashAttr (d : String) : String :=
  if d == "" then "" else s!" stroke-dasharray=\"{d}\"" ++ (if d == replyDash then " stroke-linecap=\"round\"" else "")
private def headAttr (a : Bool) (muted : Bool := false) : String :=
  if a then s!" marker-end=\"url(#{if muted then "headMuted" else "head"})\"" else ""

def svg (t : DiagramTheme) : Shape → String
  | .rect c x y w h rx fill stroke =>
      s!"<rect{clsAttr c} x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\"" ++
      (if rx == 0 then "" else s!" rx=\"{rx}\"") ++ s!" fill=\"{t.ink fill}\" stroke=\"{t.ink stroke}\"/>"
  | .line c x1 y1 x2 y2 stroke width dash arrow =>
      s!"<line{clsAttr c} x1=\"{x1}\" y1=\"{y1}\" x2=\"{x2}\" y2=\"{y2}\" stroke=\"{t.ink stroke}\"" ++
      (if width == "" then "" else s!" stroke-width=\"{width}\"") ++ dashAttr dash ++ headAttr arrow (stroke == .muted) ++ "/>"
  | .path c d fill stroke dash arrow =>
      s!"<path{clsAttr c} d=\"{d}\" fill=\"{t.ink fill}\" stroke=\"{t.ink stroke}\"" ++
      (if arrow then s!" stroke-width=\"{arrowWidth}\"" else "") ++ dashAttr dash ++ headAttr arrow (stroke == .muted) ++ "/>"
  | .text c x y anchor fill size bold content =>
      -- a halo in the background colour, so a lifeline or frame edge never cuts through letters
      -- (text inside a filled box, a role's name or an action, needs none)
      s!"<text x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\" fill=\"{t.ink fill}\" font-size=\"{size}\"" ++
      (if c == "boxed" then "" else s!" stroke=\"{t.bg}\" stroke-width=\"4\" stroke-linejoin=\"round\" paint-order=\"stroke\"") ++
      (if bold then " font-weight=\"bold\"" else "") ++ clsAttr c ++ s!">{diagramEscape content}</text>"

end Shape

namespace Diagram

/-- One drawn row: an arrow or an action box (clause selfhost.session.diagram.folds). `top` is the
cursor before the row, `y` its arrow (or box), `bottom` the cursor after its label, guard and note.
`scope` names the branch or body it was drawn in; `answers` the request a reply answers. -/
structure Row where
  id      : Option String
  label   : String
  status  : Option Nat
  src     : String
  dst     : String
  top     : Nat
  y       : Nat
  bottom  : Nat
  scope   : Nat
  answers : Option String
  isAct   : Bool
  /-- the group the row's message points to (Interaction.group); for an event, the group drawn around
  it (selfhost.session.group) -/
  group   : Option String := none
  deriving Repr, Inhabited

/-- A call the view can fold: a request and the last reply to it in the same scope, with what lies
between them. Folding is drawing only: these are read from the rows, never fed back into a check. -/
structure Fold where
  request  : String
  caller   : String
  callee   : String
  reqLabel : String
  /-- The responses' labels with their statuses, in drawing order, joined by ` | `. -/
  resLabel : String
  top      : Nat
  y        : Nat
  bottom   : Nat
  depth    : Nat
  roles    : List String
  deriving Repr

/-- A group's bracket (selfhost.session.group): its name, its frame's top, whether the view may fold
it (no parallel, join or sessions frame around it, so nothing interleaves with its steps), and,
when its steps are between exactly two roles, those roles and whether every message goes one way. -/
structure Group where
  name     : String
  top      : Nat
  foldable : Bool
  ends     : Option (String × String × Bool)
  /-- the group this one is written in, none at the top -/
  parent   : Option String := none
  /-- the rows whose message points to this group or to one inside it: what folding it folds -/
  members  : List Nat := []
  deriving Repr

/-- What the crash view draws (selfhost.mcp.protocol-view.crash): the roles allowed to crash, the
roles drawn as already down, and the roles whose crash the assumption rules out with those down. -/
structure CrashView where
  crashable : List String := []
  down : List String := []
  excluded : List String := []
  deriving Repr, Inhabited

/-- A crash mark: a cross of two short strokes centred at (x, y). -/
def crossAt (x y : Nat) (ink : Ink) (cls : String) : List Shape :=
  [ .line cls (x - 5) (y - 5) (x + 5) (y + 5) ink "2" "" false
  , .line cls (x - 5) (y + 5) (x + 5) (y - 5) ink "2" "" false ]

structure St (R : Type) where
  /-- the crash view being drawn; empty draws the protocol without crashes -/
  crash : CrashView := {}
  /-- Parallel, join and sessions frames around what is being drawn: inside one, other branches or
  instances interleave with it, so a group there is a bracket that does not fold. -/
  conc  : Nat := 0
  groups : Array Group := #[]
  /-- the group being drawn, for event rows (a message row takes its own backpointer) -/
  curGroup : Option String := none
  y     : Nat := 70
  out   : Array Shape := #[]
  /-- Messages drawn so far, by id: sender, receiver, cause, and whether it was a reply. -/
  sent  : List (String × R × R × Option String × Bool) := []
  /-- Activation bars: request id, callee, inset, top, bottom (the lowest response so far). -/
  bars  : List (String × R × Nat × Nat × Nat) := []
  /-- Where the branch being drawn began (the last divider). -/
  branchTop : Nat := 0
  /-- The last thing drawn was a frame's tab, so a frame opening now must start lower. -/
  fresh : Bool := false
  /-- Distance between lifelines: wide enough for the widest message label. -/
  colW : Nat := 180
  /-- Annotations under each message and event, in drawing order (probabilities, amounts, delays,
  expected counts); empty when the protocol has none. -/
  notes : Array String := #[]
  noteIx : Nat := 0
  /-- Session keys, (message id, field) (selfhost.session.envelope): an accept block whose body
  holds the id is captioned with its key. -/
  keys : List (String × String) := []
  /-- Rows drawn so far, and the scope being drawn in (a fresh number per branch and body). -/
  rows : Array Row := #[]
  scope : Nat := 0
  scopes : Nat := 0
  /-- Each scope with its parent scope and the frame it is a branch or body of; each frame's end. -/
  scopeInfo : Array (Nat × Nat × Nat) := #[]
  frames : Nat := 0
  frameEnds : Array (Nat × Nat) := #[]
  /-- The frames the view folds, by the order their tabs are drawn (selfhost.mcp.protocol-view.fold):
  each keeps its tab and draws nothing inside. -/
  foldedTabs : List Nat := []
  /-- Each tab drawn: x, y, width, height, in drawing order, so the view can find the one clicked. -/
  tabRects : Array (Nat × Nat × Nat × Nat) := #[]
  /-- For each open frame, innermost first: what to restore at its bottom when it is folded (the
  shapes, rows and groups drawn and the activation bars before its tab). -/
  foldStack : List (Option (Nat × Nat × Nat × Nat × List (String × R × Nat × Nat × Nat))) := []

abbrev M (R : Type) := StateM (St R)

/-- The message ids of a body, not counting nested accept blocks (their own sessions). -/
partial def ownIds : Global R → List String
  | .msg i k => i.id.toList ++ ownIds k
  | .act _ _ k => ownIds k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap ownIds ++ ownIds k
  | .loop _ b => ownIds b
  | .sessions _ k => ownIds k
  | .box _ b k => ownIds b ++ ownIds k
  | .var _ | .done => []

/-- Whether `continue n` occurs in a global type. -/
partial def continues (n : String) : Global R → Bool
  | .var m => m == n
  | .msg _ k | .act _ _ k => continues n k
  | .choice bs k | .par bs k | .join _ bs k => bs.any (continues n) || continues n k
  | .loop _ b => continues n b
  | .sessions b k | .box _ b k => continues n b || continues n k
  | .done => false

/-- A loop's body split where it leaves the loop: what the text writes after the loop is carried
in the body, at the end of its last steps, and never continues it. The body up to there, and what
follows the loop, drawn after its frame (selfhost.session.explorer). -/
partial def exitSplit (n : String) (g : Global R) : Option (Global R × Global R) :=
  match g with
  | .done | .var _ => none
  | _ => if !continues n g then some (.done, g) else match g with
    | .msg i k => (exitSplit n k).map fun (a, r) => (.msg i a, r)
    | .act x l k => (exitSplit n k).map fun (a, r) => (.act x l a, r)
    | .choice bs k => (exitSplit n k).map fun (a, r) => (.choice bs a, r)
    | .par bs k => (exitSplit n k).map fun (a, r) => (.par bs a, r)
    | .join m bs k => (exitSplit n k).map fun (a, r) => (.join m bs a, r)
    | .sessions b k => (exitSplit n k).map fun (a, r) => (.sessions b a, r)
    | .box m b k => (exitSplit n k).map fun (a, r) => (.box m b a, r)
    | _ => none

def minColW : Nat := 180
def maxColW : Nat := 420
def margin : Nat := 90

def xAt [DecidableEq R] (cw : Nat) (roles : List R) (r : R) : Nat :=
  margin + cw * (roles.idxOf r)

def xOf [DecidableEq R] (roles : List R) (r : R) : M R Nat := do
  return xAt (← get).colW roles r

def emit (s : Shape) : M R Unit := modify fun st => { st with out := st.out.push s }

/-- A fresh frame number, for the scopes of its branches or body. -/
def newFrame : M R Nat := do
  let st ← get
  set { st with frames := st.frames + 1 }
  return st.frames + 1

/-- The frame ends here (the cursor after its bottom edge). -/
def closeFrame (fid : Nat) : M R Unit := modify fun st => { st with frameEnds := st.frameEnds.push (fid, st.y) }

/-- Enter a fresh scope, a branch or body of frame `fid`; returns the one to restore. -/
def enterScope (fid : Nat) : M R Nat := do
  let st ← get
  set { st with scopes := st.scopes + 1, scope := st.scopes + 1, scopeInfo := st.scopeInfo.push (st.scopes + 1, st.scope, fid) }
  return st.scope

def leaveScope (saved : Nat) : M R Unit := modify fun st => { st with scope := saved }

def pushRow (r : Row) : M R Unit := modify fun st => { st with rows := st.rows.push r }
def adv (n : Nat) : M R Unit := modify fun st => { st with y := st.y + n }
def getY : M R Nat := return (← get).y

def text (x y : Nat) (s : String) (anchor := "middle") (color := Ink.fg) (size := 12)
    (bold := false) (cls := "") : Shape :=
  .text cls x y anchor color size bold s

/-- Left and right edge of a frame at nesting depth `d`. -/
def edgesAt (cw n d : Nat) : Nat × Nat :=
  (margin - 70 + 8 * d, margin + cw * (n - 1) + 70 - 8 * d)

def edges (n d : Nat) : M R (Nat × Nat) := do
  return edgesAt (← get).colW n d

/-- The frame's pentagon tab and caption; returns nothing, draws at the current y. -/
def frameTop (n d : Nat) (op caption : String) : M R Nat := do
  -- below a frame's tab, room for the next tab; below an arrow, room so the frame's top edge
  -- never runs along the arrow
  if (← get).fresh then adv 22 else adv 14
  let y ← getY
  let (x0, _) ← edges n d
  -- the tab names the frame with the language's own keyword, not UML's (selfhost.session.keywords)
  let shown := match op with | "alt" => "choice" | "par" => "parallel" | "ref" => "include" | o => o
  let st ← get
  let folded := st.foldedTabs.contains st.tabRects.size
  let shown := if folded then "▸ " ++ shown else shown
  let w := 10 + 8 * shown.length
  set { st with tabRects := st.tabRects.push (x0, y, w, 18) }
  emit (.path "" s!"M{x0} {y} h{w} v12 l-6 6 h-{w - 6} z" .bg .frame "" false)
  emit (text (x0 + 5) (y + 13) shown "start" .frame 11 (bold := true))
  if caption != "" then
    emit (text (x0 + w + 8) (y + 13) s!"[{caption}]" "start" .frame 11)
  -- what folding takes back starts after the tab and caption
  modify fun st => { st with foldStack := (if folded then some (st.tabRects.size, st.out.size, st.rows.size, st.groups.size, st.bars) else none) :: st.foldStack }
  adv 8
  modify fun st => { st with fresh := true }
  return y

def frameBottom (n d top : Nat) (kind : String) : M R Unit := do
  let st ← get
  match st.foldStack with
  | some (t, o, r, g, b) :: rest =>
    -- a folded frame: what was drawn inside is taken back, and one line says so; the tabs inside keep
    -- their numbers and are not drawn, so they take no clicks
    let hidden := (List.range (st.tabRects.size - t)).foldl (fun a j => a.set! (t + j) (0, 0, 0, 0)) st.tabRects
    set { st with out := st.out.extract 0 o, rows := st.rows.extract 0 r, groups := st.groups.extract 0 g, bars := b, tabRects := hidden,
                  foldStack := rest, y := top + 18, fresh := false }
    let (x0, _) ← edges n d
    emit (text (x0 + 12) (top + 34) "… folded; click its tab to open" "start" .muted 11 (cls := "foldnote"))
    adv 22
  | _ :: rest => set { st with foldStack := rest }
  | [] => pure ()
  adv 12
  let y ← getY
  let (x0, x1) ← edges n d
  emit (.rect s!"frame {kind}" x0 top (x1 - x0) (y - top) 0 .none .frame)
  adv 10

def divider (n d : Nat) (caption : String) : M R Unit := do
  adv 12
  let y ← getY
  let (x0, x1) ← edges n d
  emit (.line "" x0 y x1 y .frame "" "6 4" false)
  modify fun st => { st with branchTop := y }
  if caption != "" then emit (text (x0 + 6) (y + 13) s!"[{caption}]" "start" .frame 11)
  adv 6

/-- A message is a reply when its cause chain reaches a request (a message that was not itself a
reply) from its receiver to its sender: the same rule as the HTTP discipline, so a response that
follows other calls (a Receipt after the bank's Charged) is still drawn as the answer to the call
that asked for it, and a new call made after a reply (paying after a Quote) is not. -/
partial def answers [DecidableEq R] (st : St R) (i : Interaction R) : Option String :=
  go i.cause 64
where
  go : Option String → Nat → Option String
    | _, 0 | none, _ => none
    | some c, fuel + 1 => match st.sent.lookup c with
      | some (s, d, cause, wasReply) =>
          if !wasReply && s == i.dst && d == i.src then some c else go cause fuel
      | none => none

/-- The next annotation in drawing order. -/
def nextNote : M R String := do
  let st ← get
  set { st with noteIx := st.noteIx + 1 }
  return (st.notes[st.noteIx]?).getD ""

def arrow [DecidableEq R] [ToString R] (roles : List R) (i : Interaction R) : M R Unit := do
  let rowTop ← getY
  adv 30
  modify fun st => { st with fresh := false }
  let note ← nextNote
  let st ← get
  let y := st.y
  let answered := answers st i
  let reply := answered.isSome
  let x1 ← xOf roles i.src
  let x2 ← xOf roles i.dst
  let label := (match i.id with | some x => s!"{x}: " | none => "") ++ i.label ++
    (match i.route with | some r => s!" - {r}" | none => "") ++
    (match i.status with | some s => s!" - {s}" | none => "")
  let dash := if reply then Shape.replyDash else ""
  -- the crash view (selfhost.mcp.protocol-view.crash): a mark where each end may crash; a message
  -- from a down role is not sent, one to a down role is lost
  let cv := st.crash
  let (srcS, dstS) := (toString i.src, toString i.dst)
  for (r, x) in [(srcS, x1), (dstS, x2)].eraseDups do
    if cv.crashable.contains r && !cv.down.contains r then
      let ex := cv.excluded.contains r
      for sh in crossAt x (y - 18) (if ex then .muted else .crash) (if ex then "crash excluded" else "crash") do emit sh
  let notSent := cv.down.contains srcS
  let lost := !notSent && cv.down.contains dstS
  let label := if notSent then label ++ " (not sent)" else if lost then "lost " ++ label else label
  let ink := if notSent then Ink.muted else .arrow
  -- a message not sent is dashed as well as muted, so it does not read as one that happens
  let dash := if notSent && dash == "" then "6 5" else dash
  let cls := (if reply then "msg reply" else "msg") ++ (if notSent then " notsent" else if lost then " lost" else "")
  if x1 == x2 then
    emit (.path cls s!"M{x1} {y - 8} h40 v16 h-40" .none ink dash true)
    emit (text (x1 + 46) (y + 4) label "start" (if notSent then .muted else .fg))
  else
    emit (.line cls x1 y x2 y ink Shape.arrowWidth dash true)
    emit (text ((x1 + x2) / 2) (y - 6) label "middle" (if notSent then .muted else .fg))
    if lost then
      for sh in crossAt (if x1 < x2 then x2 - 18 else x2 + 18) y .crash "crash lostmark" do emit sh
  -- a where clause goes under the arrow, so a long one cannot push the label off its arrow; the
  -- fields the message echoes from its cause go there too (selfhost.session.identity.echo)
  let conditions := (i.guard.map (·.text)).toList ++
    (if i.echoes.isEmpty then [] else [s!"echoes {", ".intercalate i.echoes}"])
  if !conditions.isEmpty then
    let gx := if x1 == x2 then x1 + 46 else (x1 + x2) / 2
    let anchor := if x1 == x2 then "start" else "middle"
    emit (text gx (y + (if x1 == x2 then 18 else 14)) s!"[{"; ".intercalate conditions}]" anchor .muted 11 (cls := "guard"))
    adv 18
  -- probabilities, amounts, delays and expected counts go under the arrow too
  if note != "" then
    let base := (← getY)
    let gx := if x1 == x2 then x1 + 46 else (x1 + x2) / 2
    let anchor := if x1 == x2 then "start" else "middle"
    emit (text gx (base + (if !conditions.isEmpty then 4 else (if x1 == x2 then 18 else 14))) note anchor .frame 11 (cls := "note"))
    adv 16
  if let some id := i.id then
    modify fun st => { st with sent := (id, i.src, i.dst, i.cause, reply) :: st.sent }
  let rowBottom ← getY
  let sc := (← get).scope
  let row : Row := { id := i.id, label := i.label, status := i.status, src := toString i.src, dst := toString i.dst, top := rowTop, y := y, bottom := rowBottom, scope := sc, answers := answered, isAct := false, group := i.group }
  pushRow row
  -- a call is an activation bar on the callee, from its request down to its response; a
  -- response in another branch of a choice gets a bar from where its branch began, so a bar
  -- never runs through a branch the call is not in. A call made while the callee is still busy
  -- with another sits inset beside it.
  match answered with
  | some r => modify fun st =>
      match st.bars.find? (fun b => b.1 == r && b.2.2.2.1 == b.2.2.2.2) with
      | some _ => { st with bars := st.bars.map fun b =>
          if b.1 == r && b.2.2.2.1 == b.2.2.2.2 then (b.1, b.2.1, b.2.2.1, b.2.2.2.1, y) else b }
      | none => match st.bars.reverse.find? (·.1 == r) with
        | some (_, callee, inset, top, bot) =>
            if st.branchTop ≤ bot then
              -- Several replies may answer one request in the same branch.
              { st with bars := st.bars.map fun b =>
                  if b.1 == r && b.2.2.2.1 == top && b.2.2.2.2 == bot
                  then (r, callee, inset, top, y) else b }
            else
              { st with bars := st.bars ++ [(r, callee, inset, max st.branchTop top, y)] }
        | none => st
  | none => if let some id := i.id then
      modify fun st =>
        let busy := (st.bars.filter fun b => b.2.1 == i.dst && b.2.2.2.1 == b.2.2.2.2).length
        { st with bars := st.bars ++ [(id, i.dst, busy, y, y)] }

def act [DecidableEq R] [ToString R] (roles : List R) (r : R) (label : String) : M R Unit := do
  let rowTop ← getY
  adv 12
  modify fun st => { st with fresh := false }
  let note ← nextNote
  let y ← getY
  let x ← xOf roles r
  let w := 16 + 7 * label.length
  let cv := (← get).crash
  let rs := toString r
  if cv.crashable.contains rs && !cv.down.contains rs then
    let ex := cv.excluded.contains rs
    for sh in crossAt (x - w / 2 - 12) (y + 12) (if ex then .muted else .crash) (if ex then "crash excluded" else "crash") do emit sh
  let isDown := cv.down.contains rs
  emit (.rect (if isDown then "act notsent" else "act") (x - w / 2) y w 24 10 .actFill (if isDown then .muted else .arrow))
  emit (text x (y + 16) label (color := if isDown then .muted else .fg) (cls := "boxed"))
  adv 26
  if note != "" then
    emit (text x (y + 40) note "middle" .frame 11 (cls := "note"))
    adv 16
  let rowBottom ← getY
  let sc := (← get).scope
  let row : Row := { id := none, label := label, status := none, src := toString r, dst := toString r, top := rowTop, y := y + 12, bottom := rowBottom, scope := sc, answers := none, isAct := true, group := (← get).curGroup }
  pushRow row

partial def draw [DecidableEq R] [ToString R] (roles : List R) (d : Nat) :
    Global R → M R Unit
  | .done => pure ()
  | .msg i k => do arrow roles i; draw roles d k
  | .act r l k => do act roles r l; draw roles d k
  | .var name => do
      adv 22
      let y ← getY
      let (x0, _) ← edges roles.length d
      emit (text (x0 + 8) y s!"continue {name}" "start" .frame 11 (cls := "continue"))
      adv 6
  | .choice bs k => do
      -- the role that sends the first message of every branch decides, and the arrows leaving its
      -- lifeline show it, so only a race (no single decider) is captioned
      let caption := match Global.decider bs k with
        | .ok _ => ""
        | .error _ => "race: no single role decides"
      let top ← frameTop roles.length d "alt" caption
      let fid ← newFrame
      -- a branch whose first message carries a where condition is selected by it: the condition
      -- is that operand's guard, drawn at its top as UML does, and not repeated under the arrow
      let mut firstB := true
      for b in bs do
        let (guard, body) := match b with
          | .msg i k => match i.guard with
            | some g => (some g.text, Global.msg { i with guard := none } k)
            | none => (none, b)
          | _ => (none, b)
        if firstB then
          if let some g := guard then
            adv 22
            let y ← getY
            let (x0, _) ← edges roles.length d
            emit (text (x0 + 6) y s!"[{g}]" "start" .frame 11 (cls := "guard"))
        else divider roles.length d ((guard.map id).getD "")
        firstB := false
        let saved ← enterScope fid
        draw roles (d + 1) body
        leaveScope saved
      frameBottom roles.length d top "alt"
      closeFrame fid
      -- what follows the choice is drawn once, after its frame (selfhost.session.choice-continuation)
      draw roles d k
  | .par bs k => do
      let top ← frameTop roles.length d "par" ""
      let fid ← newFrame
      concurrently (branches roles d bs "" fid)
      frameBottom roles.length d top "par"
      closeFrame fid
      draw roles d k
  | .join need bs k => do
      let top ← frameTop roles.length d "par" s!"any {need} of {bs.length}"
      let fid ← newFrame
      concurrently (branches roles d bs "" fid)
      frameBottom roles.length d top "join"
      closeFrame fid
      -- what follows a join of fewer than all runs beside the branches still going
      if need < bs.length then concurrently (draw roles d k) else draw roles d k
  | .loop name body => do
      -- what follows the loop is drawn after its frame, not inside it
      let (inner, after) := if continues name body then (exitSplit name body).getD (body, .done) else (body, .done)
      let top ← frameTop roles.length d "loop" name
      let fid ← newFrame
      let saved ← enterScope fid
      draw roles (d + 1) inner
      leaveScope saved
      frameBottom roles.length d top "loop"
      closeFrame fid
      draw roles d after
  | .sessions body k => do
      -- a keyed block is one session per value of its key: one sign-in per state
      let ids := ownIds body
      let caption := match (← get).keys.find? (ids.contains ·.1) with
        | some (x, f) => s!"one session per {x}.{f}"
        | none => "one session per request"
      -- what ends them (selfhost.session.accept-until)
      let (untils, body) := Global.peel body
      let caption := caption ++ String.join (untils.map (s!", until {·}"))
      let top ← frameTop roles.length d "accept" caption
      let fid ← newFrame
      let saved ← enterScope fid
      concurrently (draw roles (d + 1) body)
      leaveScope saved
      frameBottom roles.length d top "accept"
      closeFrame fid
      draw roles d k
  | .box name body k => do
    match Global.groupOf? name with
    | some gname =>
      -- a group (selfhost.session.group): a bracket, foldable only where nothing interleaves
      let top ← frameTop roles.length d "group" gname
      let fid ← newFrame
      let parent := (← get).curGroup
      modify fun st => { st with curGroup := some gname }
      let saved ← enterScope fid
      draw roles (d + 1) body
      leaveScope saved
      modify fun st => { st with curGroup := parent }
      frameBottom roles.length d top "group"
      closeFrame fid
      let st ← get
      -- containment from the backpointers: this group and every group whose parent chain reaches it
      let rec inside (fuel : Nat) (acc : List String) : List String :=
        match fuel with
        | 0 => acc
        | f + 1 =>
          let more := (st.groups.toList.filter fun g => g.parent.any acc.contains && !acc.contains g.name).map (·.name)
          if more.isEmpty then acc else inside f (acc ++ more)
      let names := inside st.groups.size [gname]
      let members := (List.range st.rows.size).filter fun k => (st.rows[k]!.group).any names.contains
      let rows := members.map (st.rows[·]!)
      let rs := rows.foldl (fun acc w => (if acc.contains w.src then acc else acc ++ [w.src]) |>
        fun a => if a.contains w.dst then a else a ++ [w.dst]) ([] : List String)
      let ends := match rs, rows.head? with
        | [a, b], some w => let (f, t) := if w.src == a then (a, b) else (b, a)
                            some (f, t, rows.all fun w => w.isAct || (w.src == f && w.dst == t))
        | _, _ => none
      set { st with groups := st.groups.push { name := gname, top, foldable := st.conc == 0, ends, parent, members } }
      draw roles d k
    | none =>
      let top ← frameTop roles.length d "ref" name
      let fid ← newFrame
      let saved ← enterScope fid
      draw roles (d + 1) body
      leaveScope saved
      frameBottom roles.length d top "ref"
      closeFrame fid
      draw roles d k
where
  concurrently (act : M R Unit) : M R Unit := do
    modify fun st => { st with conc := st.conc + 1 }
    act
    modify fun st => { st with conc := st.conc - 1 }
  branches (roles : List R) (d : Nat) (bs : List (Global R)) (cap : String) (fid : Nat) :
      M R Unit := do
    let mut firstB := true
    for b in bs do
      if !firstB then divider roles.length (d) cap
      firstB := false
      let saved ← enterScope fid
      draw roles (d + 1) b
      leaveScope saved

end Diagram

namespace Diagram

/-- A message's label as drawn: `id: Label · route · status`. -/
def labelText {R : Type} (i : Interaction R) : String :=
  (match i.id with | some x => s!"{x}: " | none => "") ++ i.label ++
    (match i.route with | some r => s!" - {r}" | none => "") ++
    (match i.status with | some s => s!" - {s}" | none => "")

/-- The messages of a protocol, for sizing the drawing. -/
partial def messagesOf {R : Type} : Global R → List (Interaction R)
  | .msg i k => i :: messagesOf k
  | .act _ _ k => messagesOf k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap messagesOf ++ messagesOf k
  | .loop _ b => messagesOf b
  | .var _ | .done => []
  | .sessions b k | .box _ b k => messagesOf b ++ messagesOf k

/-- Lifelines far enough apart that the widest label (about 7 pixels a character at 12 pixels)
fits between neighbours, within `minColW` and `maxColW`. -/
def columnWidth {R : Type} (g : Global R) : Nat :=
  let widest := (messagesOf g).foldl (fun m i => max m (labelText i).length) 0
  max minColW (min maxColW (7 * widest + 36))

/-- The calls of the drawn rows (clause selfhost.session.diagram.folds): each request with an id and
the replies to it drawn below it in its own scope or one nested in it. A reply in the request's
scope ends the span at its own row; a reply inside a frame that opens below the request (a choice
of responses, a loop) ends it at that frame's end, so a fold never cuts a frame. -/
def callsOf (rows : Array Row) (scopeInfo : Array (Nat × Nat × Nat)) (frameEnds : Array (Nat × Nat)) :
    Array Fold := Id.run do
  -- where a reply in scope `q` ends a call made in scope `r`: climb from q to the child of r
  let endOf (r : Nat) (reply : Row) : Option Nat := Id.run do
    if reply.scope == r then return some reply.bottom
    let mut q := reply.scope
    for _ in [0:256] do
      let some (_, parent, fid) := scopeInfo.find? (·.1 == q) | return none
      if parent == r then return (frameEnds.find? (·.1 == fid)).map (·.2)
      q := parent
    return none
  let mut out : Array (Row × Nat × List Row) := #[]
  for r in rows do
    if r.isAct || r.answers.isSome then continue
    let some x := r.id | continue
    let replies := rows.filter fun q => q.answers == some x && q.y > r.y
    let ends := replies.filterMap fun q => (endOf r.scope q).map (q, ·)
    if ends.isEmpty then continue
    out := out.push (r, ends.foldl (fun m (_, e) => max m e) 0, (ends.map (·.1)).toList)
  let spans := out.map fun (r, b, _) => (r.top, b)
  return out.map fun (r, b, replies) =>
    let depth := 1 + (spans.filter fun (t, b') => t ≤ r.top && b ≤ b' && (t, b') != (r.top, b)).size
    let inside := rows.filter fun w => r.top ≤ w.top && w.bottom ≤ b
    let roles := inside.foldl (fun acc w => (if acc.contains w.src then acc else acc ++ [w.src]) |>
      fun a => if a.contains w.dst then a else a ++ [w.dst]) ([] : List String)
    let names := replies.map fun q => q.label ++ (match q.status with | some n => s!" {n}" | none => "")
    let names := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
    ({ request := (r.id.getD ""), caller := r.src, callee := r.dst, reqLabel := r.label, resLabel := " | ".intercalate names, top := r.top, y := r.y, bottom := b, depth := depth, roles := roles } : Fold)

end Diagram

/-- A drawn diagram: its size and its shapes, in drawing order. -/
structure DiagramModel where
  width  : Nat
  height : Nat
  shapes : Array Shape
  /-- For folding and eliding in a view (clause selfhost.session.diagram.folds); empty for drawings
  that are not sequence diagrams. -/
  colW   : Nat := 0
  lanes  : List (String × Nat) := []
  steps  : Array Diagram.Row := #[]
  calls  : Array Diagram.Fold := #[]
  groups : Array Diagram.Group := #[]
  /-- Each frame's tab, x, y, width, height, in drawing order: the view folds a frame by its index. -/
  tabs   : Array (Nat × Nat × Nat × Nat) := #[]
  deriving Repr

/-- The shapes of a sequence diagram of `g` with one lifeline per role in `roles`, in that order. -/
def Global.diagramModel [DecidableEq R] [ToString R] (g : Global R) (roles : List R)
    (title : String := "") (notes : Array String := #[]) (footer : List String := []) (keys : List (String × String) := [])
    (crash : Diagram.CrashView := {}) (folded : List Nat := []) : DiagramModel :=
  let widestNote := notes.foldl (fun m n => max m n.length) 0
  let cw := max (Diagram.columnWidth g) (min Diagram.maxColW (7 * widestNote + 36))
  let ((), st) := (Diagram.draw roles 0 g).run { colW := cw, notes, keys, crash, foldedTabs := folded }
  let bottom := st.y + 30
  let width := Diagram.margin * 2 + cw * (roles.length - 1)
  let height := bottom + 40
  let heads := roles.flatMap fun r =>
    let x := Diagram.xAt cw roles r
    let name := toString r
    let w := 24 + 8 * name.length
    [ Shape.rect "role" (x - w / 2) 20 w 28 4 .actFill .fg, Diagram.text x 39 name (cls := "boxed")
    , Shape.rect "role" (x - w / 2) bottom w 28 4 .actFill .fg, Diagram.text x (bottom + 19) name (cls := "boxed")
    , Shape.line "lifeline" x 48 x bottom .line "" "4 4" false ] ++
    -- the crash view: a caption under each head that may crash, a down lifeline in the crash colour
    (if crash.down.contains name then
      [ Shape.line "lifeline down" x 48 x bottom .crash "2" "2 6" false
      , Diagram.text x 62 "down" "middle" .crash 10 (cls := "crashcap") ]
    else if crash.crashable.contains name then
      [ if crash.excluded.contains name then Diagram.text x 62 "crash excluded" "middle" .muted 10 (cls := "crashcap")
        else Diagram.text x 62 "may crash" "middle" .crash 10 (cls := "crashcap") ]
    else [])
  let bars := st.bars.filterMap fun (_, r, inset, top, bot) =>
    if bot ≤ top then none else
    some (Shape.rect "activation" (Diagram.xAt cw roles r - 5 + 7 * inset) top 10 (bot - top) 0 .actFill .arrow)
  let titleEl := if title == "" then [] else [Diagram.text 10 14 title "start" .muted 11]
  -- a legend under the lifelines (expected totals), when there is one
  let width := max width (footer.foldl (fun w l => max w (l.length * 8 + 40)) 0)
  let legend := footer.zipIdx.map fun (line, i) =>
    Diagram.text (width / 2) (height + 6 + i * 20) line "middle" .frame 13 (cls := "legend")
  { width, height := height + footer.length * 20 + (if footer.isEmpty then 0 else 16),
    shapes := (titleEl ++ heads ++ bars).toArray ++ st.out ++ legend.toArray,
    colW := cw, lanes := roles.map fun r => (toString r, Diagram.xAt cw roles r),
    steps := st.rows, calls := Diagram.callsOf st.rows st.scopeInfo st.frameEnds, groups := st.groups, tabs := st.tabRects }

/-- The model written out as SVG text in a theme. -/
def DiagramModel.svg (m : DiagramModel) (t : DiagramTheme := .dark) : String :=
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{m.width}\" height=\"{m.height}\" viewBox=\"0 0 {m.width} {m.height}\" font-family=\"ui-sans-serif, system-ui, sans-serif\">" ++
  s!"<defs><marker id=\"head\" viewBox=\"0 0 10 10\" refX=\"10\" refY=\"5\" markerUnits=\"userSpaceOnUse\" markerWidth=\"12\" markerHeight=\"12\" orient=\"auto-start-reverse\"><path d=\"M0 0 L10 5 L0 10 z\" fill=\"{t.arrow}\"/></marker>" ++
  -- a muted head only where a muted arrow uses it (a message not sent, selfhost.mcp.protocol-view.crash)
  (if m.shapes.any (fun | .line _ _ _ _ _ .muted _ _ true | .path _ _ _ .muted _ true => true | _ => false) then
    s!"<marker id=\"headMuted\" viewBox=\"0 0 10 10\" refX=\"10\" refY=\"5\" markerUnits=\"userSpaceOnUse\" markerWidth=\"12\" markerHeight=\"12\" orient=\"auto-start-reverse\"><path d=\"M0 0 L10 5 L0 10 z\" fill=\"{t.muted}\"/></marker>" else "") ++ "</defs>" ++
  s!"<rect width=\"100%\" height=\"100%\" fill=\"{t.bg}\"/>" ++
  String.join (m.shapes.toList.map (Shape.svg t)) ++ "</svg>"

/-- An SVG sequence diagram of `g` with one lifeline per role in `roles`, in that order. -/
def Global.diagram [DecidableEq R] [ToString R] (g : Global R) (roles : List R)
    (theme : DiagramTheme := .dark) (title : String := "") : String :=
  (g.diagramModel roles title).svg theme

end LeanFM.Session
