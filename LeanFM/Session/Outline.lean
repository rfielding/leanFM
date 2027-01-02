import Lean.Data.Json
import LeanFM.Session.Global

/-! The protocol as a tree to browse (clause selfhost.session.explorer): the main protocol's
structure (included protocols, choices, parallel branches, loops, independent sessions, messages and
events), every protocol the text defines, and the roles, each node with the lines of the text it
comes from. The view lists the tree like a file explorer, folded at the start, and shows a node's source and,
on request, LeanFM's diagram of a protocol or a role.

Only LeanFM computes the tree and the line ranges; the view lays them out and shows the text lines it
was given. -/

namespace LeanFM.Session.Outline
open Lean

/-- Nodes in one answer; a larger tree is cut and the answer says how many were left out. -/
def maxNodes : Nat := 1500

/-- A protocol definition: its name and its first and last line (1-based, inclusive). -/
structure Def where
  name : String
  first : Nat
  last : Nat
  deriving Repr, BEq, Inhabited

/-- The name after `protocol` on a line that starts a definition. -/
def defName? (line : String) : Option String :=
  let t := line.trimAscii.toString
  if !t.startsWith "protocol " then none else
  let rest := (t.drop 9).toString.trimAscii.toString
  let name := String.ofList (rest.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '.')
  if name.isEmpty then none else some name

/-- Braces opened minus closed on a line, outside string literals and comments, and whether it
opened any; `inBlock` says whether the line starts inside a `/- ... -/` comment, and the result
says whether it ends in one. -/
def braces (line : String) (inBlock : Bool) : Int × Bool × Bool := Id.run do
  let cs := line.toList.toArray
  let mut d : Int := 0
  let mut opened := false
  let mut block := inBlock
  let mut str := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i + 1]?.getD ' '
    if block then
      if c == '-' && n == '/' then block := false; i := i + 2 else i := i + 1
    else if str then
      if c == '\\' then i := i + 2
      else
        if c == '"' then str := false
        i := i + 1
    else if c == '-' && n == '-' then break
    else if c == '/' && n == '-' then block := true; i := i + 2
    else
      if c == '"' then str := true
      else if c == '{' then d := d + 1; opened := true
      else if c == '}' then d := d - 1
      i := i + 1
  return (d, opened, block)

/-- Every protocol definition in the text with its lines: from the `protocol` line to the line where
its braces, having opened, come back to the depth it started at. A later definition of a name (a
newer version) replaces an earlier one, as a plain reference means the newest. -/
def defs (text : String) : List Def := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut out : List Def := []
  let mut block := false
  let mut cur : Option (String × Nat × Int × Bool) := none
  let mut depth : Int := 0
  for i in [0:lines.size] do
    let line := lines[i]!
    if cur.isNone && !block then
      if let some n := defName? line then cur := some (n, i + 1, depth, false)
    let (d, sawOpen, b) := braces line block
    block := b
    depth := depth + d
    if let some (n, first, start, opened) := cur then
      let opened := opened || sawOpen
      if opened && depth <= start then
        out := (out.filter (·.name != n)) ++ [{ name := n, first, last := i + 1 }]
        cur := none
      else cur := some (n, first, start, opened)
  return out

/-- Whether `line` holds `needle` with no identifier character just before it, so `Data from`
is not found in `Metadata from`. -/
def holds (line needle : String) : Bool :=
  match line.splitOn needle with
  | [] | [_] => false
  | before :: _ :: _ =>
    let parts := line.splitOn needle
    (parts.dropLast.any fun b => match b.toList.getLast? with
      | some c => !(c.isAlphanum || c == '_')
      | none => true) || before.isEmpty

/-- The line where the block opened on line `start` closes: its braces, having opened, are back to
where they started. -/
def blockEnd (lines : Array String) (start last : Nat) : Nat := Id.run do
  let mut depth : Int := 0
  let mut opened := false
  let mut block := false
  for i in [start:last + 1] do
    let (d, o, b) := braces (lines[i - 1]?.getD "") block
    block := b
    depth := depth + d
    opened := opened || o
    if opened && depth <= 0 then return i
  return last

/-- The lines between `start` and `to` where a block's next branch opens (`} or {`, `} and {`): a
line starting with a closing brace, at the block's own depth, that opens another. -/
def branchStarts (lines : Array String) (start to : Nat) : List Nat := Id.run do
  let mut depth : Int := 0
  let mut block := false
  let mut out : List Nat := []
  for i in [start:to + 1] do
    let l := lines[i - 1]?.getD ""
    if i > start && depth == 1 && l.trimAscii.toString.startsWith "}" && (braces l block).2.1 then out := out ++ [i]
    let (d, _, b) := braces l block
    block := b
    depth := depth + d
  return out

/-- A node of the tree. -/
structure Node where
  id : Nat
  parent : Option Nat
  /-- protocol, definitions, definition, include, choice, branch, parallel, join, rec, continue,
  sessions, message, event, roles, role -/
  kind : String
  label : String
  detail : String := ""
  /-- the definition the node's text is in -/
  protocol : String := ""
  first : Option Nat := none
  last : Option Nat := none
  /-- for a message node, its label alone, to ask for its payload -/
  message : String := ""
  /-- the global type the node stands for, drawn alone when the node is picked
  (selfhost.mcp.protocol-view); `.done` for nodes that stand for no steps -/
  part : Global String := .done
  deriving Repr, Inhabited

structure St where
  nodes : Array Node := #[]
  omitted : Nat := 0
  /-- per definition, the line the next statement is looked for from: statements are found in
  order through the text, so a label used twice gives each use its own line -/
  cursor : List (String × Nat) := []
  /-- the call's outlineNodes (selfhost.mcp.limits.models) -/
  limit : Nat := maxNodes

abbrev M := StateM St

def add (n : Node) : M (Option Nat) := do
  let s ← get
  if s.nodes.size ≥ s.limit then
    set { s with omitted := s.omitted + 1 }
    return none
  let id := s.nodes.size
  -- a step written after a block's closing brace follows the block, beside it, though the global
  -- type carries it inside (what follows a loop is its exit's continuation; selfhost.session.explorer)
  let mut p := n.parent
  if let some f := n.first then
    for _ in [0:s.nodes.size] do
      match p.bind (s.nodes[·]?) with
      | some q =>
        let ends := match q.last with | some e => e < f | none => false
        if q.protocol == n.protocol && q.kind != "protocol" && q.kind != "definition" && ends then p := q.parent
        else break
      | none => break
  set { s with nodes := s.nodes.push { n with id, parent := p } }
  return some id

def setCursor (d : String) (n : Nat) : M Unit :=
  modify fun s => { s with cursor := (d, n) :: s.cursor.filter (·.1 != d) }

/-- The next line of definition `inDef` holding `needle`, from its cursor, moving the cursor past
it; when there is none from the cursor (a bounded loop's later pass repeats the first pass's
text), the first such line, leaving the cursor. -/
def find (ds : List Def) (lines : Array String) (inDef needle : String) : M (Option Nat) := do
  let some d := ds.find? (·.name == inDef) | return none
  let start := ((← get).cursor.lookup inDef).getD d.first
  let hit := (List.range (d.last + 1 - start)).map (· + start) |>.find? fun i => holds (lines[i - 1]?.getD "") needle
  match hit with
  | some i => setCursor inDef (i + 1); return some i
  | none => return (List.range (d.last + 1 - d.first)).map (· + d.first) |>.find? fun i => holds (lines[i - 1]?.getD "") needle

/-- Whether a line ends a statement: a semicolon outside string literals and before any `--`. -/
def endsStatement (line : String) : Bool := Id.run do
  let cs := line.toList.toArray
  let mut str := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if str then
      if c == '\\' then i := i + 2
      else
        if c == '"' then str := false
        i := i + 1
    else if c == '"' then str := true; i := i + 1
    else if c == '-' && cs[i + 1]?.getD ' ' == '-' then return false
    else if c == ';' then return true
    else i := i + 1
  return false

/-- The last line of the statement on line `line` of definition `inDef`: the first line from there
holding its semicolon, at most 20 lines on and never past the definition, else `line`. -/
def statementEnd (ds : List Def) (lines : Array String) (inDef : String) (line : Nat) : Nat :=
  let stop := match ds.find? (·.name == inDef) with | some d => min d.last (line + 20) | none => line
  ((List.range (stop + 1 - line)).map (· + line)).find? (fun i => endsStatement (lines[i - 1]?.getD "")) |>.getD line

/-- A block's lines and its branches' lines, from the line its keyword is on. -/
def blockLines (ds : List Def) (lines : Array String) (inDef : String) (at_ : Option Nat) (n : Nat) :
    Option Nat × List (Option Nat × Option Nat) :=
  match at_, ds.find? (·.name == inDef) with
  | some l, some d =>
    let e := blockEnd lines l d.last
    let starts := l :: branchStarts lines l e
    let ends := (starts.drop 1).map (· - 1) ++ [e]
    -- the keyword line, each separator and the closing brace are the block's own, not a branch's
    -- (selfhost.mcp.protocol-view); a block on one line keeps that line for its branches
    let rs := (starts.zip ends).map fun (a, b) =>
      let close := if b == e then b - 1 else b
      if a + 1 ≤ close then (some (a + 1), some close) else (some a, some b)
    (some e, if rs.length == n then rs else List.replicate n (none, none))
  | _, _ => (none, List.replicate n (none, none))

/-- The continuations inside a global type: where what follows a block can be carried. -/
partial def tails : Global String → List (Global String)
  | .msg _ k | .act _ _ k => k :: tails k
  | .choice bs k | .par bs k | .join _ bs k => bs.flatMap tails ++ (k :: tails k)
  | .loop _ b => tails b
  | .sessions b k | .box _ b k => tails b ++ (k :: tails k)
  | _ => []

/-- What a step starts with, to match an outline node to the continuation it came from. -/
def headKey : Global String → String
  | .msg i _ => s!"msg {i.label}" | .act _ l _ => s!"act {l}" | .choice .. => "choice"
  | .par .. => "par" | .join .. => "join" | .loop n _ => s!"loop {n}" | .var n => s!"var {n}"
  | .sessions .. => "sessions" | .box n _ _ => s!"box {n}" | .done => "done"

partial def mentions (n : String) : Global String → Bool
  | .var m => m == n
  | .msg _ k | .act _ _ k => mentions n k
  | .choice bs k | .par bs k | .join _ bs k => bs.any (mentions n) || mentions n k
  | .loop _ b => mentions n b
  | .sessions b k | .box _ b k => mentions n b || mentions n k
  | .done => false

/-- `g` with its `j`th continuation (in the order `tails` lists them) replaced by the end. -/
partial def cutNth (j : Nat) (g : Global String) : StateM Nat (Global String) := do
  let cont (k : Global String) : StateM Nat (Global String) := do
    let i ← get
    set (i + 1)
    if i == j then
      modify (· + (tails k).length)
      return .done
    cutNth j k
  match g with
  | .msg i r => return .msg i (← cont r)
  | .act a l r => return .act a l (← cont r)
  | .choice bs r => do let bs ← bs.mapM (cutNth j); return .choice bs (← cont r)
  | .par bs r => do let bs ← bs.mapM (cutNth j); return .par bs (← cont r)
  | .join m bs r => do let bs ← bs.mapM (cutNth j); return .join m bs (← cont r)
  | .loop n b => return .loop n (← cutNth j b)
  | .sessions b r => do let b ← cutNth j b; return .sessions b (← cont r)
  | .box n b r => do let b ← cutNth j b; return .box n b (← cont r)
  | other => return other

/-- Whether node `x` is `c` or below it. -/
def under (nodes : Array Node) (x c : Nat) : Bool := Id.run do
  let mut cur := some x
  for _ in [0:nodes.size + 1] do
    match cur with
    | some i => if i == c then return true else cur := (nodes[i]?).bind (·.parent)
    | none => return false
  return false

/-- The nodes of a global type under `parent`, in order, with the lines they come from in `inDef`. -/
partial def walk (ds : List Def) (lines : Array String) (parent : Nat) (inDef : String) : Global String → M Unit
  | .done => pure ()
  | .msg i k => do
    let line ← find ds lines inDef s!"{i.label} from"
    let detail := ([i.route.map (s!"route " ++ ·), i.status.map (s!"status " ++ toString ·), i.cause.map (s!"cause " ++ ·)].filterMap id) |> ", ".intercalate
    let _ ← add { id := 0, parent := some parent, kind := "message", label := s!"{i.label}: {i.src} -> {i.dst}", detail,
                  protocol := inDef, first := line, last := line.map (statementEnd ds lines inDef ·), message := i.label, part := .msg i .done }
    walk ds lines parent inDef k
  | .act r l k => do
    let line ← find ds lines inDef s!"{l} at"
    let _ ← add { id := 0, parent := some parent, kind := "event", label := s!"{l} at {r}", protocol := inDef, first := line, last := line.map (statementEnd ds lines inDef ·), part := .act r l .done }
    walk ds lines parent inDef k
  | .choice bs k => do
    -- the role that decides, as the diagram's alt frame names it
    let who := match Global.decider bs k with | .ok r => s!"{r} decides: " | .error _ => ""
    let at_ ← find ds lines inDef "choice"
    let (e, rs) := blockLines ds lines inDef at_ bs.length
    let some c ← add { id := 0, parent := some parent, kind := "choice", label := s!"{who}choice of {bs.length}", protocol := inDef, first := at_, last := e, part := .choice bs .done } | pure ()
    for ((b, j), (f, l)) in bs.zipIdx.zip rs do
      if let some f := f then setCursor inDef f
      let some bn ← add { id := 0, parent := some c, kind := "branch", label := s!"branch {j + 1}", protocol := inDef, first := f, last := l, part := b } | pure ()
      walk ds lines bn inDef b
    -- what follows the choice, once, beside it (selfhost.session.choice-continuation)
    if let some e := e then setCursor inDef (e + 1)
    walk ds lines parent inDef k
  | .par bs k => do
    let at_ ← find ds lines inDef "parallel"
    let (e, rs) := blockLines ds lines inDef at_ bs.length
    if let some c ← add { id := 0, parent := some parent, kind := "par", label := s!"in parallel: {bs.length} branches", protocol := inDef, first := at_, last := e, part := .par bs .done } then
      for ((b, j), (f, l)) in bs.zipIdx.zip rs do
        if let some f := f then setCursor inDef f
        if let some bn ← add { id := 0, parent := some c, kind := "branch", label := s!"branch {j + 1}", protocol := inDef, first := f, last := l, part := b } then
          walk ds lines bn inDef b
    if let some e := e then setCursor inDef (e + 1)
    walk ds lines parent inDef k
  | .join n bs k => do
    let at_ ← find ds lines inDef "join"
    let (e, rs) := blockLines ds lines inDef at_ bs.length
    if let some c ← add { id := 0, parent := some parent, kind := "join", label := s!"first {n} of {bs.length} branches", protocol := inDef, first := at_, last := e, part := .join n bs .done } then
      for ((b, j), (f, l)) in bs.zipIdx.zip rs do
        if let some f := f then setCursor inDef f
        if let some bn ← add { id := 0, parent := some c, kind := "branch", label := s!"branch {j + 1}", protocol := inDef, first := f, last := l, part := b } then
          walk ds lines bn inDef b
    if let some e := e then setCursor inDef (e + 1)
    walk ds lines parent inDef k
  | .loop n b => do
    let line ← find ds lines inDef s!"loop {n}"
    let (e, _) := blockLines ds lines inDef line 1
    let some c ← add { id := 0, parent := some parent, kind := "rec", label := s!"loop {n}", protocol := inDef, first := line, last := e, part := .loop n b } | pure ()
    walk ds lines c inDef b
    -- what the text writes after the loop sits beside it (add lifts it out); the loop's own part
    -- is drawn without it
    let ns := (← get).nodes
    if let some x := (ns.toList.drop (c + 1)).find? (fun x => !under ns x.id c) then
      if let some j := (tails b).findIdx? fun k => headKey k == headKey x.part && !mentions n k then
        modify fun s => { s with nodes := s.nodes.modify c fun nd => { nd with part := .loop n ((cutNth j b).run' 0) } }
  | .var n => do
    let _ ← add { id := 0, parent := some parent, kind := "continue", label := s!"continue {n}", protocol := inDef, part := .var n }
  | .sessions b k => do
    let at_ ← find ds lines inDef "sessions"
    let (e, _) := blockLines ds lines inDef at_ 1
    if let some c ← add { id := 0, parent := some parent, kind := "sessions", label := "accept: any number at once" ++ String.join ((Global.peel b).1.map (s!", until {·}")), protocol := inDef, first := at_, last := e, part := .sessions b .done } then
      walk ds lines c inDef (Global.peel b).2
    if let some e := e then setCursor inDef (e + 1)
    walk ds lines parent inDef k
  | .box bn b k => match Global.groupOf? bn with
   | some g => do
    -- a group (selfhost.session.group): a node in its own protocol, its steps under it
    let line ← find ds lines inDef s!"group {g}"
    let (e, _) := blockLines ds lines inDef line 1
    if let some c ← add { id := 0, parent := some parent, kind := "group", label := s!"group {g}", protocol := inDef, first := line, last := e, part := .box bn b .done } then
      walk ds lines c inDef b
    if let some e := e then setCursor inDef (e + 1)
    walk ds lines parent inDef k
   | none => do
    -- an included protocol: its own definition's lines, and its steps under it; the box's name
    -- carries the include's bindings (Order with token), the protocol is its first word
    let n := Global.boxProtocol bn
    let d := ds.find? (·.name == n)
    -- past the include in the includer; its own text read start its first line
    let _ ← find ds lines inDef s!"include {n}"
    if let some d := d then setCursor n d.first
    if let some c ← add { id := 0, parent := some parent, kind := "include", label := s!"include {bn}", protocol := n,
                          first := d.map (·.first), last := d.map (·.last), part := b } then
      walk ds lines c n b
    walk ds lines parent inDef k

/-- The body of the first box named `n` in `g`: what `include n` put there. -/
partial def findBox (n : String) : Global String → Option (Global String)
  | .done => none
  | .var _ => none
  | .msg _ k => findBox n k
  | .act _ _ k => findBox n k
  | .choice bs k => (bs.findSome? (findBox n)).orElse fun _ => findBox n k
  | .par bs k => (bs.findSome? (findBox n)).orElse fun _ => findBox n k
  | .join _ bs k => (bs.findSome? (findBox n)).orElse fun _ => findBox n k
  | .loop _ b => findBox n b
  | .sessions b k => (findBox n b).orElse fun _ => findBox n k
  | .box m b k => if m == n || Global.boxProtocol m == n then some b else (findBox n b).orElse fun _ => findBox n k

/-- The roles a part sends to, receives from or acts at, each once, in the order first met. -/
partial def partRoles : Global String → List String
  | .done | .var _ => []
  | .msg i k => ([i.src, i.dst] ++ partRoles k).eraseDups
  | .act r _ k => (r :: partRoles k).eraseDups
  | .choice bs k => (bs.flatMap partRoles ++ partRoles k).eraseDups
  | .par bs k | .join _ bs k => (bs.flatMap partRoles ++ partRoles k).eraseDups
  | .loop _ b => partRoles b
  | .sessions b k | .box _ b k => (partRoles b ++ partRoles k).eraseDups

/-- The labels a node's part sends or acts, each with the line of its first statement: the node and
its descendants in id order, a message node by its message, an event node by its label
(selfhost.mcp.protocol-view). -/
def labelLines (nodes : Array Node) (k : Nat) : List (String × Nat) := Id.run do
  let mut inside : Array Bool := nodes.map fun _ => false
  let mut out : List (String × Nat) := []
  for n in nodes do
    -- a parent always comes before its children, so one pass marks every descendant
    let mine := n.id == k || (match n.parent with | some p => inside[p]?.getD false | none => false)
    inside := inside.set! n.id mine
    if mine then
      let label := if n.kind == "message" then n.message
        else if n.kind == "event" then ((n.label.splitOn " at ").headD "") else ""
      if label != "" && !(out.any (·.1 == label)) then
        if let some l := n.first then out := out ++ [(label, l)]
  return out

/-- The labels from the root down to node `k`, the root's first (selfhost.mcp.diagrams). -/
partial def labelPath (nodes : Array Node) (k : Nat) : List String :=
  match nodes[k]? with
  | none => []
  | some n => match n.parent with
    | some p => labelPath nodes p ++ [n.label]
    | none => [n.label]

/-- The node a label path names: from the root, each step the first child with the next label. -/
def atPath (nodes : Array Node) (path : List String) : Option Nat :=
  match path with
  | [] => none
  | first :: rest =>
    match nodes[0]? with
    | some r => if r.label != first then none else
      rest.foldl (fun cur l => cur.bind fun c =>
        (nodes.find? fun n => n.parent == some c && n.label == l).map (·.id)) (some 0)
    | none => none

/-- The whole tree: the main protocol (its structure), every protocol the text defines, and the
roles with their typestate. `typestates` gives each role's typestate text or why it has none. -/
def tree (text : String) (main : String) (g : Global String) (typestates : List (String × String)) (maxNodes : Nat := maxNodes) : Array Node × Nat × List Def :=
  let ds := defs text
  let lines := (text.splitOn "\n").toArray
  let m : M Unit := do
    let d := ds.find? (·.name == main)
    let some root ← add { id := 0, parent := none, kind := "protocol", label := main, detail := "the main protocol",
                          protocol := main, first := d.map (·.first), last := d.map (·.last), part := g } | pure ()
    walk ds lines root main g
    if let some rs ← add { id := 0, parent := some root, kind := "roles", label := s!"roles: {typestates.length}", protocol := main } then
      for (r, ts) in typestates do
        let _ ← add { id := 0, parent := some rs, kind := "role", label := r, detail := ts, protocol := main }
    if let some dn ← add { id := 0, parent := some root, kind := "definitions", label := s!"protocols defined: {ds.length}", protocol := main } then
      for x in ds do
        -- a defined protocol opens to its own steps, as an include of it does; one the main
        -- protocol never includes (the main one itself, or one unused) stays a leaf
        let body := findBox x.name g
        if let some dnode ← add { id := 0, parent := some dn, kind := "definition", label := x.name, protocol := x.name, first := some x.first, last := some x.last, part := body.getD .done } then
          if let some b := body then walk ds lines dnode x.name b
  let ((), s) := m.run { limit := maxNodes }
  (s.nodes, s.omitted, ds)

def nodeJson (n : Node) : Json :=
  Json.mkObj ([("id", toJson n.id), ("kind", Json.str n.kind), ("label", Json.str n.label)] ++
    (match n.parent with | some p => [("parent", toJson p)] | none => []) ++
    (if n.detail.isEmpty then [] else [("detail", Json.str n.detail)]) ++
    (if n.protocol.isEmpty then [] else [("protocol", Json.str n.protocol)]) ++
    (match n.first with | some f => [("first", toJson f)] | none => []) ++
    (match n.last with | some l => [("last", toJson l)] | none => []) ++
    (if n.message.isEmpty then [] else [("message", Json.str n.message)]))

end LeanFM.Session.Outline
