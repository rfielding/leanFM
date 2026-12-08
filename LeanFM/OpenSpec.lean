import Lean.Data.Json
import LeanFM.Ears

/-! # OpenSpec, read and checked deterministically (clause selfhost.requirements.openspec)

OpenSpec writes requirements in Markdown: `### Requirement: name` with SHALL or MUST text, `#### Scenario:`
headings with GIVEN, WHEN and THEN bullets, and changes whose delta specs group requirements under
ADDED, MODIFIED and REMOVED. This module reads those files' text and finds what can be decided from
them alone: requirements without a modal word or a scenario, names given twice, changes that modify or
remove what is not there or add what is, open changes that collide, and ticked tasks that name a
requirement with nothing to show for it. It is pure: the files are read by OpenSpecView, inside the
project root. -/

namespace LeanFM.OpenSpec
open Lean

structure Requirement where
  area : String
  name : String
  text : String
  scenarios : List (String × List String)
  deriving Repr, Inhabited, BEq

/-- A change's delta: the requirements it adds, modifies and removes, by area. -/
structure Delta where
  area : String
  added : List Requirement := []
  modified : List Requirement := []
  removed : List String := []
  /-- each rename, from its old name to its new one -/
  renamed : List (String × String) := []
  deriving Repr, Inhabited

structure Task where
  text : String
  done : Bool
  deriving Repr, Inhabited, BEq

structure Change where
  name : String
  deltas : List Delta := []
  tasks : List Task := []
  archived : Bool := false
  deriving Repr, Inhabited

def trimmed (s : String) : String := s.trimAscii.toString

/-- The text after a heading's marker, such as `### Requirement:`, or none. -/
def after (line marker : String) : Option String :=
  let t := trimmed line
  if t.startsWith marker then some (trimmed (t.drop marker.length).toString) else none

/-- The requirements of one spec's text, in order: each `### Requirement:` heading, its text up to its
first scenario, and each `#### Scenario:` with its bullets. A `## ` heading ends the requirement. -/
def requirementsOf (area text : String) : List Requirement := Id.run do
  let mut out : Array Requirement := #[]
  let mut cur : Option Requirement := none
  let mut scen : Option (String × Array String) := none
  let flushScen := fun (cur : Option Requirement) (scen : Option (String × Array String)) =>
    match cur, scen with
    | some r, some (n, bs) => some { r with scenarios := r.scenarios ++ [(n, bs.toList)] }
    | c, _ => c
  -- whether the line before is a step or continues one, so an indented line may continue it
  let mut stepOpen := false
  for line in text.splitOn "\n" do
    let tl := trimmed line
    let wasOpen := stepOpen
    stepOpen := (scen.isSome && (tl.startsWith "-" || tl.startsWith "*")) ||
      (wasOpen && !tl.isEmpty && (line.startsWith " " || line.startsWith "\t"))
    if let some n := after line "### Requirement:" then
      let c := flushScen cur scen
      if let some r := c then out := out.push r
      cur := some { area, name := n, text := "", scenarios := [] }
      scen := none
    else if let some n := after line "#### Scenario:" then
      cur := flushScen cur scen
      scen := some (n, #[])
    else if (trimmed line).startsWith "## " || (trimmed line).startsWith "# " then
      let c := flushScen cur scen
      if let some r := c then out := out.push r
      cur := none; scen := none
    else
      match scen with
      | some (n, bs) =>
        let t := trimmed line
        if t.startsWith "-" || t.startsWith "*" then scen := some (n, bs.push (trimmed (t.drop 1).toString))
        -- an indented line right after a step continues it (a step wrapped over lines)
        else if !t.isEmpty && (line.startsWith " " || line.startsWith "\t") && !bs.isEmpty && wasOpen then
          scen := some (n, bs.set! (bs.size - 1) (bs.back! ++ " " ++ t))
      | none =>
        if let some r := cur then
          if !(trimmed line).isEmpty then cur := some { r with text := (if r.text.isEmpty then "" else r.text ++ " ") ++ trimmed line }
  let c := flushScen cur scen
  if let some r := c then out := out.push r
  return out.toList

/-- The section of a delta spec a line opens: added, modified or removed, or none. -/
def sectionOf (line : String) : Option String :=
  let t := trimmed line
  if t == "## ADDED Requirements" then some "added"
  else if t == "## MODIFIED Requirements" then some "modified"
  else if t == "## REMOVED Requirements" then some "removed"
  else if t == "## RENAMED Requirements" then some "renamed"
  else none

/-- The renames of a RENAMED section: each `- FROM: ### Requirement: Old` line paired with the
`- TO: ### Requirement: New` line after it, backquotes and asterisks removed. -/
def renamesOf (lines : List String) : List (String × String) := Id.run do
  let nameIn := fun (l : String) =>
    let u := (l.replace "`" "").replace "*" ""
    trimmed ((u.splitOn "Requirement:").getLast!)
  let mut out : Array (String × String) := #[]
  let mut from_ : Option String := none
  for l in lines do
    let u := trimmed ((l.replace "`" "").replace "*" "")
    let u := trimmed (u.dropWhile (fun c => c == '-' || c == ' ')).toString
    if u.startsWith "FROM:" then from_ := some (nameIn l)
    else if u.startsWith "TO:" then
      if let some f := from_ then out := out.push (f, nameIn l)
      from_ := none
  return out.toList

/-- One delta spec: the requirements under each of its sections. -/
def deltaOf (area text : String) : Delta := Id.run do
  let mut d : Delta := { area }
  let mut sec := ""
  let mut chunk : Array String := #[]
  let close := fun (d : Delta) (sec : String) (chunk : Array String) =>
    let rs := requirementsOf area ("\n".intercalate chunk.toList)
    match sec with
    | "added" => { d with added := d.added ++ rs }
    | "modified" => { d with modified := d.modified ++ rs }
    | "removed" => { d with removed := d.removed ++ rs.map (·.name) }
    | "renamed" => { d with renamed := d.renamed ++ renamesOf chunk.toList }
    | _ => d
  for line in text.splitOn "\n" do
    match sectionOf line with
    | some s => d := close d sec chunk; sec := s; chunk := #[]
    | none => chunk := chunk.push line
  return close d sec chunk

/-- The checklist lines of a tasks file: `- [ ] text` open, `- [x] text` done. -/
def tasksOf (text : String) : List Task :=
  (text.splitOn "\n").filterMap fun line =>
    let t := trimmed line
    if t.startsWith "- [ ]" then some { text := trimmed (t.drop 5).toString, done := false }
    else if t.startsWith "- [x]" || t.startsWith "- [X]" then some { text := trimmed (t.drop 5).toString, done := true }
    else none

/-- The names a task writes in backquotes, `like this`. -/
def quotedNames (t : String) : List String :=
  let parts := t.splitOn "`"
  ((List.range parts.length).filter (· % 2 == 1)).filterMap fun i =>
    if i + 1 < parts.length then some (trimmed parts[i]!) else none

def modal (text : String) : Bool :=
  ["SHALL", "MUST", "SHOULD", "MAY"].any fun w => (text.splitOn w).length > 1

/-! ## Scenarios that contradict in words (clause selfhost.requirements.openspec.spectra)

Before any message is named, two scenarios contradict when they share a trigger and one forbids what the
other requires: a feature needs its trigger possible, the guarantee forbids its response, so no system
satisfies both. Decided from the words alone. -/

/-- A text's words, lowercase, letters and digits only. -/
def wordsOf (t : String) : List String :=
  ((t.toLower.toList.map fun c => if c.isAlphanum then c else ' ') |> String.ofList).splitOn " " |>.filter (!·.isEmpty)

/-- The words a requirement's modality and negation add, dropped before comparing what is done. -/
def modalWords : List String := ["shall", "must", "should", "will", "does", "do", "not", "never"]

/-- A scenario's trigger (its WHEN steps' words) and its THEN clauses, each with whether it forbids and
its words with modality and negation dropped. -/
def readScenario (steps : List String) : List String × List (Bool × List String) :=
  let ss := Ears.stepsOf steps
  let whenW := wordsOf (" ".intercalate ((ss.filter (·.1 == "WHEN")).map (·.2)))
  let thens := (ss.filter (·.1 == "THEN")).flatMap fun (_, t) => (Ears.clauses t).map fun c =>
    -- a possibility to leave a message out (be able to not send) forbids nothing
    (Ears.forbids c && !Ears.saysMay c, (wordsOf c).filter (!modalWords.contains ·))
  (whenW, thens)

/-- The pairs of scenarios in `xs` (each a label and its steps), with `ys` beside them (compared with
`xs` but not among themselves), that contradict in words: the label of each, the trigger, and the
required and forbidden clauses. -/
def contradictionsIn (xs ys : List (String × List String)) : List (String × String × String × String × String) := Id.run do
  let mut out : Array (String × String × String × String × String) := #[]
  let all := xs ++ ys
  for (i, (la, sa)) in xs.zipIdx.map (fun (x, i) => (i, x)) do
    for (j, (lb, sb)) in all.zipIdx.map (fun (x, j) => (j, x)) do
      -- each pair once: within xs by index, and every x against every y
      if j < xs.length && j ≤ i then continue
      let (wa, ta) := readScenario sa
      let (wb, tb) := readScenario sb
      if wa.isEmpty || wa != wb then continue
      let clash (req forb : List (Bool × List String)) : Option (List String × List String) :=
        req.findSome? fun (f1, r) => if f1 then none else
          forb.findSome? fun (f2, x) => if f2 && x.length ≥ 2 && r.take x.length == x then some (r, x) else none
      match clash ta tb, clash tb ta with
      | some (r, x), _ => out := out.push (la, lb, " ".intercalate wa, " ".intercalate r, " ".intercalate x)
      | none, some (r, x) => out := out.push (lb, la, " ".intercalate wa, " ".intercalate r, " ".intercalate x)
      | none, none => pure ()
  return out.toList

/-- The scenarios of these requirements, labelled requirement / scenario. -/
def labelled (rs : List Requirement) : List (String × List String) :=
  rs.flatMap fun r => r.scenarios.map fun (n, st) => (s!"{r.name} / {n}", st)

/-- Contradictions in words, as findings: within the main specs, within each open change's ADDED and
MODIFIED requirements, and between a change and the main requirements it leaves in place. -/
def contradictions (main : List Requirement) (changes : List Change) : List String :=
  let say (whose : String) (c : String × String × String × String × String) : String :=
    let (req, forb, trig, r, x) := c
    s!"{whose}scenarios {req} and {forb} contradict: when {trig}, the first requires \"{r}\" and the second forbids \"{x}\"; a feature needs its trigger possible and the guarantee forbids its response, so no system satisfies both (decided from the words alone; bind them to messages to check over a protocol)"
  let inMain := (contradictionsIn (labelled main) []).map (say "")
  let inChanges := (changes.filter (!·.archived)).flatMap fun c =>
    let mine := c.deltas.flatMap fun d => d.added ++ d.modified
    let replaced := c.deltas.flatMap fun d => (d.modified.map (d.area, ·.name)) ++ (d.removed.map (d.area, ·))
    let kept := main.filter fun r => !replaced.contains (r.area, r.name)
    (contradictionsIn (labelled mine) (labelled kept)).map (say s!"change {c.name}: ")
  inMain ++ inChanges

/-- What can be decided from the files alone (selfhost.requirements.openspec). `standingOf` gives a
LeanFM requirement's standing by name, none when no LeanFM requirement has that name. -/
def findings (main : List Requirement) (changes : List Change) (standingOf : String → Option String) : List String :=
  let has (area name : String) := main.any fun r => r.area == area && r.name == name
  let perReq := main.flatMap fun r =>
    (if modal r.text then [] else [s!"{r.area}: requirement {r.name} says none of SHALL, MUST, SHOULD or MAY"]) ++
    (if r.scenarios.isEmpty then [s!"{r.area}: requirement {r.name} has no scenario"] else [])
  let twice := (main.map fun r => (r.area, r.name)).eraseDups.filterMap fun (a, n) =>
    if (main.filter fun r => r.area == a && r.name == n).length > 1 then some s!"{a}: requirement {n} is named twice" else none
  let open_ := changes.filter (!·.archived)
  let perChange := open_.flatMap fun c => c.deltas.flatMap fun d =>
    -- a rename: its old name must exist, its new one must not; the new name then exists for the
    -- change's MODIFIED requirements (OpenSpec applies renames first)
    (d.renamed.filterMap fun (o, _) => if has d.area o then none
      else some s!"change {c.name}: renames {d.area} requirement {o}, which {d.area} does not have") ++
    (d.renamed.filterMap fun (o, n) => if has d.area n then some s!"change {c.name}: renames {d.area} requirement {o} to {n}, which {d.area} already has" else none) ++
    (d.modified.filterMap fun r => if has d.area r.name || d.renamed.any (·.2 == r.name) then none
      else some s!"change {c.name}: modifies {d.area} requirement {r.name}, which {d.area} does not have") ++
    (d.removed.filterMap fun n => if has d.area n then none
      else some s!"change {c.name}: removes {d.area} requirement {n}, which {d.area} does not have") ++
    (d.added.filterMap fun r => if has d.area r.name then some s!"change {c.name}: adds {d.area} requirement {r.name}, which {d.area} already has" else none)
  let touched (c : Change) : List (String × String) :=
    c.deltas.flatMap fun d => (d.added.map (d.area, ·.name)) ++ (d.modified.map (d.area, ·.name)) ++ (d.removed.map (d.area, ·)) ++
      (d.renamed.flatMap fun (o, n) => [(d.area, o), (d.area, n)])
  let pairs := (List.range open_.length).flatMap fun i => ((List.range open_.length).filter (· > i)).map fun j => (open_[i]!, open_[j]!)
  let collide := pairs.flatMap fun (a, b) =>
    ((touched a).filter (touched b).contains).eraseDups.map fun (area, n) =>
      s!"changes {a.name} and {b.name} both touch {area} requirement {n}"
  let tasks := open_.flatMap fun c => (c.tasks.filter (·.done)).flatMap fun t =>
    (quotedNames t.text).filterMap fun n =>
      match standingOf n with
      | some s => if s == "sorry" || s == "failing" then some s!"change {c.name}: task \"{t.text}\" is ticked, but requirement {n} stands {s}" else none
      | none => if main.any (·.name == n) || open_.any (fun c2 => (touched c2).any (·.2 == n))
          then some s!"change {c.name}: task \"{t.text}\" is ticked, but no LeanFM requirement named {n} backs it" else none
  perReq ++ twice ++ perChange ++ collide ++ tasks ++ contradictions main changes

/-- A project's reports/open-questions.md (selfhost.requirements.openspec.ears): the questions, then the
scenarios that stay sorry for another reason; written by make ears, started by project_init. -/
def agendaMd (name : String) (questions others : List String) (unnamed : List String := []) : String :=
  let items (xs : List String) := if xs.isEmpty then ["- none"] else xs.map ("- " ++ ·)
  "\n".intercalate ([s!"# {name}: open questions", "",
    "Written by make ears from openspec_check (clause selfhost.requirements.openspec.ears); do not edit.",
    "Each line is a requirement that does not convert to CTL yet: the next conversation's agenda.", "",
    "## Which message is meant", ""] ++ items questions ++ ["", "## Not translated yet", ""] ++ items others ++
    ["", "## Possible, and named by no scenario: what must follow each?", ""] ++ items unnamed) ++ "\n"

def requirementJson (r : Requirement) : Json :=
  Json.mkObj [("area", Json.str r.area), ("name", Json.str r.name), ("text", Json.str r.text),
    ("scenarios", Json.arr (r.scenarios.toArray.map fun (n, bs) => Json.mkObj [("name", Json.str n), ("steps", toJson bs)]))]

def changeJson (c : Change) : Json :=
  Json.mkObj [("name", Json.str c.name), ("archived", Json.bool c.archived),
    ("deltas", Json.arr (c.deltas.toArray.map fun d => Json.mkObj [("area", Json.str d.area),
      ("added", toJson (d.added.map (·.name))), ("modified", toJson (d.modified.map (·.name))), ("removed", toJson d.removed),
      ("renamed", Json.arr (d.renamed.toArray.map fun (o, n) => Json.mkObj [("from", Json.str o), ("to", Json.str n)]))])),
    ("tasks", Json.arr (c.tasks.toArray.map fun t => Json.mkObj [("text", Json.str t.text), ("done", Json.bool t.done)]))]

end LeanFM.OpenSpec
