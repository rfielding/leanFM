import Lean.Data.Json

/-! # Kiro specs in EARS, read and translated to CTL by pattern alone (clause selfhost.requirements.kiro)

A Kiro requirements.md numbers its requirements (`### Requirement N`) and their acceptance criteria
(`1.`, `2.`, ... under each), written in EARS: WHEN t THE system SHALL r, IF t THEN THE system SHALL r,
WHILE s ..., WHERE f ..., THE system SHALL r. A criterion whose trigger and response each name exactly
one message in backquotes translates mechanically: an event-driven one to (leadsTo (on T) (on R)), a
feature with strong implication; an unwanted-behavior one to (weaklyImplies (on T) (inevitably (on R))),
a guarantee with weak implication. Everything else stays sorry, saying why. Pure: KiroView reads the
files and decides the formulas. -/

namespace LeanFM.Ears
open Lean

inductive Pattern | event | unwanted | state | optional | ubiquitous | none_
  deriving Repr, BEq, Inhabited

def Pattern.name : Pattern → String
  | .event => "event-driven" | .unwanted => "unwanted behavior" | .state => "state-driven"
  | .optional => "optional feature" | .ubiquitous => "ubiquitous" | .none_ => "no EARS pattern"

structure Criterion where
  id : String
  text : String
  deriving Repr, Inhabited

structure Requirement where
  number : String
  title : String
  criteria : List Criterion
  deriving Repr, Inhabited

structure Task where
  text : String
  done : Bool
  refs : List String
  deriving Repr, Inhabited, BEq

def trimmed (s : String) : String := s.trimAscii.toString

/-- `N. text` as (N, text), or none. -/
def numbered (line : String) : Option (String × String) :=
  let t := trimmed line
  let digits := String.ofList (t.toList.takeWhile Char.isDigit)
  if digits.isEmpty then none
  else
    let rest := (t.drop digits.length).toString
    if rest.startsWith ". " then some (digits, trimmed (rest.drop 2).toString) else none

/-- The requirements of a requirements.md: each `### Requirement N` heading (an optional `: title` after
it) and the numbered lines after it, the acceptance criteria, numbered N.k. -/
def requirementsOf (text : String) : List Requirement := Id.run do
  let mut out : Array Requirement := #[]
  let mut cur : Option Requirement := none
  for line in text.splitOn "\n" do
    let t := trimmed line
    if t.startsWith "### Requirement" then
      if let some r := cur then out := out.push r
      let rest := trimmed (t.drop "### Requirement".length).toString
      let num := String.ofList (rest.toList.takeWhile Char.isDigit)
      let title := trimmed ((rest.drop num.length).toString.dropWhile (fun c => c == ':' || c == ' ')).toString
      cur := some { number := num, title, criteria := [] }
    else if t.startsWith "## " || t.startsWith "# " then
      if let some r := cur then out := out.push r
      cur := none
    else if let some r := cur then
      if let some (k, body) := numbered line then
        cur := some { r with criteria := r.criteria ++ [{ id := s!"{r.number}.{k}", text := body }] }
  if let some r := cur then out := out.push r
  return out.toList

/-- The tasks of a tasks.md: each checklist line, and the criteria a following `_Requirements: ..._`
line names. -/
def tasksOf (text : String) : List Task := Id.run do
  let mut out : Array Task := #[]
  for line in text.splitOn "\n" do
    let t := trimmed line
    let box := if t.startsWith "- [x]" || t.startsWith "- [X]" then some true else if t.startsWith "- [ ]" then some false else none
    match box with
    | some d => out := out.push { text := trimmed (t.drop 5).toString, done := d, refs := [] }
    | none =>
      let u := (t.replace "_" "").replace "*" ""
      if u.startsWith "- Requirements:" || u.startsWith "Requirements:" then
        let list := trimmed ((u.splitOn "Requirements:").getLast!)
        let refs := (list.splitOn ",").map trimmed |>.filter (!·.isEmpty)
        if out.size > 0 then
          out := out.modify (out.size - 1) fun tk => { tk with refs := tk.refs ++ refs }
  return out.toList

def upper (s : String) : String := s.toUpper

/-- The text after the first occurrence of a word (as a whole word, any case), or none. -/
def afterWord (s word : String) : Option (String × String) :=
  let u := upper s
  let parts := u.splitOn (" " ++ word ++ " ")
  if parts.length < 2 then none
  else
    let pre := parts.head!.length
    some ((s.take pre).toString, (s.drop (pre + word.length + 2)).toString)

/-- A criterion's EARS pattern, its trigger (or state or feature) and its response. -/
def classify (text : String) : Pattern × String × String :=
  let u := upper (trimmed text)
  let shall := afterWord (" " ++ trimmed text) "SHALL"
  match shall with
  | none => (.none_, "", "")
  | some (pre, response) =>
    let pre := trimmed pre
    let up := upper pre
    let lead := fun (w : String) => (trimmed (pre.drop w.length).toString)
    let pat :=
      if u.startsWith "WHEN " then .event
      else if u.startsWith "IF " then .unwanted
      else if u.startsWith "WHILE " then .state
      else if u.startsWith "WHERE " then .optional
      else if up.startsWith "THE " then .ubiquitous
      else .none_
    let cond := match pat with
      | .event => lead "WHEN" | .unwanted => lead "IF" | .state => lead "WHILE" | .optional => lead "WHERE" | _ => ""
    (pat, cond, trimmed response)

/-- The names a text writes in backquotes. -/
def quoted (t : String) : List String :=
  let parts := t.splitOn "`"
  ((List.range parts.length).filter (· % 2 == 1)).filterMap fun i =>
    if i + 1 < parts.length then some (trimmed parts[i]!) else none

/-- A criterion translated: its pattern, and either a formula or why it stays sorry. A backquoted name
that is not one of `messages` is reported in `unknown`, never silently sorry. -/
structure Translation where
  pattern : Pattern
  formula : Option String
  why : String
  unknown : List String
  /-- the trigger and response messages, when it translates -/
  trigger : String := ""
  response : String := ""
  deriving Repr, Inhabited

def translate (messages : List String) (c : Criterion) : Translation :=
  let (pat, cond, resp) := classify c.text
  let names := quoted c.text
  let unknown := names.filter (!messages.contains ·)
  let one (part : String) : Except String String :=
    match (quoted part).filter messages.contains with
    | [m] => .ok m
    | [] => .error "names no message of the protocol"
    | _ => .error "names two messages"
  match pat with
  | .event | .unwanted =>
    match one cond, one resp with
    | .ok t, .ok r =>
      let f := if pat == .event then s!"(leadsTo (on {t}) (on {r}))" else s!"(weaklyImplies (on {t}) (inevitably (on {r})))"
      { pattern := pat, formula := some f, why := "", unknown, trigger := t, response := r }
    | .error e, _ => { pattern := pat, formula := none, why := s!"its trigger {e}", unknown }
    | _, .error e => { pattern := pat, formula := none, why := s!"its response {e}", unknown }
  | .none_ => { pattern := pat, formula := none, why := "it follows no EARS pattern", unknown }
  | p => { pattern := p, formula := none, why := s!"LeanFM does not translate the {p.name} pattern yet", unknown }

/-! ## OpenSpec scenarios (clause selfhost.requirements.openspec.scenarios)

A scenario's steps are read by their first word, GIVEN, WHEN, THEN or AND (AND continues the step
before it), with or without `**` around the word. -/

/-- A step's kind and its text after the word; AND takes the kind before it. -/
def stepsOf (steps : List String) : List (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut last := ""
  for st in steps do
    let t := trimmed (((trimmed st).dropWhile (fun c => c == '-' || c == ' ')).toString.replace "**" "" |>.replace "*" "")
    let w := upper (String.ofList (t.toList.takeWhile Char.isAlpha))
    let rest := trimmed (t.drop w.length).toString
    let kind := if ["GIVEN", "WHEN", "THEN"].contains w then w else if w == "AND" then last else ""
    if kind != "" then
      out := out.push (kind, rest)
      last := kind
  return out.toList

/-- Whether a THEN step forbids its message: it says NOT or never, as a word. -/
def forbids (t : String) : Bool :=
  let ws := (upper t).splitOn " " |>.map (fun w => String.ofList (w.toList.filter Char.isAlpha))
  ws.contains "NOT" || ws.contains "NEVER"

/-- A scenario translated: WHEN `T` THEN `R` is (leadsTo (on T) (on R)), a feature; a THEN that says NOT
or never makes it (weaklyImplies (on T) (never (on R))), a guarantee. Anything else stays sorry. -/
def translateScenario (messages : List String) (steps : List String) : Translation :=
  let ss := stepsOf steps
  let all := String.intercalate " " (ss.map (·.2))
  let unknown := (quoted all).filter (!messages.contains ·)
  let part (k : String) := String.intercalate " " ((ss.filter (·.1 == k)).map (·.2))
  let one (text : String) : Except String String :=
    match (quoted text).filter messages.contains with
    | [m] => .ok m
    | [] => .error "names no message of the protocol"
    | _ => .error "names two messages"
  let guarantee := (ss.filter (·.1 == "THEN")).any (forbids ·.2)
  let pat : Pattern := if guarantee then .unwanted else .event
  if !(ss.any (·.1 == "WHEN")) then { pattern := .none_, formula := none, why := "it has no WHEN step", unknown }
  else if !(ss.any (·.1 == "THEN")) then { pattern := .none_, formula := none, why := "it has no THEN step", unknown }
  else if !((quoted (part "GIVEN")).filter messages.contains).isEmpty then
    { pattern := pat, formula := none, why := "a GIVEN naming a message is not translated yet", unknown }
  else match one (part "WHEN"), one (part "THEN") with
    | .ok t, .ok r =>
      let f := if guarantee then s!"(weaklyImplies (on {t}) (never (on {r})))" else s!"(leadsTo (on {t}) (on {r}))"
      { pattern := pat, formula := some f, why := "", unknown, trigger := t, response := r }
    | .error e, _ => { pattern := pat, formula := none, why := s!"its WHEN {e}", unknown }
    | _, .error e => { pattern := pat, formula := none, why := s!"its THEN {e}", unknown }

end LeanFM.Ears
