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
  -- whether the line before continues a criterion: a numbered line, or a continuation of one
  let mut cont := false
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
      -- an indented line right after a criterion continues it (a criterion wrapped over lines)
      else if !t.isEmpty && (line.startsWith " " || line.startsWith "\t") && !r.criteria.isEmpty && cont then
        let last := r.criteria.getLast!
        cur := some { r with criteria := r.criteria.dropLast ++ [{ last with text := last.text ++ " " ++ t }] }
    cont := (numbered line).isSome || (cont && !t.isEmpty && (line.startsWith " " || line.startsWith "\t") && !t.startsWith "#")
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

/-- Whether a text has an odd number of backquotes: a name begun and never closed, which `quoted`
would drop without a word. -/
def odd (t : String) : Bool := (t.toList.filter (· == '`')).length % 2 == 1

/-- The names a text writes in backquotes. -/
def quoted (t : String) : List String :=
  let parts := t.splitOn "`"
  ((List.range parts.length).filter (· % 2 == 1)).filterMap fun i =>
    if i + 1 < parts.length then some (trimmed parts[i]!) else none

/-- A time bound or a count the text states, which the translation would drop: "within 2 seconds", "every
5 minutes", "after 30 s", "at least 3 times". Decided without it, a proof would claim more than was
checked, so such a criterion stays sorry (none when the text states none). Read from the words alone:
a number followed by a unit of time, or a count of times. -/
def droppedBound (text : String) : Option String := Id.run do
  let units := ["ms", "millisecond", "milliseconds", "s", "sec", "secs", "second", "seconds", "minute", "minutes",
    "min", "mins", "hour", "hours", "h", "day", "days", "week", "weeks"]
  let words := ((upper text).toLower.splitOn " ").map (fun w => String.ofList (w.toList.filter fun c => c.isAlphanum || c == '.'))
  let words := words.filter (!·.isEmpty)
  for (w, i) in words.zipIdx do
    let digits := w.toList.takeWhile Char.isDigit
    if digits.isEmpty then continue
    let rest := String.ofList (w.toList.dropWhile fun c => c.isDigit || c == '.')
    let next := words[i + 1]?.getD ""
    if units.contains rest || (rest.isEmpty && units.contains next) then
      return some s!"it states a time bound ({w}{if rest.isEmpty then " " ++ next else ""}), which LeanFM does not translate yet"
    if rest.isEmpty && (next == "times" || next == "time") then
      return some s!"it states a count ({w} {next}), which LeanFM does not translate yet"
  if words.contains "once" && (words.contains "least" || words.contains "most" || words.contains "exactly") then
    return some "it states a count (once), which LeanFM does not translate yet"
  return none

/-- Whether a text says NOT or never, as a word. -/
def forbids (t : String) : Bool :=
  let ws := (upper t).splitOn " " |>.map (fun w => String.ofList (w.toList.filter Char.isAlpha))
  ws.contains "NOT" || ws.contains "NEVER"

/-- The clauses of a step: split at commas, semicolons, and " and " or " but " (any case). -/
def clauses (t : String) : List String :=
  let marked := ((((t.replace "," "|").replace ";" "|").replace " and " "|").replace " AND " "|").replace " but " "|" |>.replace " BUT " "|"
  (marked.splitOn "|").map trimmed |>.filter (!·.isEmpty)

/-- Whether a step forbids message `m`: NOT or never stands in the clause that names `m`, so a negation
about something else ("does not crash and sends `R`") never turns a feature into its opposite. -/
def forbidsMessage (step m : String) : Bool :=
  (clauses step).any fun c => (quoted c).contains m && forbids c

/-- An exception or hedge the text states, which the translation would drop: unless, except, only if, if
possible, where possible, when possible, if applicable, as needed. Decided without it, a disproof would
be a finding against a requirement that may hold, so such a criterion stays sorry. -/
def droppedException (text : String) : Option String :=
  let u := " " ++ ((upper text).toList.map (fun c => if c.isAlpha then c else ' ') |> String.ofList) ++ " "
  let u := (u.splitOn " ").filter (!·.isEmpty) |> " ".intercalate |> (" " ++ · ++ " ")
  let words := ["UNLESS", "EXCEPT", "ONLY IF", "IF POSSIBLE", "WHERE POSSIBLE", "WHEN POSSIBLE", "IF APPLICABLE",
    "WHERE APPLICABLE", "AS NEEDED", "WHEN NEEDED", "IF NEEDED"]
  -- timing without a number is a bound too: eventually is weaker than immediately
  let timing := ["IMMEDIATELY", "AT ONCE", "RIGHT AWAY", "INSTANTLY", "PROMPTLY", "WITHOUT DELAY", "BEFORE"]
  match (words.find? fun w => (u.splitOn s!" {w} ").length > 1) with
  | some w => some s!"it states an exception ({w.toLower}), which LeanFM does not translate yet"
  | none => (timing.find? fun w => (u.splitOn s!" {w} ").length > 1).map fun w =>
      s!"it states a time bound ({w.toLower}), which LeanFM does not translate yet"

/-- What the translation would drop from a text: a time bound, a count or an exception. -/
def dropped (text : String) : Option String := (droppedBound text).orElse fun _ => droppedException text

/-- Why a criterion whose trigger is the absence of a message stays sorry. -/
def absentTrigger : String := "its trigger is a message that does not happen, which on(T) cannot say; LeanFM does not translate it yet"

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
    if odd c.text then { pattern := pat, formula := none, why := "it has an unmatched backquote, so a message name is cut short", unknown } else
    if let some why := dropped c.text then { pattern := pat, formula := none, why, unknown } else
    match one cond, one resp with
    | .ok t, .ok _ =>
      if forbidsMessage cond t then { pattern := pat, formula := none, why := absentTrigger, unknown } else
      match one resp with
      | .error _ => { pattern := pat, formula := none, why := "", unknown }
      | .ok r =>
      -- SHALL NOT, or NOT or never in the clause naming r: a prohibition, so a guarantee that r never
      -- follows, whatever the pattern; never read as if it required r
      if forbidsMessage resp r then
        { pattern := .unwanted, formula := some s!"(weaklyImplies (on {t}) (never (on {r})))", why := "", unknown, trigger := t, response := r }
      else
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
  let thenText := part "THEN"
  let resp := match (quoted thenText).filter messages.contains with | [m] => m | _ => ""
  let guarantee := resp != "" && (ss.filter (·.1 == "THEN")).any (forbidsMessage ·.2 resp)
  let pat : Pattern := if guarantee then .unwanted else .event
  if !(ss.any (·.1 == "WHEN")) then { pattern := .none_, formula := none, why := "it has no WHEN step", unknown }
  else if !(ss.any (·.1 == "THEN")) then { pattern := .none_, formula := none, why := "it has no THEN step", unknown }
  else if odd all then { pattern := pat, formula := none, why := "it has an unmatched backquote, so a message name is cut short", unknown }
  else if let some why := dropped all then { pattern := pat, formula := none, why, unknown }
  else if !((quoted (part "GIVEN")).filter messages.contains).isEmpty then
    { pattern := pat, formula := none, why := "a GIVEN naming a message is not translated yet", unknown }
  else match one (part "WHEN"), one (part "THEN") with
    | .ok t, .ok _ =>
      if forbidsMessage (part "WHEN") t then { pattern := pat, formula := none, why := absentTrigger, unknown } else
      let r := resp
      let f := if guarantee then s!"(weaklyImplies (on {t}) (never (on {r})))" else s!"(leadsTo (on {t}) (on {r}))"
      { pattern := pat, formula := some f, why := "", unknown, trigger := t, response := r }
    | .error e, _ => { pattern := pat, formula := none, why := s!"its WHEN {e}", unknown }
    | _, .error e => { pattern := pat, formula := none, why := s!"its THEN {e}", unknown }

/-! ## Terms (clause selfhost.requirements.openspec.terms)

A term binds a phrase the specs use to a message, the kept answer to "which message does this mean?". -/

/-- `step` with each bound phrase it contains (without case, as whole words) followed by its message in
backquotes, unless the step already names that message. -/
def bindTerms (terms : List (String × String)) (step : String) : String := Id.run do
  let mut out := step
  for (phrase, msg) in terms do
    if phrase.trimAscii.isEmpty || (quoted out).contains msg then continue
    let cs := out.toList
    let lower := out.toLower.toList
    let p := phrase.toLower.toList
    let n := p.length
    let mut acc : List Char := []
    let mut i := 0
    let mut done := false
    while i < cs.length do
      let atPhrase := (lower.drop i).take n == p
      let before := i == 0 || !(cs[i - 1]!).isAlphanum
      let after := i + n ≥ cs.length || !(cs[i + n]!).isAlphanum
      if !done && atPhrase && before && after then
        acc := acc ++ (cs.drop i).take n
        acc := acc ++ s!" `{msg}`".toList
        i := i + n
        done := true  -- once per step: the message is named
      else
        acc := acc ++ [cs[i]!]
        i := i + 1
    out := String.ofList acc
  return out

/-! ## OpenSpec to EARS (clause selfhost.requirements.openspec.ears)

The step from OpenSpec to EARS in the workflow, written from a scenario's translation, so that reading
the criterion back (translate) gives the scenario's formula. -/

/-- A scenario's EARS criterion: WHEN for a feature, IF for a guarantee, or, when the scenario does not
translate, a sentence naming it and why (no EARS pattern, so it reads back as sorry). -/
def earsOf (name : String) (tr : Translation) : String :=
  match tr.formula with
  | some f =>
    if f.startsWith "(weaklyImplies" then s!"IF `{tr.trigger}` is sent THEN THE SYSTEM SHALL NOT send `{tr.response}`"
    else s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL send `{tr.response}`"
  | none =>
    -- no backquote and no SHALL, so the sentence reads back as no EARS pattern: sorry
    let plain (t : String) := ((t.replace "`" "'").replace "\n" " ").replace "SHALL" "must" |>.replace "shall" "must" |>.replace "Shall" "must"
    let clean := plain name
    s!"The scenario \"{clean}\" does not go into EARS yet: {plain tr.why}"

/-- A requirements.md, as Kiro writes one, for these requirements' scenarios: requirement N's scenario k
is criterion N.k. `scenarios` gives each requirement's name and its scenarios (name and steps). -/
def requirementsMd (title intro : String) (messages : List String)
    (reqs : List (String × List (String × List String))) : String :=
  let reqText := reqs.zipIdx.map fun ((name, scs), i) =>
    let crit := scs.zipIdx.map fun ((sname, steps), k) => s!"{k + 1}. {earsOf sname (translateScenario messages steps)}"
    s!"### Requirement {i + 1}: {name.replace "\n" " "}\n\n#### Acceptance Criteria\n\n" ++ "\n".intercalate crit
  s!"# Requirements Document\n\n## Introduction\n\n{title}: {intro}\n\n## Requirements\n\n" ++ "\n\n".intercalate reqText ++ "\n"

end LeanFM.Ears
