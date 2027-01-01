import Lean.Data.Json
import LeanFM.Session.Types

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

/-- A response's deadline (selfhost.requirements.ears.deadlines): `within N unit` taken off the text,
answered as the deadline as written (such as 200 ms) and the text without it; none when the text
says no such thing. -/
def deadlineOf (text : String) : Option (String × String) := Id.run do
  let units := ["ms", "millisecond", "milliseconds", "s", "sec", "secs", "second", "seconds", "minute", "minutes",
    "min", "mins", "hour", "hours", "h", "day", "days", "week", "weeks"]
  let toks := (text.splitOn " ").filter (!·.isEmpty)
  let clean (w : String) := String.ofList (w.toLower.toList.filter fun c => c.isAlphanum || c == '.')
  for (w, i) in toks.zipIdx do
    if clean w != "within" then continue
    let n := clean (toks[i + 1]?.getD "")
    let digits := n.toList.takeWhile fun c => c.isDigit || c == '.'
    if digits.isEmpty || !(digits.head!.isDigit) then continue
    let rest := String.ofList (n.toList.drop digits.length)
    if units.contains rest then
      return some (n, " ".intercalate (toks.take i ++ toks.drop (i + 2)))
    let u := clean (toks[i + 2]?.getD "")
    if rest.isEmpty && units.contains u then
      return some (s!"{String.ofList digits} {u}", " ".intercalate (toks.take i ++ toks.drop (i + 3)))
  return none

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
  -- before it is an order between messages, not a time bound (selfhost.requirements.ears.shapes)
  let u := ((u.replace " BEFORE THE CONVERSATION ENDS " " ENDS ").replace " BEFORE THE SESSION ENDS " " ENDS ").replace " BEFORE IT ENDS " " ENDS "
  let u := ((u.replace " BEFORE IT " " ALREADY ").replace " BEFORE THIS " " ALREADY ").replace " BEFORE THAT " " ALREADY "
  let words := ["UNLESS", "EXCEPT", "ONLY IF", "IF POSSIBLE", "WHERE POSSIBLE", "WHEN POSSIBLE", "IF APPLICABLE",
    "WHERE APPLICABLE", "AS NEEDED", "WHEN NEEDED", "IF NEEDED"]
  -- timing without a number is a bound too: eventually is weaker than immediately
  let timing := ["IMMEDIATELY", "AT ONCE", "RIGHT AWAY", "INSTANTLY", "PROMPTLY", "QUICKLY", "SOON", "SHORTLY", "WITHOUT DELAY", "BEFORE"]
  match (words.find? fun w => (u.splitOn s!" {w} ").length > 1) with
  | some w => some s!"it states an exception ({w.toLower}), which LeanFM does not translate yet"
  | none => (timing.find? fun w => (u.splitOn s!" {w} ").length > 1).map fun w =>
      s!"it states a time bound ({w.toLower}), which LeanFM does not translate yet"

/-! ### Amounts and conditions (clause selfhost.requirements.ears.units) -/

/-- Units as prose spells them, beside the names of Units.table. Times are droppedBound's. -/
def unitWords : List String :=
  ["gram", "grams", "kilogram", "kilograms", "milligram", "milligrams", "tonne", "tonnes", "meter", "meters", "metre", "metres",
   "kilometer", "kilometers", "kilometre", "kilometres", "centimeter", "centimeters", "centimetre", "centimetres",
   "millimeter", "millimeters", "millimetre", "millimetres", "degree", "degrees", "celsius", "fahrenheit", "kelvin", "percent",
   "byte", "bytes", "kilobyte", "kilobytes", "megabyte", "megabytes", "gigabyte", "gigabytes", "liter", "liters", "litre", "litres",
   "month", "months", "quarter", "quarters", "year", "years",
   "dollar", "dollars", "cent", "cents", "euro", "euros", "pound", "pounds", "yen", "usd", "eur", "gbp", "jpy", "cny", "inr", "cad", "aud", "chf",
   "watt", "watts", "kilowatt", "kilowatts", "volt", "volts", "amp", "amps", "joule", "joules", "hertz", "pascal", "pascals", "newton", "newtons"]

/-- Whether a word beside a number says what it is in: a unit's name (A excepted, which is more often
an article), a compound of them, or its word. -/
def unitWord (w : String) : Bool :=
  unitWords.contains w.toLower || (w != "A" && w != "1" && (w.toList.head?.map (fun c => !c.isDigit)).getD false && (Session.Units.parse w).isOk)

/-- A number and what follows it in the same word: 300g is (300, g), 1,000 is one number. -/
def splitNumber (w : String) : Option (String × String) :=
  let cs := w.toList
  let n := cs.takeWhile fun c => c.isDigit || c == '.' || c == ','
  if (n.head?.map Char.isDigit).getD false then some (String.ofList n, String.ofList (cs.drop n.length)) else none

/-- The words of a text outside its backquotes, without the punctuation at their ends. -/
def proseWords (text : String) : List String :=
  let parts := text.splitOn "`"
  let prose := " ".intercalate ((List.range parts.length).filterMap fun i => if i % 2 == 0 then parts[i]? else some "_")
  let edge (c : Char) : Bool := ",.;:()!?".contains c
  ((prose.splitOn " ").map fun w => ((w.dropWhile edge).dropEndWhile edge).toString).filter (!·.isEmpty)

/-- Whether a word is a time of day, 09:00 or 5pm, given the word after it. -/
def timeOfDay (w next : String) : Bool :=
  let half (x : String) := ["am", "pm", "a.m", "p.m"].contains x.toLower
  let digits (s : String) := !s.isEmpty && s.toList.all Char.isDigit
  let clock := match w.splitOn ":" with
    | h :: m :: rest => digits h && h.length ≤ 2 && (m.take 2).toString.length == 2 && digits (m.take 2).toString && rest.length ≤ 1
    | _ => false
  clock || match splitNumber w with
    | some (_, rest) => half rest || (rest.isEmpty && half next)
    | none => false

/-- A date, a time of day, a weekday or a count of business days the prose states: each needs a zone or
a calendar to mean one thing, and no formula would carry it. -/
def droppedDate (text : String) : Option String := Id.run do
  let words := proseWords text
  let clock (w : String) := some s!"it states a time ({w}) that no formula would carry, and a time means one thing only in a time zone; write it as a condition on a Point field whose unit names the zone, as in with `sent <= cutoff`, where cutoff : Point \"ms@UTC\" Nat"
  for (w, i) in words.zipIdx do
    let next := words[i + 1]?.getD ""
    if (splitNumber w).isSome && ["business", "working"].contains next.toLower then
      return some s!"it counts {next} days ({w} {next} days), which depend on a calendar of holidays and a time zone the sentence does not name"
    if timeOfDay w next then return clock (if w.toList.all Char.isDigit then s!"{w} {next}" else w)
    match w.splitOn "-" with
    | [y, m, d] => if y.length == 4 && [y, m, d].all (fun s => !s.isEmpty && s.toList.all Char.isDigit) then return clock w
    | _ => pure ()
    if ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"].contains w || ["noon", "midnight", "tomorrow"].contains w.toLower then
      return clock w
  return none

/-- An amount the prose states outside backquotes, which no formula would carry: weighing under 300 g,
costing $5. -/
def droppedAmount (text : String) : Option String := Id.run do
  let words := proseWords text
  let how := "that no formula would carry; write it as a condition on the response's fields, in backquotes, as in with `mass <= 300 g`"
  for (w, i) in words.zipIdx do
    if ["$", "€", "£", "¥"].any (w.startsWith ·) && (w.toList.any Char.isDigit || ((words[i + 1]?.getD "").toList.head?.map Char.isDigit).getD false) then
      return some s!"it states an amount ({w}) {how}"
    let some (n, rest) := splitNumber w | continue
    let u := if rest.isEmpty then words[i + 1]?.getD "" else rest
    if unitWord u then
      return some s!"it states an amount ({n} {u}) {how}"
  return none

/-- What the translation would drop from a text: a time bound, a count, an exception or an amount. -/
def dropped (text : String) : Option String :=
  (((droppedBound text).orElse fun _ => droppedException text).orElse fun _ => droppedDate text).orElse fun _ => droppedAmount text

/-- Whether a backquoted text is a condition rather than a name. -/
def isCondition (q : String) : Bool := q.toList.any fun c => c == '<' || c == '>' || c == '='

/-- A condition with each bare field read as the response's own; self.f and cause.f stay as written. -/
partial def ownFields : Session.Where.Expr → Session.Where.Expr
  | .path x f => if f.isEmpty then .path "self" [x] else .path x f
  | .neg e => .neg (ownFields e)
  | .not e => .not (ownFields e)
  | .unit e u => .unit (ownFields e) u
  | .conv e a b => .conv (ownFields e) a b
  | .bin op a b => .bin op (ownFields a) (ownFields b)
  | e => e

/-- A backquoted condition as the condition language writes its conjuncts: 300 g is 300 "g", a bare
field is the response's (self), and cause is the message it answers. -/
def conditionOf (q : String) : Except String (List String) := do
  let words := (q.splitOn " ").filter (!·.isEmpty)
  let mut out : List String := []
  let mut skip := false
  for (w, i) in words.zipIdx do
    if skip then skip := false; continue
    match splitNumber w with
    | some (n, rest) =>
      let next := words[i + 1]?.getD ""
      if !rest.isEmpty && unitWord rest then out := out ++ [s!"{n} \"{rest}\""]
      else if rest.isEmpty && unitWord next then out := out ++ [s!"{n} \"{next}\""]; skip := true
      else out := out ++ [w]
    | none => out := out ++ [w]
  let e ← Session.Where.parseUnits (" ".intercalate out)
  let e := ownFields e
  for (x, _) in e.paths do
    unless x == "self" || x == "cause" do
      throw s!"{x} is not self or cause; write a field of the response alone, and a field of the message it answers as cause.field"
  let rec split : Session.Where.Expr → List Session.Where.Expr
    | .bin "and" a b => split a ++ split b
    | e => [e]
  return (split e).map (·.render)

/-- A text without its backquoted conditions (and the with, where, whose or having before each), and
the conditions. -/
def takeConditions (t : String) : String × List String := Id.run do
  let parts := t.splitOn "`"
  if parts.length % 2 == 0 then return (t, [])
  let mut out := parts.headD ""
  let mut conds : List String := []
  let mut i := 1
  while i + 1 < parts.length do
    let q := parts[i]!
    if isCondition q then
      conds := conds ++ [trimmed q]
      let before := (out.trimAsciiEnd).toString
      let last := ((before.splitOn " ").getLastD "").toLower
      out := if ["with", "where", "whose", "having"].contains last then (before.dropEnd last.length).trimAsciiEnd.toString else before
      out := out ++ parts[i + 1]!
    else out := out ++ "`" ++ q ++ "`" ++ parts[i + 1]!
    i := i + 2
  return (out, conds)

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
  /-- every response message (several when joined by or), and the shape: eventually, inevitably, never,
  next or before (selfhost.requirements.ears.shapes) -/
  responses : List String := []
  shape : String := ""
  /-- the response's deadline, when it states one (within 200 ms), checked over runs, not by CTL -/
  deadline : String := ""
  /-- the role an ability names (canEnsure, canPrevent: selfhost.logic.atl) -/
  role : String := ""
  /-- a response of several parts (shapes all, allIf, allMay): each part's messages and shape -/
  parts : List (List String × String) := []
  /-- the conditions the response's values must keep, as written: mass <= 300 g (selfhost.requirements.ears.units) -/
  conditions : List String := []
  deriving Repr, Inhabited

/-! ### Response shapes (clause selfhost.requirements.ears.shapes) -/

/-- Whether a text says a word (whole word, any case). -/
def saysWord (t w : String) : Bool :=
  ((upper t).splitOn " " |>.map fun x => String.ofList (x.toList.filter Char.isAlpha)).contains w

/-- The messages a response names: one, or several joined by or with no and among them. -/
def responsesIn (messages : List String) (t : String) : Except String (List String) :=
  match ((quoted t).filter messages.contains).eraseDups with
  | [] => .error "names no message of the protocol"
  | [m] => .ok [m]
  | ms => if saysWord t "OR" && !saysWord t "AND" then .ok ms else .error "names two messages"

/-- NOT `Y` until `Z`: the forbidden message (named before until, in a clause that forbids it) and the
releasing one (named after until), each one message of the protocol. -/
def untilShape (messages : List String) (t : String) : Option (String × String) :=
  match (upper t).splitOn " UNTIL " with
  | [_, _] =>
    let cut := (t.toList.take ((upper t).splitOn " UNTIL ").head!.length) |> String.ofList
    let rest := (t.drop (cut.length + 7)).toString
    match (quoted cut).filter messages.contains, (quoted rest).filter messages.contains with
    | [y], [z] => if forbids cut then some (y, z) else none
    | _, _ => none
  | _ => none

/-- A trigger about the conversation itself (selfhost.requirements.ears.conversation): naming no message,
it starts or begins (inevitably R), it ends with R last (always (implies stop R)) or only after R
(precedes R stop), or at any point it can end (always (possibly stop)). The formula, the shape and
the responses. -/
def conversationShape (messages : List String) (trig resp : String) : Option (String × String × List String) :=
  if !((quoted trig).filter messages.contains).isEmpty then none else
  let t := upper trig
  let r := upper resp
  let says (x w : String) := ((x.splitOn " ").map fun y => String.ofList (y.toList.filter Char.isAlpha)).contains w
  let anyPoint := (t.splitOn "ANY POINT").length > 1 || (t.splitOn "ANYWHERE").length > 1 || (t.splitOn "ANY TIME").length > 1
  if anyPoint && (r.splitOn "ABLE TO END").length > 1 then some ("(always (possibly stop))", "canEnd", []) else
  let ms := ((quoted resp).filter messages.contains).eraseDups
  if ms.isEmpty then none else
  let rr := if ms.length == 1 then s!"(on {ms.head!})" else "(or " ++ " ".intercalate (ms.map fun m => s!"(on {m})") ++ ")"
  if ms.length > 1 && !(says r "OR" && !says r "AND") then none
  else if says t "STARTS" || says t "BEGINS" then some (s!"(inevitably {rr})", "fromStart", ms)
  else if says t "ENDS" && says r "LAST" then some (s!"(always (implies stop {rr}))", "atEnd", ms)
  else if says t "ENDS" && says r "ALREADY" then some (s!"(precedes {rr} stop)", "endAfter", ms)
  else none

/-- A response that names no message and says the conversation ends (END or ENDS, not with NOT,
BEFORE, MAY, ABLE, CAN or SHOULD): nothing follows the trigger (selfhost.requirements.ears.conversation). -/
def endsAfter (messages : List String) (resp : String) : Bool :=
  let words := (upper resp).splitOn " " |>.map fun y => String.ofList (y.toList.filter Char.isAlpha)
  ((quoted resp).filter messages.contains).isEmpty && (words.contains "END" || words.contains "ENDS") &&
    !(["NOT", "BEFORE", "MAY", "ABLE", "CAN", "SHOULD"].any words.contains)

/-- on(m) for one message, their or for several. -/
def anyOn (ms : List String) : String :=
  match ms with
  | [m] => s!"(on {m})"
  | _ => "(or " ++ " ".intercalate (ms.map fun m => s!"(on {m})") ++ ")"

/-- The formula a trigger and its response make, and its shape, by the response's words: a prohibition,
already or before it (an order), next, else eventually (or, under EARS IF, inevitably). -/
def shapeFormula (t : String) (ms : List String) (forbid : Bool) (resp : String) (ifPattern : Bool) : String × String :=
  let r := anyOn ms
  let up := upper resp
  -- MAY, or be able to: a possibility, a claim that the protocol allows it
  let may := (saysWord resp "MAY" && !saysWord resp "SHALL" && !saysWord resp "MUST") || (up.splitOn "BE ABLE TO").length > 1
  let beforeEnd := ["BEFORE THE CONVERSATION ENDS", "BEFORE THE SESSION ENDS", "BEFORE IT ENDS"].any fun p => (up.splitOn p).length > 1
  if forbid then (s!"(weaklyImplies (on {t}) (never {r}))", "never")
  else if may then
    if saysWord resp "NEXT" then (s!"(possibly (and (on {t}) (someNext {r})))", "mayNext")
    else (s!"(possibly (and (on {t}) (possibly {r})))", "may")
  else if beforeEnd then (s!"(stronglyImplies (on {t}) (allUnless (not stop) {r}))", "beforeEnd")
  else if saysWord resp "ALREADY" || ((upper resp).splitOn "BEFORE IT").length > 1 then (s!"(precedes {r} (on {t}))", "before")
  else if saysWord resp "NEXT" then (s!"(stronglyImplies (on {t}) (allNext {r}))", "next")
  else if ifPattern then (s!"(weaklyImplies (on {t}) (inevitably {r}))", "inevitably")
  else (s!"(leadsTo (on {t}) {r})", "eventually")

/-- An ability (selfhost.logic.atl): a response that says the role can ensure or can prevent its
messages (SHALL be able to ensure, can prevent), with the role named before it (THE `Shop` ...), in
the response or at the end of the trigger part; none when the response says no ability. -/
def canPhrase (trig resp : String) : Option (String × Option String) :=
  let up := upper resp
  let has := fun (p : String) => (up.splitOn p).length > 1
  let kind := if has "ABLE TO ENSURE" || has "CAN ENSURE" then some "ensure"
    else if has "ABLE TO PREVENT" || has "CAN PREVENT" then some "prevent" else none
  kind.map fun k =>
    -- the word after the last THE, in the response before its verb, else in the trigger part
    let subjectIn := fun (t : String) =>
      let parts := (upper t).splitOn "THE "
      if parts.length < 2 then none else
      let tail := (t.drop (t.length - parts.getLast!.length)).toString
      let w := ((tail.splitOn " ").headD "").toList.filter (fun c => c.isAlphanum || c == '_' || c == '-')
      if w.isEmpty then none else some (String.ofList w)
    let verbAt := ["SHALL", "CAN ", "ABLE"].filterMap (fun v => let ps := up.splitOn v; if ps.length > 1 then some ps.head!.length else none)
    let before := (resp.take (verbAt.foldl min resp.length)).toString
    (k, (subjectIn before).orElse fun _ => subjectIn trig)

/-- Whether a response part states a possibility: MAY (and neither SHALL nor MUST), or be able to. -/
def saysMay (p : String) : Bool :=
  (saysWord p "MAY" && !saysWord p "SHALL" && !saysWord p "MUST") || ((upper p).splitOn "BE ABLE TO").length > 1

/-- A response of several parts, each naming messages of the protocol, for one trigger `t`: their
conjunction (selfhost.requirements.ears.shapes). With no possibility among them, each part is read alone
and the formulas are joined by and. When every part is a possibility, the parts it sends are one run in
the order written, and the parts it forbids hold after the last of them. A mix, or only forbidden parts
under a possibility, stays sorry. -/
def conjoined (messages : List String) (pat : Pattern) (unknown : List String) (t : String)
    (parts : List String) (ifPattern : Bool) (respWord : String) : Translation :=
  let read := parts.map fun p => (p, responsesIn messages p)
  match read.findSome? (fun (p, r) => match r with | .error e => some (p, e) | .ok _ => none) with
  | some (p, e) => { pattern := pat, formula := none, why := s!"its {respWord} part \"{p}\" {e}", unknown }
  | none =>
  let ok := read.filterMap fun (p, r) => match r with | .ok ms => some (p, ms) | .error _ => none
  let forbidden (p : String) (ms : List String) := ms.any (forbidsMessage p ·)
  let all := (ok.flatMap (·.2)).eraseDups
  if ok.all (saysMay ·.1) then
    let pos := ok.filter fun (p, ms) => !forbidden p ms
    let neg := ok.filter fun (p, ms) => forbidden p ms
    if pos.isEmpty then
      { pattern := pat, formula := none, why := s!"its {respWord} only forbids messages under a possibility, which LeanFM does not translate yet", unknown }
    else
      let nevers := neg.map fun (_, ms) => s!"(never {anyOn ms})"
      let tail : Option String := match nevers with
        | [] => none
        | [n] => some n
        | ns => some ("(and " ++ " ".intercalate ns ++ ")")
      let rec nest : List (List String) → String
        | [] => ""
        | [ms] => match tail with
          | none => s!"(possibly {anyOn ms})"
          | some n => s!"(possibly (and {anyOn ms} {n}))"
        | ms :: rest => s!"(possibly (and {anyOn ms} {nest rest}))"
      { pattern := pat, formula := some s!"(possibly (and (on {t}) {nest (pos.map (·.2))}))", why := "", unknown,
        trigger := t, response := all.headD "", responses := all, shape := "allMay",
        parts := (pos.map fun (_, ms) => (ms, "may")) ++ (neg.map fun (_, ms) => (ms, "mayNot")) }
  else if ok.any (saysMay ·.1) then
    { pattern := pat, formula := none, why := s!"its {respWord} mixes a possibility with an obligation, which LeanFM does not translate yet", unknown }
  else
    let fs := ok.map fun (p, ms) => (ms, shapeFormula t ms (forbidden p ms) p ifPattern)
    let guarantee := fs.all fun (_, (_, sh)) => sh == "never" || sh == "before"
    { pattern := if guarantee then .unwanted else pat,
      formula := some ("(and " ++ " ".intercalate (fs.map (·.2.1)) ++ ")"), why := "", unknown,
      trigger := t, response := all.headD "", responses := all, shape := if ifPattern then "allIf" else "all",
      parts := fs.map fun (ms, (_, sh)) => (ms, sh) }

/-- The shared core of both translators (selfhost.requirements.ears.shapes, .conversation): a trigger and
a response read by shape, in order: the conversation itself, NOT `Y` until `Z`, then the response's
shapes. `forbids` says whether the response forbids one of the given messages; `trigWord` and
`respWord` name the two parts in a reason (its trigger, or its WHEN). An order or a prohibition is a
guarantee, so its pattern is unwanted behavior. -/
def shaped (messages : List String) (pat : Pattern) (unknown : List String) (trig resp : String)
    (forbids : List String → Bool) (ifPattern : Bool) (trigWord respWord : String) : Translation :=
  let one (part : String) : Except String String :=
    match (quoted part).filter messages.contains with
    | [m] => .ok m
    | [] => .error "names no message of the protocol"
    | _ => .error "names two messages"
  if let some (f, shape, ms) := conversationShape messages trig resp then
    { pattern := pat, formula := some f, why := "", unknown, response := ms.headD "", responses := ms, shape } else
  -- an ability: the role can ensure (eventually) or prevent (never) the response, whatever the others
  -- do; a feature, so its trigger must be possible (stronglyImplies)
  if let some (kind, subj) := canPhrase trig resp then
    match one trig, responsesIn messages resp, subj with
    | .ok t, .ok ms, some r =>
      if forbids ms then { pattern := pat, formula := none, why := "it negates an ability, which LeanFM does not translate yet", unknown } else
      let goal := if kind == "ensure" then s!"(eventually {anyOn ms})" else s!"(never {anyOn ms})"
      { pattern := pat, formula := some s!"(stronglyImplies (on {t}) (can ({r}) {goal}))", why := "",
        unknown := unknown.filter (· != r), trigger := t, response := ms.headD "", responses := ms,
        shape := if kind == "ensure" then "canEnsure" else "canPrevent", role := r }
    | .ok _, .ok _, none => { pattern := pat, formula := none, why := s!"it says a role can {kind}, but names no role: write THE `Role` SHALL be able to {kind} ...", unknown }
    | .error e, _, _ => { pattern := pat, formula := none, why := s!"its {trigWord} {e}", unknown }
    | _, .error e, _ => { pattern := pat, formula := none, why := s!"its {respWord} {e}", unknown }
  else
  -- a trigger after which the conversation ends: nothing follows it, a guarantee
  let endT := match one trig with | .ok t => if endsAfter messages resp && !forbidsMessage trig t then some t else none | .error _ => none
  if let some t := endT then
    { pattern := .unwanted, formula := some s!"(always (implies (on {t}) stop))", why := "", unknown, trigger := t, shape := "endsAfter" } else
  match one trig, untilShape messages resp with
  | .ok t, some (y, z) =>
    if forbidsMessage trig t then { pattern := pat, formula := none, why := absentTrigger, unknown } else
    { pattern := pat, formula := some s!"(stronglyImplies (on {t}) (allUnless (not (on {y})) (on {z})))", why := "", unknown,
      trigger := t, response := y, responses := [y, z], shape := "until" }
  | _, _ =>
  match one trig, responsesIn messages resp with
  | .ok t, .ok ms =>
    if forbidsMessage trig t then { pattern := pat, formula := none, why := absentTrigger, unknown } else
    -- NOT or never in a clause naming a response: a prohibition, so a guarantee that it never follows,
    -- whatever the pattern; never read as if it required it
    let forbid := forbids ms
    let (f, shape) := shapeFormula t ms forbid resp ifPattern
    { pattern := if forbid || shape == "before" then .unwanted else pat, formula := some f, why := "", unknown,
      trigger := t, response := ms.headD "", responses := ms, shape }
  | .error e, _ => { pattern := pat, formula := none, why := s!"its {trigWord} {e}", unknown }
  | .ok t, .error e =>
    -- several parts, each naming messages: their conjunction
    let parts := (clauses resp).filter fun c => !((quoted c).filter messages.contains).isEmpty
    if e == "names two messages" && parts.length ≥ 2 && !forbidsMessage trig t then
      conjoined messages pat unknown t parts ifPattern respWord
    else { pattern := pat, formula := none, why := s!"its {respWord} {e}", unknown }

/-- A translation with its deadline kept: on a liveness shape, the formula stays and carries the
deadline; on any other, it stays sorry, saying so. -/
def withDeadline (dl : Option String) (tr : Translation) : Translation :=
  match dl with
  | none => tr
  | some d =>
    if tr.formula.isNone then tr
    else if ["eventually", "beforeEnd", "inevitably", "fromStart"].contains tr.shape then { tr with deadline := d }
    else { tr with formula := none, why := s!"it states a time bound (within {d}), which fits only a response that must come; this one is a {tr.shape}" }

/-- A translation with its response's conditions: each is a where atom beside the response's on. A
where atom says what the protocol guarantees, so it is added only where the response must come; under a
prohibition or a possibility it would prove or refute something else, and the translation stays sorry. -/
def withConditions (conds : List String) (tr : Translation) : Translation :=
  if conds.isEmpty || tr.formula.isNone then tr else
  let stay (why : String) : Translation := { tr with formula := none, why }
  match conds.mapM fun c => (conditionOf c).mapError fun e => s!"its condition `{c}` does not read: {e}" with
  | .error e => stay (e.replace "`" "'")
  | .ok cs => match tr.responses with
    | [r] =>
      if !(["eventually", "inevitably", "beforeEnd", "fromStart", "next", "before"].contains tr.shape) then
        stay s!"it states a condition on values, which fits only a response that must come; this one is a {tr.shape}"
      else if r == tr.trigger then stay "its condition is on a message that is both trigger and response"
      else
        let atoms := " ".intercalate (cs.flatten.map fun c => s!"(where {(Json.str c).compress})")
        { tr with conditions := conds, formula := tr.formula.map fun f => f.replace s!"(on {r})" s!"(and (on {r}) {atoms})" }
    | _ => stay "it states a condition on values and several responses, so which one keeps it is unclear"

/-- Why a condition outside the response stays sorry. -/
def triggerCondition : String :=
  "it states a condition on its trigger's values, which LeanFM does not translate yet: a where atom says what every such message keeps, not which ones are meant"

def translate (messages : List String) (c : Criterion) : Translation :=
  match deadlineOf c.text with
  | some (d, rest) => withDeadline (some d) (translateBody messages { c with text := rest })
  | none => translateBody messages c
where translateBody (messages : List String) (c : Criterion) : Translation :=
  let (pat, cond, resp) := classify c.text
  let unknown := (quoted c.text).filter fun q => !messages.contains q && !isCondition q
  match pat with
  | .event | .unwanted =>
    if odd c.text then { pattern := pat, formula := none, why := "it has an unmatched backquote, so a message name is cut short", unknown } else
    if let some why := dropped (takeConditions c.text).1 then { pattern := pat, formula := none, why, unknown } else
    if !(takeConditions cond).2.isEmpty then { pattern := pat, formula := none, why := triggerCondition, unknown } else
    let (resp, conds) := takeConditions resp
    withConditions conds <| shaped messages pat unknown cond resp (fun ms => ms.any (forbidsMessage resp ·)) (pat == .unwanted) "trigger" "response"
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

/-- A GIVEN that gives a state (written after a colon, naming no message) makes the THEN's SHALL or
MUST a MAY over the protocol: the protocol allows the reply, and which reply follows is the state's,
decided by running the message's handler (selfhost.requirements.openspec.handler-scenarios), so the
protocol's other branch never disproves it. Any other THEN is as written. -/
def stateThen (givenText thenText : String) : String :=
  if givenText.isEmpty || !givenText.contains ':' || !(quoted givenText).isEmpty then thenText else
  " ".intercalate ((thenText.splitOn " ").map fun w =>
    let u := upper (String.ofList (w.toList.filter Char.isAlpha))
    if u == "SHALL" || u == "MUST" then "MAY" else w)

/-- A scenario translated: WHEN `T` THEN `R` is (leadsTo (on T) (on R)), a feature; a THEN that says NOT
or never makes it (weaklyImplies (on T) (never (on R))), a guarantee. Anything else stays sorry. -/
def translateScenario (messages : List String) (steps : List String) : Translation :=
  -- a THEN step's deadline is kept apart (selfhost.requirements.ears.deadlines)
  let found := steps.findSome? deadlineOf
  let steps := steps.map fun st => match deadlineOf st with | some (_, rest) => rest | none => st
  withDeadline (found.map (·.1)) (scenarioBody messages steps)
where scenarioBody (messages : List String) (steps : List String) : Translation :=
  let ss := stepsOf steps
  let all := String.intercalate " " (ss.map (·.2))
  let unknown := (quoted all).filter fun q => !messages.contains q && !isCondition q
  let part (k : String) := String.intercalate " " ((ss.filter (·.1 == k)).map (·.2))
  let thenText := part "THEN"
  -- a THEN step that forbids one of the response's messages makes the scenario a guarantee
  let forbids (ms : List String) := (ss.filter (·.1 == "THEN")).any fun (_, st) => ms.any (forbidsMessage st ·)
  let pat : Pattern := match responsesIn messages thenText with
    | .ok ms => if forbids ms then .unwanted else .event
    | .error _ => .event
  if !(ss.any (·.1 == "WHEN")) then { pattern := .none_, formula := none, why := "it has no WHEN step", unknown }
  else if !(ss.any (·.1 == "THEN")) then { pattern := .none_, formula := none, why := "it has no THEN step", unknown }
  else if odd all then { pattern := pat, formula := none, why := "it has an unmatched backquote, so a message name is cut short", unknown }
  else if let some why := dropped (takeConditions all).1 then { pattern := pat, formula := none, why, unknown }
  else if saysWord thenText "SHOULD" then
    { pattern := pat, formula := none, why := "its THEN says SHOULD, a recommendation rather than an obligation or a possibility, which LeanFM does not translate yet", unknown }
  else if !((quoted (part "GIVEN")).filter messages.contains).isEmpty then
    { pattern := pat, formula := none, why := "a GIVEN naming a message is not translated yet", unknown }
  else
    -- THEN steps that each name messages are the parts of one response (selfhost.requirements.ears.shapes)
    let named := (ss.filter (·.1 == "THEN")).filter fun (_, st) => !((quoted st).filter messages.contains).isEmpty
    let resp := if named.length ≥ 2 then ", and ".intercalate (named.map (·.2)) else thenText
    if !(takeConditions (part "WHEN" ++ " " ++ part "GIVEN")).2.isEmpty then { pattern := pat, formula := none, why := triggerCondition, unknown } else
    let (resp, conds) := takeConditions resp
    withConditions conds <| shaped messages pat unknown (part "WHEN") (stateThen (part "GIVEN") resp) forbids false "WHEN" "THEN"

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
  let rs := " or ".intercalate ((if tr.responses.isEmpty then [tr.response] else tr.responses).map fun m => s!"`{m}`")
  -- the response's conditions, as with `mass <= 300 g`
  let rs := tr.conditions.foldl (fun rs c => s!"{rs} with `{c}`") rs
  -- a deadline written after the response, as within N unit
  let rs := if tr.deadline.isEmpty then rs else s!"{rs} within {tr.deadline}"
  match tr.formula with
  | some _ =>
    match tr.shape with
    | "never" => s!"IF `{tr.trigger}` is sent THEN THE SYSTEM SHALL NOT send {rs}"
    | "before" => s!"IF `{tr.trigger}` is sent THEN THE SYSTEM SHALL have already sent {rs}"
    | "next" => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL send {rs} next"
    | "fromStart" => s!"WHEN the conversation starts THE SYSTEM SHALL send {rs}"
    | "endsAfter" => s!"IF `{tr.trigger}` is sent THEN THE SYSTEM SHALL end the conversation"
    | "atEnd" => s!"WHEN the conversation ends THE SYSTEM SHALL have sent {rs} last"
    | "endAfter" => s!"WHEN the conversation ends THE SYSTEM SHALL have already sent {rs}"
    | "canEnd" => "WHEN the conversation is at any point THE SYSTEM SHALL be able to end"
    | "until" => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL NOT send `{tr.responses.headD ""}` until `{tr.responses.getLastD ""}`"
    | "may" => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL be able to send {rs}"
    | "mayNext" => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL be able to send {rs} next"
    | "canEnsure" => s!"WHEN `{tr.trigger}` is sent THE `{tr.role}` SHALL be able to ensure {rs}"
    | "canPrevent" => s!"WHEN `{tr.trigger}` is sent THE `{tr.role}` SHALL be able to prevent {rs}"
    | "beforeEnd" => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL send {rs} before the conversation ends"
    | "inevitably" => s!"IF `{tr.trigger}` is sent THEN THE SYSTEM SHALL send {rs}"
    | "all" | "allIf" | "allMay" =>
      let phrase := fun ((ms, sh) : List String × String) =>
        let r := " or ".intercalate (ms.map fun m => s!"`{m}`")
        match sh with
        | "never" => s!"SHALL NOT send {r}"
        | "before" => s!"SHALL have already sent {r}"
        | "next" => s!"SHALL send {r} next"
        | "beforeEnd" => s!"SHALL send {r} before the conversation ends"
        | "may" => s!"SHALL be able to send {r}"
        | "mayNot" => s!"SHALL be able to not send {r}"
        | _ => s!"SHALL send {r}"
      let body := ", and ".intercalate (tr.parts.map phrase)
      if tr.shape == "allIf" then s!"IF `{tr.trigger}` is sent THEN THE SYSTEM {body}"
      else s!"WHEN `{tr.trigger}` is sent THE SYSTEM {body}"
    | _ => s!"WHEN `{tr.trigger}` is sent THE SYSTEM SHALL send {rs}"
  | none =>
    -- no backquote and no SHALL, so the sentence reads back as no EARS pattern: sorry
    let plain (t : String) := ((t.replace "`" "'").replace "\n" " ").replace "SHALL" "must" |>.replace "shall" "must" |>.replace "Shall" "must"
    let clean := plain name
    s!"The scenario \"{clean}\" does not go into EARS yet: {plain tr.why}"

/-- A scenario measured by a signal claim, not ordered by messages (selfhost.requirements.openspec.measured). -/
def measuredLine (sname claim : String) : String :=
  s!"The scenario \"{sname.trimAscii.toString}\" is measured: {claim} holds over measured values (check_signal)"

/-- A requirements.md, as Kiro writes one, for these requirements' scenarios: requirement N's scenario k
is criterion N.k. `scenarios` gives each requirement's name and its scenarios (name and steps). -/
def requirementsMd (title intro : String) (messages : List String)
    (reqs : List (String × List (String × List String))) (measured : List (String × String) := []) : String :=
  let reqText := reqs.zipIdx.map fun ((name, scs), i) =>
    let crit := scs.zipIdx.map fun ((sname, steps), k) => s!"{k + 1}. " ++ match measured.lookup name with
      | some claim => measuredLine sname claim
      | none => earsOf sname (translateScenario messages steps)
    s!"### Requirement {i + 1}: {name.replace "\n" " "}\n\n#### Acceptance Criteria\n\n" ++ "\n".intercalate crit
  s!"# Requirements Document\n\n## Introduction\n\n{title}: {intro}\n\n## Requirements\n\n" ++ "\n\n".intercalate reqText ++ "\n"

/-- The line a kept EARS file begins with: written by make ears, never by hand. -/
def earsMark (area : String) : String :=
  s!"<!-- Written by make ears from openspec/specs/{area}/spec.md through openspec_check; do not edit: change the OpenSpec and run make ears (clause selfhost.requirements.openspec.ears). -->\n"

/-- An OpenSpec area's kept EARS, as make ears writes it and project_init starts it: the mark, then the
requirements.md of its scenarios. -/
def keptEars (area : String) (messages : List String) (reqs : List (String × List (String × List String)))
    (measured : List (String × String) := []) : String :=
  earsMark area ++ requirementsMd area
    s!"the requirements of OpenSpec area {area} restated in EARS by openspec_check, scenario N.k as criterion N.k" messages reqs measured

end LeanFM.Ears
