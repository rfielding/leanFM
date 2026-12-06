import LeanFM.Session.Follows
import LeanFM.SessionTools
import LeanFM.RunCheck

/-! # Requirements and implementations converted to CTL
(clauses selfhost.requirements.list, selfhost.requirements.map, selfhost.implementations.map;
decision requirement-maps)

The rule: an entry is an object of a kind that has a transform into CTL. A protocol converts to its
faithful rules, `P satisfies φ` to φ over P, a hint to true (it claims no behaviour), and `sorry` is the entry
that does not convert yet. Evidence for a requirement is checked the same way: `conform` runs
session_conform on a log and judges a formula requirement on its runs (RunCheck), and a bare `test`
name is sorry, since it gives no run to judge. Every requirement has a standing, strongest first:
proved, tested, sorry, failing (selfhost.requirements.standing). This module is pure: the
files and logs are read by ProjectView, inside the project root.

Requirements this module is held to:
* positive (AG): every verdict comes from the session tools' own answers over the text of the file
  that defines the protocol, and carries the CTL the entry converted to.
* negative (never): met for a protocol entry whose protocol does not check or wrote no rules, for a
  formula entry whose verdict is not proved, or for a conform whose log does not conform; a sorry
  met or failing; a hint counted as evidence; proved from a run; tested from a test name alone or
  from a log that does not conform. -/

namespace LeanFM.RequirementCtl
open Lean LeanFM.Session

/-- What an entry converts to: CTL formulas over one named protocol (at most `shownRules` shown). -/
structure Compiled where
  name : String
  ruleCount : Nat
  formulas : List (String × String)

def shownRules : Nat := 3

def Compiled.toJson (c : Compiled) : Json :=
  Json.mkObj [("protocol", Json.str c.name), ("ruleCount", c.ruleCount),
    ("formulas", Json.arr (c.formulas.toArray.map fun (n, f) => Json.mkObj [("name", Json.str n), ("formula", Json.str f)]))]

/-- A checked entry. `met`: its CTL holds or its evidence passes; `sorry`: it does not convert yet;
`failing`: an error (disproved, does not conform, refused); none of them for a hint. -/
structure Checked where
  verdict : String
  met : Bool := false
  usesSorry : Bool := false
  failing : Bool := false
  reading : String
  ctl : Option Compiled := none

/-- The standing an entry's check gives (selfhost.requirements.standing): a run that conforms or
meets its formula is tested, any other met entry proved; a hint has none; an assumption entry is
assumed: it holds by statement, never by check. -/
def Checked.standing (c : Checked) : String :=
  if c.failing then "failing"
  else if c.verdict == "assumed" then "assumed"
  else if c.met && (c.verdict == "tested" || c.verdict == "conforms") then "tested"
  else if c.verdict == "conjectured" then "conjectured"
  else if c.met && c.verdict == "proof" then "proved"
  else if c.met then "proved"
  else if c.verdict == "true" then "hint"
  else "sorry"

def Checked.toFields (c : Checked) : List (String × Json) :=
  [("verdict", Json.str c.verdict), ("standing", Json.str c.standing), ("met", toJson c.met), ("sorry", toJson c.usesSorry), ("failing", toJson c.failing),
   ("reading", Json.str c.reading), ("ctl", match c.ctl with | some x => x.toJson | none => Json.null)]

def failed (why : String) : Checked := { verdict := "error", failing := true, reading := why }

def sorryChecked (note : String) : Checked :=
  { verdict := "sorry", usesSorry := true,
    reading := "uses sorry: does not convert to CTL yet" ++ (if note.isEmpty then "" else s!" ({note})") }

def hintChecked : Checked :=
  { verdict := "true", reading := "a hint for the code: it claims no behaviour, so it converts to true" }

def get (a : Json) (k : String) : String := (a.getObjValAs? String k).toOption.getD ""

/-- The protocol a pointer names, if any. -/
def pointerProtocol : Text.Pointer → Option String
  | .protocol n | .formula n _ | .allowing n _ _ _ | .allows n _ _ | .follows n _ _ => some n | .sorry_ _ | .signal _ _ => none

/-- `n satisfies φ allowing drops` (selfhost.mcp.logic.assumptions): each drop names a role or a message
of n; until LeanFM builds the model with those steps, the entry is decided only where a default verdict
carries over (Logic.Formula.carry) and is otherwise sorry with its CTL, naming the part left open. -/
def checkAllowing (text n φ : String) (drops : List String) (assume : String := "") : Checked :=
  let compiled : Compiled := { name := n, ruleCount := 1, formulas := [("formula", φ)] }
  match Text.textThrough text n, LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str text), ("protocolName", Json.str n)]) with
  | .error e, _ | _, .error e => failed e
  | .ok t, .ok p =>
    let ds := drops.filterMap Text.Pointer.dropOf
    let crashed := ds.filterMap fun (k, x) => if k == "crashed" then some x else none
    let lost := ds.filterMap fun (k, x) => if k == "lost" then some x else none
    let labels := p.global.labels
    match crashed.find? (!p.roles.contains ·), lost.find? (!labels.contains ·) with
    | some r, _ => failed s!"allowing (crashed {r}): {r} is not a role of {n} (its roles are {", ".intercalate p.roles})"
    | _, some m => failed s!"allowing (lost {m}): {n} has no message {m}"
    | none, none =>
    match LeanFM.SessionTools.assumptionOf assume crashed with
    | .error e => { failed e with ctl := some compiled }
    | .ok _ =>
      let decideText (f : String) : Except String Json := LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str t), ("formula", Json.str f)])
      let sentence := LeanFM.Logic.Assumptions.sentenceDropping crashed lost
      -- the default model's verdict carried over, where the model with the drops cannot be built
      let carried (why : Option String) : Checked :=
        -- the whole formula first: it parses and names only what the protocol declares, like any entry
        match decideText φ, LeanFM.Logic.parseShared (Json.str φ) with
        | .error e, _ | _, .error e => { failed (why.getD e) with ctl := some compiled }
        | .ok whole, .ok f =>
          let decide (g : LeanFM.Logic.Formula) : Option Bool :=
            match decideText (LeanFM.Logic.Dag.ofFormula g).toSexpr with
            | .ok a => match get a "verdict" with | "proved" => some true | "disproved" => some false | _ => none
            | .error _ => none
          let said := LeanFM.Logic.Assumptions.strip (get whole "reading")
          match f.carry decide with
          | .holds => { verdict := "proved", met := true, ctl := some compiled, reading := s!"{sentence}{said}; it holds with what it allows too: every part it rests on is proved by a run, and every run of the default model is still a run" }
          | .fails => { verdict := "disproved", failing := true, ctl := some compiled, reading := s!"{sentence}{said}; it fails with what it allows too: its default counterexample is still a run" }
          | .open_ g => { verdict := "sorry", usesSorry := true, ctl := some compiled, reading := s!"sorry, needs an assumption LeanFM cannot drop yet ({" ".intercalate drops}): {g.reading} is not decided by the default model{(why.map (s!" ({·})")).getD ""}; by default, {said}" }
      -- decided over the model with the dropped steps added (selfhost.mcp.logic.assumptions-dropped),
      -- except a loss in a protocol of several threads, where cutting every thread would remove runs
      let threads := (LeanFM.SessionCtl.Threads.threads p.name p.global).length
      if !lost.isEmpty && threads > 1 then
        carried (some s!"a loss in a protocol of {threads} threads would cut threads that go on")
      else
      match LeanFM.SessionTools.ctlDropping (Json.mkObj [("lean", Json.str t), ("formula", Json.str φ)]) crashed lost assume with
      | .ok a =>
        let v := get a "verdict"
        let report := get a "report"
        let r := s!"{get a "reading"}{if report.isEmpty then "" else s!" ({report})"}"
        if v == "proved" then { verdict := "proved", met := true, ctl := some compiled, reading := r }
        else if v == "disproved" then { verdict := "disproved", failing := true, ctl := some compiled, reading := r }
        else { verdict := "sorry", usesSorry := true, ctl := some compiled, reading := r }
      -- a formula the model with the drops refuses (it parses badly, or names what P lacks) is refused;
      -- a model past its bounds falls back to the carry
      | .error e => carried (some e)

/-- The assumptions a requirement list states for protocol n (selfhost.mcp.logic.assumptions-dropped):
the drops of its `n allows ...` entries and their assuming formulas. -/
def listAssumptions (text n : String) : List String × List String :=
  match Text.readText text with
  | .error _ => ([], [])
  | .ok (_, a) => ((a.reqMap.getD #[]).toList.filterMap fun (_, p) => match p with
      | .allows q ds ψ => if q == n then some (ds, ψ) else none
      | _ => none).foldl (fun (ds, ψs) (d, ψ) => (ds ++ d, if ψ.isEmpty then ψs else ψs ++ [ψ])) ([], [])

/-- Several assumptions as one: each must hold. -/
def joinAssumptions : List String → String
  | [] => ""
  | [a] => a
  | as => "(and " ++ " ".intercalate as ++ ")"

/-- `n allows drops assuming ψ`, an assumption of the list: checked like an entry's drops and
assumption, and shown as assumed (neither proved, tested nor sorry). -/
def checkAllows (text n : String) (drops : List String) (assume : String) : Checked :=
  match LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str text), ("protocolName", Json.str n)]) with
  | .error e => failed e
  | .ok p =>
    let ds := drops.filterMap Text.Pointer.dropOf
    let crashed := ds.filterMap fun (k, x) => if k == "crashed" then some x else none
    let lost := ds.filterMap fun (k, x) => if k == "lost" then some x else none
    match crashed.find? (!p.roles.contains ·), lost.find? (!p.global.labels.contains ·) with
    | some r, _ => failed s!"allows (crashed {r}): {r} is not a role of {n} (its roles are {", ".intercalate p.roles})"
    | _, some m => failed s!"allows (lost {m}): {n} has no message {m}"
    | none, none =>
      match LeanFM.SessionTools.assumptionOf assume crashed with
      | .error e => failed e
      | .ok body =>
        let sentence := LeanFM.Logic.Assumptions.sentenceDropping crashed lost (body.map fun (f, _) => f.reading)
        { verdict := "assumed",
          reading := s!"{sentence}every {n} satisfies entry of this list is checked under this assumption; it is assumed, not proved" }

/-- Convert a pointer to CTL and decide it, given the text of the file that defines its protocol. -/
def checkPointer (text : String) : Text.Pointer → Checked
  | .sorry_ note => sorryChecked note
  | .signal c start =>
    { verdict := "sorry", usesSorry := true,
      reading := s!"an STL claim over measured values, {c}{if start.isEmpty then "" else s!" from {start}"}: sorry until an implementation gives its samples" }
  | .protocol n =>
    match Text.textThrough text n with
    | .error e => failed e
    | .ok t =>
      match LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str t), ("faithful", "rules")]),
            LeanFM.SessionTools.check (Json.mkObj [("lean", Json.str t)]) with
      | .error e, _ | _, .error e => failed e
      | .ok r, .ok c =>
        let rules := ((r.getObjValD "rules").getArr?).toOption.getD #[]
        let count := (r.getObjValAs? Nat "ruleCount").toOption.getD rules.size
        let shown := (rules.toList.take shownRules).map fun x => (get x "name", get x "formula")
        let compiled : Compiled := { name := n, ruleCount := count, formulas := shown }
        let ok := get c "verdict" == "ok" && count > 0
        { verdict := get c "verdict", met := ok, failing := !ok, ctl := some compiled,
          reading := s!"{n}: {count} faithful CTL rules; session_check: {get c "verdict"}" }
  | .follows n api roles =>
    -- the API's grammar followed by every run of n (selfhost.session.api-grammar)
    let parse (name : String) := LeanFM.SessionTools.parseProtocol (Json.mkObj [("lean", Json.str text), ("protocolName", Json.str name)])
    match parse n, parse api with
    | .error e, _ | _, .error e => failed e
    | .ok main, .ok grammar =>
      let played := if roles.isEmpty then grammar.roles else roles
      match LeanFM.Session.Follows.check main.global grammar.global grammar.roles played with
      | .error e => failed e
      | .ok (none, k) =>
        { verdict := "follows", met := true,
          reading := s!"{n} follows {api}: in every run, the messages between {" and ".intercalate played} are a sequence {api} allows, and wherever {n} may stop {api} may too ({k} product states)" }
      | .ok (some f, k) =>
        { verdict := "breaks", failing := true,
          reading := s!"{n} does not follow {api}: {f.why}; the run: {" -> ".intercalate f.path} ({k} product states)" }
  | .allows n ds ψ => checkAllows text n ds ψ
  | .allowing n φ drops ψ =>
    let (ld, lψ) := listAssumptions text n
    checkAllowing text n φ (drops ++ ld).eraseDups (joinAssumptions ((if ψ.isEmpty then [] else [ψ]) ++ lψ))
  | .formula n φ =>
    let (ld, lψ) := listAssumptions text n
    -- the list's assumptions for n hold for every entry over n
    if !ld.isEmpty then checkAllowing text n φ ld.eraseDups (joinAssumptions lψ) else
    match Text.textThrough text n with
    | .error e => failed e
    | .ok t =>
      let compiled : Compiled := { name := n, ruleCount := 1, formulas := [("formula", φ)] }
      match LeanFM.SessionTools.ctl (Json.mkObj [("lean", Json.str t), ("formula", Json.str φ)]) with
      | .error e => { failed e with ctl := some compiled }
      | .ok a =>
        let v := get a "verdict"
        { verdict := v, met := v == "proved", failing := v != "proved", reading := get a "reading", ctl := some compiled }

/-! ### Kept verdicts (clause selfhost.requirements.tree)

`checkPointer` is a function of the protocol text and the entry alone, so its answer is kept: the
view asks for the same specification's rows again and again as a person moves around it, and each
protocol or formula row rebuilds the protocol's model (GoServer's overview took 4.5 s on every call).
The key is the whole text and the entry, compared in full, so a verdict is never given for another
text; at most `keptVerdicts` are held, the oldest dropped, and the verdicts of one text share one copy of it. Evidence (logs, proofs, samples) is never
kept here: those files change under the same text. -/

def keptVerdicts : Nat := 4096

/-- The entry's part of a key: its kind and fields, NUL-separated. -/
def entryKey : Text.Pointer → String
  | .protocol n => "protocol\x00" ++ n
  | .formula n φ => "formula\x00" ++ n ++ "\x00" ++ φ
  | .allowing n φ ds ψ => "allowing\x00" ++ n ++ "\x00" ++ φ ++ "\x00" ++ "\x00".intercalate ds ++ "\x00" ++ ψ
  | .allows n ds ψ => "allows\x00" ++ n ++ "\x00" ++ "\x00".intercalate ds ++ "\x00" ++ ψ
  | .sorry_ note => "sorry\x00" ++ note
  | .signal c s => "signal\x00" ++ c ++ "\x00" ++ s
  | .follows n a rs => "follows\x00" ++ n ++ "\x00" ++ a ++ "\x00" ++ "\x00".intercalate rs

/-- A kept verdict: the text's hash, the text, the entry's key and the verdict. Entries for one text
share one copy of it (`checkPointerKept` stores the copy already kept), so thousands of verdicts over a
few protocols hold a few texts. -/
initialize verdicts : IO.Ref (Array (UInt64 × String × String × Checked)) ← IO.mkRef #[]

/-- `checkPointer text p`, answered from the kept verdicts when this exact text and entry were checked:
the whole text and the entry are compared in full, the hash only skips the rest. -/
def checkPointerKept (text : String) (p : Text.Pointer) : IO Checked := do
  let h := hash text
  let e := entryKey p
  let vs ← verdicts.get
  if let some (_, _, _, c) := vs.find? fun (h', t, e', _) => h' == h && e' == e && t == text then
    return c
  let c := checkPointer text p
  -- one copy of each text: reuse the one an earlier verdict keeps
  let kept := ((vs.find? fun (h', t, _, _) => h' == h && t == text).map (·.2.1)).getD text
  verdicts.modify fun vs =>
    let vs := vs.push (h, kept, e, c)
    if vs.size > keptVerdicts then vs.extract (vs.size - keptVerdicts) vs.size else vs
  return c

/-- Fill the kept verdicts of a text's formula entries with one batch per protocol (SessionTools.ctlMany,
its interleaved model built once), so checkPointerKept then finds each: the verdict each gets is the one
checkPointer would give alone. -/
def warmFormulas (text : String) (entries : List Text.Pointer) : IO Unit := do
  let h := hash text
  let vs ← verdicts.get
  let known (p : Text.Pointer) := vs.any fun (h', t, e', _) => h' == h && e' == entryKey p && t == text
  let todo := entries.filter fun p => match p with | .formula .. => !known p | _ => false
  -- a protocol the list states assumptions for is checked entry by entry, under them (checkPointer)
  let assumed := (entries.filterMap fun p => match p with | .allows n _ _ => some n | _ => none).eraseDups
  let protos := (todo.filterMap fun p => match p with | .formula n _ => some n | _ => none).eraseDups.filter (!assumed.contains ·)
  for n in protos do
    let .ok t := Text.textThrough text n | continue
    let mine := todo.filterMap fun p => match p with | .formula m φ => if m == n then some (p, φ) else none | _ => none
    let answers := LeanFM.SessionTools.ctlMany (Json.mkObj [("lean", Json.str t)]) (mine.map (·.2))
    for ((p, φ), a) in mine.zip answers do
      let compiled : Compiled := { name := n, ruleCount := 1, formulas := [("formula", φ)] }
      let c : Checked := match a with
        | .error e => { failed e with ctl := some compiled }
        | .ok a =>
          let v := get a "verdict"
          { verdict := v, met := v == "proved", failing := v != "proved", reading := get a "reading", ctl := some compiled }
      verdicts.modify fun vs =>
        let kept := ((vs.find? fun (h', t', _, _) => h' == h && t' == text).map (·.2.1)).getD text
        let vs := vs.push (h, kept, entryKey p, c)
        if vs.size > keptVerdicts then vs.extract (vs.size - keptVerdicts) vs.size else vs

/-- The runs of a session_conform answer: a session nested in another (one of its events links, by
prior or cause, to an event of an earlier session) is part of that session's run, so a run is a root
session with its descendants, in log order; complete when its root is. Answers each run's root
session and its events. -/
def runGroups (answer : Json) (logged : Array Json := #[]) : List (String × Array Json) :=
  let evs := (((answer.getObjValD "events").getArr?).toOption.getD #[]).filter fun e => (e.getObjValD "act") != Json.bool true
  -- each logged event's session (as the answer places it), and the ids its prev and cause name
  let sessionOf (id : String) : Option String := (evs.find? (get · "logId" == id)).map (get · "session")
  let ids (j : Json) : List String := match j with
    | .str x => [x] | .arr a => a.toList.filterMap (·.getStr?.toOption) | _ => []
  let links (e : Json) : List String :=
    match logged.find? (fun l => get l "id" == get e "logId") with
    | some l => ids (l.getObjValD "prev") ++ ids (l.getObjValD "cause")
    | none => []
  let order := (evs.toList.map (get · "session")).eraseDups
  let parent (s : String) : Option String :=
    let mine := evs.toList.filter (get · "session" == s)
    let earlier := order.takeWhile (· != s)
    mine.findSome? fun e => (links e).findSome? fun i => (sessionOf i).filter fun t => t != s && earlier.contains t
  let rec root (s : String) (fuel : Nat) : String :=
    match fuel, parent s with
    | 0, _ | _, none => s
    | f + 1, some t => root t f
  let roots := (order.map fun s => root s order.length).eraseDups
  roots.map fun r => (r, evs.filter fun e => root (get e "session") order.length == r)

/-- The runs of a session_conform answer, each one's labels in log order and whether it is complete. -/
def runsOf (answer : Json) (logged : Array Json := #[]) : List RunCheck.Run :=
  let sessions := ((answer.getObjValD "sessions").getArr?).toOption.getD #[]
  (runGroups answer logged).map fun (r, es) =>
    let complete := (sessions.find? (get · "session" == r)).any fun x => (x.getObjValD "complete") == Json.bool true
    { labels := es.map (get · "label"), complete }

/-- The ids of the first `k` events of run `i` of a conform answer. -/
def prefixIds (answer : Json) (i k : Nat) (logged : Array Json := #[]) : List String :=
  match (runGroups answer logged)[i]? with
  | none => []
  | some (_, es) => (es.toList.take k).map (get · "logId")

/-- Judge a formula on a conforming log's runs: tested, pending (not shown yet) or refuted. -/
def judgeRuns (n φ : String) (answer : Json) (logged : Array Json := #[]) : Checked :=
  let compiled : Compiled := { name := n, ruleCount := 1, formulas := [("formula", φ)] }
  match LeanFM.Logic.parseSexpr φ with
  | .error e => { failed e with ctl := some compiled }
  | .ok f =>
    let runs := runsOf answer logged
    match RunCheck.judge f runs with
    | .error e => { sorryChecked e with verdict := "unjudged", ctl := some compiled }
    | .ok j =>
      let base := s!"{runs.length} run{if runs.length == 1 then "" else "s"} of the log conform to {n}; the formula is {j.value.name} on them"
      let weak := if j.untriggered.isEmpty then "" else
        "; tested only vacuously for " ++ ", ".intercalate (j.untriggered.map fun a => a.toJson.compress) ++ ", which no run makes happen"
      match j.value with
      | .true_ | .presumablyTrue =>
        { verdict := "tested", met := true, ctl := some compiled, reading := base ++ weak }
      | .presumablyFalse =>
        let open_ := (j.parts.filter (·.2 == .presumablyFalse)).map fun (c, _) => c.toJson.compress
        { verdict := "pending", usesSorry := true, ctl := some compiled,
          reading := base ++ "; not shown yet: " ++ ", ".intercalate open_ }
      | .false_ =>
        let cx := match j.counterexample with
          | some (i, k) => s!"; counterexample: the first {k} event{if k == 1 then "" else "s"} of run {i + 1} (" ++ ", ".intercalate (prefixIds answer i k logged) ++ ")"
          | none => ""
        { verdict := "refuted", failing := true, ctl := some compiled, reading := base ++ cx }

/-- `conform "log"`: the log's events checked by session_conform against the requirement's protocol,
and a formula requirement judged on the log's runs. -/
def checkConform (text : String) (req : Text.Pointer) (events : Except String Json) : Checked :=
  match pointerProtocol req, events with
  | none, _ => failed "conform needs a requirement that names a protocol; this one uses sorry"
  | _, .error e => failed e
  | some n, .ok evs =>
    match Text.textThrough text n with
    | .error e => failed e
    | .ok t =>
      -- a session still running conforms as far as it goes; its end is judged by RunCheck (selfhost.requirements.standing)
      match LeanFM.SessionTools.conform (Json.mkObj [("lean", Json.str t), ("events", evs), ("allowIncomplete", true)]) with
      | .error e => failed e
      | .ok a =>
        let v := get a "verdict"
        if v != "conforms" then
          { verdict := v, failing := true, reading := s!"session_conform against {n}: {v}: {get a "reading"}" }
        else match req with
          -- a run of the default model is a run with the drops too, so an allowing entry is judged the same
          | .formula _ φ | .allowing _ φ _ _ => judgeRuns n φ a ((evs.getArr?).toOption.getD #[])
          | _ => { verdict := "conforms", met := true,
                   reading := s!"session_conform against {n}: conforms; the protocol's always properties hold on this run" }

/-- The axioms every Lean proof may rest on; any other is a conjecture (selfhost.requirements.conjectures). -/
def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- Conjecture evidence: argued from a named assumption, neither proved nor tested. -/
def conjectureChecked (statement : String) : Checked :=
  { verdict := "conjectured",
    reading := s!"rests on the conjecture: {statement}; neither proved nor tested, so if the conjecture is false the requirement may fail" }

/-- Proof evidence judged from what the kernel found of the theorem: whether it exists, whether it is
free of sorry, and the axioms it rests on. LeanFM.TranslationProofs proves it never meets a requirement
from an axiom beyond the standard three (selfhost.requirements.conjectures). -/
def proofCheckedOf (name : String) (exists_ free : Bool) (axioms : List String) : Checked :=
      if !exists_ then failed s!"proof {name}: no such theorem in LeanFM.Proofs"
      else if !free then failed s!"proof {name} rests on sorry (its axioms: {", ".intercalate axioms})"
      else
        -- an axiom of the project's own is a conjecture stated in Lean (selfhost.requirements.conjectures)
        let own := axioms.filter (!standardAxioms.contains ·)
        let ownText := ", ".intercalate own
        let what := if own.length == 1 then "an axiom" else "axioms"
        let which := if own.length == 1 then "that conjecture" else "those conjectures"
        if !own.isEmpty then
          { verdict := "conjectured",
            reading := s!"proof {name}: checked by Lean's kernel, free of sorry, but it rests on {ownText}, {what} beyond Lean's standard three: proved from {which}, so it stands conjectured" }
        else { verdict := "proof", met := true, reading := s!"proof {name}: checked by Lean's kernel, free of sorry; its axioms: {if axioms.isEmpty then "none" else ", ".intercalate axioms}" }

/-- `proof "Name"` (selfhost.requirements.proofs): judged from proofs.json, which the build writes by
checking each theorem with Lean's kernel. The server never compiles or runs the theorem. -/
def proofChecked (name : String) (proofs : Option Json) : Checked :=
  match proofs with
  | none => { verdict := "sorry", usesSorry := true, reading := s!"proof {name}: the proofs were not checked (no proofs.json beside the implementation; make selfhost-check writes it)" }
  | some j =>
    match j.getObjVal? name with
    | .error _ => { verdict := "sorry", usesSorry := true, reading := s!"proof {name}: proofs.json has no line for it; make selfhost-check checks it" }
    | .ok line =>
      proofCheckedOf name ((line.getObjValD "exists") == Json.bool true) ((line.getObjValD "sorryFree") == Json.bool true)
        (((line.getObjValD "axioms").getArr?).toOption.getD #[] |>.toList.filterMap (·.getStr?.toOption))

/-- Pure evidence (selfhost.requirements.proofs): scripts/lean/ProofCheck.lean's walk of what the function can reach,
read from proofs.json under `pure Name`. -/
def pureChecked (name : String) (proofs : Option Json) (kind : String := "pure") : Checked :=
  let what := if kind == "pure" then "take none of Lean's ways out of purity (no IO in a type, nothing unsafe, extern or implemented outside LeanFM)"
    else "write nothing: no file or directory written, created, renamed or removed, no permission changed, no process run, no file opened but to read"
  match proofs with
  | none => { verdict := "sorry", usesSorry := true, reading := s!"{kind} {name}: not checked (no proofs.json beside the implementation; make selfhost-check writes it)" }
  | some j =>
    match j.getObjVal? s!"{kind} {name}" with
    | .error _ => { verdict := "sorry", usesSorry := true, reading := s!"{kind} {name}: proofs.json has no line for it; make selfhost-check checks it" }
    | .ok line =>
      let strs (k : String) := ((line.getObjValD k).getArr?).toOption.getD #[] |>.toList.filterMap (·.getStr?.toOption)
      let reached := (line.getObjValD "reached").getNat?.toOption.getD 0
      if (line.getObjValD "exists") != Json.bool true then failed s!"{kind} {name}: no such function in the built environment"
      else if !(strs "problems").isEmpty then failed s!"{kind} {name}: {"; ".intercalate (strs "problems")}"
      else { verdict := "proof", met := true,
             reading := s!"{kind} {name}: the {reached} LeanFM definitions it can reach {what}" ++
               (if (strs "exceptions").isEmpty then "" else s!"; declared exceptions: {"; ".intercalate (strs "exceptions")}") }

/-- A signal requirement over its samples (selfhost.requirements.signal): check_signal's answer, tested
when the claim holds over the one recorded run, failing when it fails or the samples cannot be read.
`input` is the argument check_signal takes for them: samples (a JSON array) or log (event lines). -/
def signalChecked (claim start : String) (input : Except String (String × Json)) : Checked :=
  match input with
  | .error e => failed e
  | .ok (key, v) =>
    -- from: a number as the entry wrote it, read as JSON
    let args := [("claim", Json.str claim), (key, v)] ++
      (match Json.parse start with | .ok (.num n) => [("from", Json.num n)] | _ => [])
    match LeanFM.Signal.check (Json.mkObj args) with
    | .error e => failed s!"check_signal refused the claim: {e}"
    | .ok r =>
      let margin := (r.getObjValD "margin").compress
      if get r "verdict" == "holds" then
        { verdict := "tested", met := true, reading := s!"check_signal: {claim} holds over the samples, margin {margin}" }
      else
        let first := (r.getObjValD "firstFailure").compress
        { verdict := "fails", failing := true, reading := s!"check_signal: {claim} fails, margin {margin}; first failing sample {first}" }

/-- A named test with no run: sorry, since only a run judged against the requirement counts as tested. -/
def testChecked (name : String) : Checked :=
  { verdict := "sorry", usesSorry := true,
    reading := s!"names test {name} but gives no run to judge; give the run's log with conform" }

/-- The standing of one requirement in one implementation, strongest first: proved (its CTL holds
over the protocol and its run conforms), tested (a conforming run meets it), sorry, failing. -/
def status (req : Checked) (ev : Option Checked) : String :=
  let evPasses := (ev.map (·.met)).getD false
  let evFails := (ev.map (·.failing)).getD false
  if req.failing || evFails then "failing"
  -- a theorem states the requirement, so passing proof evidence is proved whatever the requirement
  else if evPasses && (ev.map (·.verdict)) == some "proof" then "proved"
  else if req.met && evPasses then "proved"
  else if evPasses then "tested"
  else if (ev.map (·.verdict)) == some "conjectured" then "conjectured"
  else "sorry"

/-- The standings, strongest first. -/
def standings : List String := ["proved", "tested", "conjectured", "assumed", "sorry", "failing"]

end LeanFM.RequirementCtl
