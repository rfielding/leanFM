import LeanFM.Session.Coverage
import LeanFM.Ears
import LeanFM.OpenSpecView
import LeanFM.OpenSpec
import LeanFM.SessionTools
import LeanFM.SpecGame

/-! # kiro_check: a project's Kiro specs, read inside its root and checked over a protocol
(clause selfhost.requirements.kiro)

Reads `<dir>/<feature>/requirements.md` and `tasks.md` through ProjectView.inside, bounded as
openspec_check's reads are; translates each acceptance criterion by its EARS pattern and backquoted
message names (LeanFM.Ears); decides each formula with session_ctl over the named protocol; and
reports the criteria, their verdicts and the findings. Read-only. -/

namespace LeanFM.KiroView
open Lean LeanFM.ProjectView LeanFM.Ears

def get (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- A protocol file of a project, read inside its root and parsed: the arguments the session tools
take for it, its name and its messages. -/
def loadProtocol (p : Project) (file : String) (protocolName : Option String) : IO (Except String (Json × String × List String)) := do
  if !OpenSpecView.safeDir file then return .error s!"file {file}: a file is a relative path inside the project root"
  let some (lean, _) ← OpenSpecView.readText p file | return .error s!"file {file}: no such file inside {p.name}'s root"
  let protoArgs := Json.mkObj ([("lean", Json.str lean)] ++
    (match protocolName with | some n => [("protocolName", Json.str n)] | none => []))
  match SessionTools.parseProtocol protoArgs with
  | .ok q => return .ok (protoArgs, q.name, q.global.labels.eraseDups)
  | .error e => return .error s!"file {file}: {e}"

/-- The protocols the given names (areas or features) are named for, compared lowercase with only letters
and digits kept: those of `file`, then, for names none of them matches, those of the project's other
specification files (selfhost.requirements.openspec.spectra, .ears). Each with loadProtocol's answer. -/
def protocolsFor (p : Project) (file : String) (names : List String) : IO (List (String × String × (Json × String × List String))) := do
  let norm (x : String) := String.ofList (x.toLower.toList.filter Char.isAlphanum)
  let protoLines (t : String) : List String := (t.splitOn "\n").filterMap fun l =>
    if l.startsWith "protocol " then ((l.drop "protocol ".length).toString.splitOn " ").head?.map (·.splitOn "(" |>.headD "") else none
  let mut out : List (String × String × (Json × String × List String)) := []
  if let some (t, _) ← OpenSpecView.readText p file then
    for n in protoLines t do
      if let .ok x ← loadProtocol p file (some n) then out := out ++ [(n, file, x)]
  let unmatched := names.filter fun a => !out.any (norm ·.1 == norm a)
  if !unmatched.isEmpty then
    let (listed, _) ← ProjectView.protocolFiles p
    for f in (ProjectView.specProtocols p listed).toList.filter (· != file) do
      let some (t, _) ← OpenSpecView.readText p f | continue
      for n in (protoLines t).filter (fun n => unmatched.any (norm · == norm n)) do
        if let .ok x ← loadProtocol p f (some n) then out := out ++ [(n, f, x)]
  return out

/-- A translated formula decided over the protocol: verdict, report, and the messages of the path when
disproved; a criterion with no formula is sorry, its report saying why. -/
def fromAnswer (r : Except String Json) : String × String × List String :=
    match r with
    | .ok a =>
      let steps := (((a.getObjValD "evidence").getObjValD "path").getArr?).toOption.getD #[]
      let msgs := steps.toList.filterMap fun st => (st.getObjValAs? String "message").toOption
      (get a "verdict", (if (get a "report").isEmpty then get a "reading" else get a "report"),
        if get a "verdict" == "disproved" then msgs else [])
    | .error e => ("refused", e, [])

def decide (protoArgs : Json) (tr : Translation) : String × String × List String :=
  match tr.formula with
  | some f =>
    match SessionTools.ctl (protoArgs.setObjVal! "formula" (Json.str f)) with
    | .ok a =>
      let steps := (((a.getObjValD "evidence").getObjValD "path").getArr?).toOption.getD #[]
      let msgs := steps.toList.filterMap fun st => (st.getObjValAs? String "message").toOption
      (get a "verdict", (if (get a "report").isEmpty then get a "reading" else get a "report"),
        if get a "verdict" == "disproved" then msgs else [])
    | .error e => ("refused", e, [])
  | none => ("sorry", tr.why, [])

/-- A decided verdict with the translation's deadline taken into account (selfhost.requirements.ears.deadlines):
a proof of the response leaves a requirement with a deadline sorry, its deadline checked over runs;
any other verdict stands. -/
def withDeadlineVerdict (deadline formula : String) (o : String × String × List String) : String × String × List String :=
  if !deadline.isEmpty && o.1 == "proved" then
    ("sorry", s!"the response is proved to follow ({formula}); its deadline, within {deadline}, is checked over runs: state it in the protocol as an obligation requiring the response within {deadline}, and run it (protocol_view with source simulated or actual)", [])
  else o

/-- Several translations decided over one protocol in one batch (SessionTools.ctlMany, the interleaved
model built once): each one's verdict, report and path, as decide gives it alone; a translation with no
formula is sorry, its report saying why. A draft given is the protocol's (SessionTools.wholeDraft),
shared with the caller's other batches. -/
def decideAll (protoArgs : Json) (trs : List Translation) (draft : Option (Thunk (Except String (Json × Nat))) := none) : List (String × String × List String) :=
  let formulas := trs.filterMap (·.formula)
  let decided := formulas.zip ((SessionTools.ctlMany protoArgs formulas draft).map fromAnswer)
  trs.map fun tr => match tr.formula with
    | some f =>
      -- a deadline is a matter of runs: a proof of the response leaves the requirement sorry; a
      -- disproof stays, since what may never come cannot come in time
      withDeadlineVerdict tr.deadline f ((decided.lookup f).getD (decide protoArgs tr))
    | none => ("sorry", tr.why, [])

/-- One decided criterion as kiro_check and openspec_check answer it, and kiro_diagram draws it. -/
def criterionJson (id requirement title text pattern : String) (tr : Translation) (verdict report : String) (path : List String) : Json :=
  Json.mkObj [("id", Json.str id), ("requirement", Json.str requirement), ("title", Json.str title),
    ("text", Json.str text), ("pattern", Json.str pattern),
    ("trigger", Json.str tr.trigger), ("response", Json.str tr.response), ("path", toJson path),
    ("formula", match tr.formula with | some f => Json.str f | none => Json.null), ("verdict", Json.str verdict), ("report", Json.str report)]

/-- The finding a decided criterion makes when the protocol contradicts it, if any. -/
def contradiction (whose : String) (verdict report : String) : Option String :=
  if verdict == "disproved" || verdict == "vacuous" then some s!"{whose} is {verdict}: {report}" else none

/-- The system roles a call names for the game (selfhost.requirements.game), and its strategy limit;
none when it names none. -/
def gameArgs (args : Json) : Except String (Option (List String × Nat)) := do
  match args.getObjVal? "system" with
  | .error _ => return none
  | .ok j => match fromJson? (α := List String) j with
    | .ok [] => throw "system names no role; name the roles that are the system, such as [\"Shop\"]"
    | .ok rs => return some (rs, (args.getObjValAs? Nat "maxStrategies").toOption.getD SpecGame.defaultMaxStrategies)
    | .error _ => throw "system is a list of the protocol's role names, such as [\"Shop\"]"

/-- The game over one spec's decided criteria: its JSON (null without system) and its findings, each
prefixed with whose they are. -/
def gameOf (protoArgs : Json) (game : Option (List String × Nat)) (whose : String) (crit : Array Json) : Except String (Json × List String) := do
  let some (players, maxS) := game | return (Json.null, [])
  let pairs := crit.toList.filterMap fun c => match c.getObjValD "formula" with
    | .str f => some (get c "id", f)
    | _ => none
  if pairs.isEmpty then return (Json.null, [])
  let (j, fs) ← SpecGame.play protoArgs players maxS pairs
  return (j, fs.map (s!"{whose}: " ++ ·))

/-- The game in words, per spec: its reading, and how the system could make each disproved criterion
hold alone. -/
def gameLines (specs : List Json) : List String :=
  specs.flatMap fun sp =>
    let g := sp.getObjValD "game"
    if g == Json.null then [] else
    let crit := ((sp.getObjValD "criteria").getArr?).toOption.getD #[]
    let disproved := (crit.toList.filter (get · "verdict" == "disproved")).map (get · "id")
    let alone := ((g.getObjValD "alone").getArr?).toOption.getD #[]
    [s!"{get sp "feature"} game: {get g "reading"}"] ++ (alone.toList.filterMap fun a =>
      if !disproved.contains (get a "id") then none
      else if (a.getObjValAs? Bool "realizable").toOption == some true then some s!"  {get a "id"}: the system could make it hold alone by {get a "how"}"
      else some s!"  {get a "id"}: the environment defeats it whatever the system keeps")

/-- kiro_check over one project, already resolved. -/
def check (p : Project) (args : Json) : IO (Except String (String × Json)) := do
  let dir := (args.getObjValAs? String "dir").toOption.getD ".kiro/specs"
  if !OpenSpecView.safeDir dir then return .error s!"dir {dir}: a directory is a relative path inside the project root"
  if (← inside p dir).isNone then return .error s!"dir {dir}: no such directory inside {p.name}'s root"
  let some file := (args.getObjValAs? String "file").toOption
    | return .error "kiro_check needs file, the protocol file the criteria speak of (such as LeanFM/LLMGenerated/LeanFM.leanfm)"
  let (protoArgs, protoName, messages) ← match ← loadProtocol p file (args.getObjValAs? String "protocolName").toOption with
    | .ok x => pure x
    | .error e => return .error e
  let game ← match gameArgs args with
    | .ok g => pure g
    | .error e => return .error e
  let mut findings : Array String := #[]
  let mut specsJ : Array Json := #[]
  -- the messages some criterion's formula names (possible should mean handled)
  let mut named : List String := []
  let mut read := 0
  -- a feature named for a protocol (of the file, or another spec file) is decided over it
  let norm (x : String) := String.ofList (x.toLower.toList.filter Char.isAlphanum)
  let features ← OpenSpecView.subdirs p dir
  let perProto ← protocolsFor p file features
  for feature in features do
    let (protoFile, protoArgs, protoName, messages) := match perProto.find? (norm ·.1 == norm feature) with
      | some (_, f, x) => (f, x)
      | none => (file, protoArgs, protoName, messages)
    if read ≥ OpenSpecView.maxFiles then findings := findings.push s!"cut short at {OpenSpecView.maxFiles} files: {dir}/{feature} not read"; continue
    let reqs ← match ← OpenSpecView.readText p s!"{dir}/{feature}/requirements.md" with
      | some (t, _) => do read := read + 1; pure (requirementsOf t)
      | none => pure []
    let tasks ← match ← OpenSpecView.readText p s!"{dir}/{feature}/tasks.md" with
      | some (t, _) => do read := read + 1; pure (tasksOf t)
      | none => pure []
    let mut verdicts : List (String × String) := []
    let mut critJ : Array Json := #[]
    -- the feature's criteria decided in one batch, the interleaved model built once (decideAll)
    let trsAll := reqs.flatMap fun r => r.criteria.map (translate messages ·)
    let decided := trsAll.zip (decideAll protoArgs trsAll) |>.map fun (tr, o) => (tr.formula, o)
    for r in reqs do
      for c in r.criteria do
        let tr := translate messages c
        if let some f := tr.formula then
          named := named ++ messages.filter fun m => LeanFM.Session.Coverage.named f m && !named.contains m
        for u in tr.unknown do
          findings := findings.push s!"{feature}: criterion {c.id} names `{u}`, which is no message of {protoName}"
        let (verdict, report, path) := match tr.formula with
          | some f => ((decided.find? (·.1 == some f)).map (·.2)).getD (decide protoArgs tr)
          | none => ("sorry", tr.why, [])
        if let some f := contradiction s!"{feature}: criterion {c.id}" verdict report then findings := findings.push f
        verdicts := verdicts ++ [(c.id, verdict)]
        critJ := critJ.push (criterionJson c.id r.number r.title c.text tr.pattern.name tr verdict report path)
    -- criteria that contradict in words (selfhost.requirements.openspec.spectra): read as scenarios
    let asSteps := reqs.flatMap fun r => r.criteria.filterMap fun c =>
      let (pat, cond, resp) := classify c.text
      -- the trigger without the THEN and THE SYSTEM that close it, so WHEN and IF forms compare
      let ws := (cond.splitOn " ").filter (!·.isEmpty)
      let ws := if ws.length ≥ 2 && (ws.drop (ws.length - 2)).map String.toUpper == ["THE", "SYSTEM"] then ws.take (ws.length - 2) else ws
      let ws := if (ws.getLast?.map String.toUpper) == some "THEN" then ws.dropLast else ws
      if pat == .event || pat == .unwanted then some (s!"criterion {c.id}", [s!"WHEN {" ".intercalate ws}", s!"THEN {resp}"]) else none
    for (a, b, trig, req, forb) in OpenSpec.contradictionsIn asSteps [] do
      findings := findings.push s!"{feature}: {a} and {b} contradict: when {trig}, the first requires \"{req}\" and the second forbids \"{forb}\"; no system satisfies both (decided from the words alone)"
    for t in tasks.filter (·.done) do
      for ref in t.refs do
        match verdicts.lookup ref with
        | none => findings := findings.push s!"{feature}: task \"{t.text}\" is ticked and names criterion {ref}, which does not exist"
        | some v =>
          if v != "proved" then
            findings := findings.push s!"{feature}: task \"{t.text}\" is ticked, but criterion {ref} is {v}"
    let (gameJ, gameFs) ← match gameOf protoArgs game feature critJ with
      | .ok x => pure x
      | .error e => return .error e
    findings := findings ++ gameFs.toArray
    specsJ := specsJ.push (Json.mkObj [("feature", Json.str feature), ("protocolName", Json.str protoName), ("protocolFile", Json.str protoFile),
      ("criteria", Json.arr critJ), ("game", gameJ),
      ("tasks", Json.arr (tasks.toArray.map fun t => Json.mkObj [("text", Json.str t.text), ("done", Json.bool t.done), ("requirements", toJson t.refs)]))])
  let crit := specsJ.foldl (fun n s => n + (((s.getObjValD "criteria").getArr?).toOption.getD #[]).size) 0
  let proved := specsJ.foldl (fun n s => n + ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).filter (get · "verdict" == "proved")).size) 0
  let unhandled := messages.eraseDups.filter (!named.contains ·)
  let reading := s!"{p.name} {dir} over {protoName}: {specsJ.size} spec{if specsJ.size == 1 then "" else "s"}, {crit} {if crit == 1 then "criterion" else "criteria"}, {proved} proved; {findings.size} finding{if findings.size == 1 then "" else "s"}" ++
    (if unhandled.isEmpty then "" else s!"; possible, named by no criterion: {", ".intercalate unhandled}")
  let body := Json.mkObj [("tool", "kiro_check"), ("project", Json.str p.name), ("dir", Json.str dir), ("file", Json.str file),
    ("protocol", Json.str protoName), ("verdict", Json.str (if findings.isEmpty then "consistent" else "findings")),
    ("reading", Json.str reading), ("findings", toJson findings.toList), ("unhandled", toJson unhandled), ("specs", Json.arr specsJ)]
  let lines := specsJ.toList.flatMap fun s => ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList.map fun c =>
    s!"{get s "feature"} {get c "id"} ({get c "pattern"}): {get c "verdict"}" ++
      (match c.getObjValD "formula" with
       | .str f => s!" {f}" ++ (if get c "verdict" == "proved" || (get c "report").isEmpty then "" else s!"; {get c "report"}")
       | _ => s!", {get c "report"}"))
  let lines := lines ++ gameLines specsJ.toList
  return .ok (reading ++ "\n" ++ "\n".intercalate lines ++ (if findings.isEmpty then "" else "\n" ++ "\n".intercalate (findings.toList.map ("- " ++ ·))), body)

/-- A project's own protocol file, for a call that names none: its manifest's protocol, or else
spec/<Name>.leanfm, when the file is there; none for LeanFM, whose protocols are many. -/
def defaultFile (p : Project) : IO (Option String) := do
  if p.isLeanFM then return none
  for c in (p.manifest.getObjValAs? String "protocol").toOption.toList ++ [s!"spec/{p.name}.leanfm"] do
    if OpenSpecView.safeDir c then
      if (← OpenSpecView.readText p c).isSome then return some c
  return none

/-- The call's arguments with the project's own protocol file when it names none, and whether it was
chosen so. -/
def withDefaultFile (args : Json) : IO (Json × Bool) := do
  if (args.getObjValAs? String "file").toOption.isSome then return (args, false)
  let name := (args.getObjValAs? String "project").toOption.getD "LeanFM"
  let some p := (← projects).find? (·.name == name) | return (args, false)
  match ← defaultFile p with
  | some f => return (args.setObjVal! "file" (Json.str f), true)
  | none => return (args, false)

def answer (args : Json) : IO (Except String (String × Json)) := do
  let ps ← projects
  let name := (args.getObjValAs? String "project").toOption.getD "LeanFM"
  let some p := ps.find? (·.name == name)
    | return .error s!"project must be one of {", ".intercalate (ps.toList.map (·.name))}"
  let (args, chosen) ← withDefaultFile args
  match ← check p args with
  | .ok (t, b) => return .ok (t, if chosen then b.setObjVal! "fileChosen" (args.getObjValD "file") else b)
  | .error e => return .error e

end LeanFM.KiroView
