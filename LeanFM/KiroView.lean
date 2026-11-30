import LeanFM.Ears
import LeanFM.OpenSpecView
import LeanFM.SessionTools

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

/-- A translated formula decided over the protocol: verdict, report, and the messages of the path when
disproved; a criterion with no formula is sorry, its report saying why. -/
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

/-- One decided criterion as kiro_check and openspec_check answer it, and kiro_diagram draws it. -/
def criterionJson (id requirement title text pattern : String) (tr : Translation) (verdict report : String) (path : List String) : Json :=
  Json.mkObj [("id", Json.str id), ("requirement", Json.str requirement), ("title", Json.str title),
    ("text", Json.str text), ("pattern", Json.str pattern),
    ("trigger", Json.str tr.trigger), ("response", Json.str tr.response), ("path", toJson path),
    ("formula", match tr.formula with | some f => Json.str f | none => Json.null), ("verdict", Json.str verdict), ("report", Json.str report)]

/-- The finding a decided criterion makes when the protocol contradicts it, if any. -/
def contradiction (whose : String) (verdict report : String) : Option String :=
  if verdict == "disproved" || verdict == "vacuous" then some s!"{whose} is {verdict}: {report}" else none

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
  let mut findings : Array String := #[]
  let mut specsJ : Array Json := #[]
  let mut read := 0
  for feature in ← OpenSpecView.subdirs p dir do
    if read ≥ OpenSpecView.maxFiles then findings := findings.push s!"cut short at {OpenSpecView.maxFiles} files: {dir}/{feature} not read"; continue
    let reqs ← match ← OpenSpecView.readText p s!"{dir}/{feature}/requirements.md" with
      | some (t, _) => do read := read + 1; pure (requirementsOf t)
      | none => pure []
    let tasks ← match ← OpenSpecView.readText p s!"{dir}/{feature}/tasks.md" with
      | some (t, _) => do read := read + 1; pure (tasksOf t)
      | none => pure []
    let mut verdicts : List (String × String) := []
    let mut critJ : Array Json := #[]
    for r in reqs do
      for c in r.criteria do
        let tr := translate messages c
        for u in tr.unknown do
          findings := findings.push s!"{feature}: criterion {c.id} names `{u}`, which is no message of {protoName}"
        let (verdict, report, path) := decide protoArgs tr
        if let some f := contradiction s!"{feature}: criterion {c.id}" verdict report then findings := findings.push f
        verdicts := verdicts ++ [(c.id, verdict)]
        critJ := critJ.push (criterionJson c.id r.number r.title c.text tr.pattern.name tr verdict report path)
    for t in tasks.filter (·.done) do
      for ref in t.refs do
        match verdicts.lookup ref with
        | none => findings := findings.push s!"{feature}: task \"{t.text}\" is ticked and names criterion {ref}, which does not exist"
        | some v =>
          if v != "proved" then
            findings := findings.push s!"{feature}: task \"{t.text}\" is ticked, but criterion {ref} is {v}"
    specsJ := specsJ.push (Json.mkObj [("feature", Json.str feature), ("criteria", Json.arr critJ),
      ("tasks", Json.arr (tasks.toArray.map fun t => Json.mkObj [("text", Json.str t.text), ("done", Json.bool t.done), ("requirements", toJson t.refs)]))])
  let crit := specsJ.foldl (fun n s => n + (((s.getObjValD "criteria").getArr?).toOption.getD #[]).size) 0
  let proved := specsJ.foldl (fun n s => n + ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).filter (get · "verdict" == "proved")).size) 0
  let reading := s!"{p.name} {dir} over {protoName}: {specsJ.size} spec{if specsJ.size == 1 then "" else "s"}, {crit} criteria, {proved} proved; {findings.size} finding{if findings.size == 1 then "" else "s"}"
  let body := Json.mkObj [("tool", "kiro_check"), ("project", Json.str p.name), ("dir", Json.str dir), ("file", Json.str file),
    ("protocol", Json.str protoName), ("verdict", Json.str (if findings.isEmpty then "consistent" else "findings")),
    ("reading", Json.str reading), ("findings", toJson findings.toList), ("specs", Json.arr specsJ)]
  let lines := specsJ.toList.flatMap fun s => ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList.map fun c =>
    s!"{get s "feature"} {get c "id"} ({get c "pattern"}): {get c "verdict"}" ++
      (match c.getObjValD "formula" with
       | .str f => s!" {f}" ++ (if get c "verdict" == "proved" || (get c "report").isEmpty then "" else s!"; {get c "report"}")
       | _ => s!", {get c "report"}"))
  return .ok (reading ++ "\n" ++ "\n".intercalate lines ++ (if findings.isEmpty then "" else "\n" ++ "\n".intercalate (findings.toList.map ("- " ++ ·))), body)

def answer (args : Json) : IO (Except String (String × Json)) := do
  let ps ← projects
  let name := (args.getObjValAs? String "project").toOption.getD "LeanFM"
  let some p := ps.find? (·.name == name)
    | return .error s!"project must be one of {", ".intercalate (ps.toList.map (·.name))}"
  check p args

end LeanFM.KiroView
