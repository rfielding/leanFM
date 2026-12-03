import LeanFM.Session.Coverage
import LeanFM.KiroView

/-! # OpenSpec scenarios decided over a protocol (clause selfhost.requirements.openspec.scenarios)

openspec_check with `file` reads the directory as before, then translates every scenario of the main
specs and of each open change's ADDED and MODIFIED requirements (LeanFM.Ears.translateScenario) and
decides it over the protocol as kiro_check decides a criterion (KiroView.decide). Scenario N.k of an
area is requirement N's scenario k in the order written; a change numbers its own requirements across
its areas. The answer keeps openspec_check's fields and adds `specs` (one per area) and `changeSpecs`
(one per open change) in kiro_check's shape, so kiro_diagram's drawings draw them. Without `file` the
answer is openspec_check's, unchanged. -/

namespace LeanFM.OpenSpecDecide
open Lean LeanFM.ProjectView LeanFM.Ears LeanFM.OpenSpec

def get (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- The pattern a scenario's translation is written with, in OpenSpec's words. -/
def patternName (tr : Translation) : String :=
  match tr.formula, tr.shape with
  | some _, "never" => "WHEN/THEN NOT" | some _, "before" => "WHEN/THEN already" | some _, "next" => "WHEN/THEN next" | some _, "beforeEnd" => "WHEN/THEN before the end" | some _, "until" => "WHEN/THEN NOT until" | some _, "may" => "WHEN/THEN MAY" | some _, "mayNext" => "WHEN/THEN MAY next"
  | some _, _ => "WHEN/THEN" | none, _ => match tr.pattern with
    | .event => "WHEN/THEN" | .unwanted => "WHEN/THEN NOT" | _ => "no WHEN and THEN"

/-- The scenarios of these requirements, decided: one criterion per scenario, ids N.k. Returns the
criteria, each requirement's name with its criteria's ids and verdicts, and the findings. -/
def decideAll (protoArgs : Json) (protoName : String) (messages : List String) (whose : String) (after : String)
    (reqs : List OpenSpec.Requirement) : List Json × List (String × List (String × String)) × List String × List String := Id.run do
  let mut crit : Array Json := #[]
  let mut questions : Array String := #[]
  let mut byReq : Array (String × List (String × String)) := #[]
  let mut fs : Array String := #[]
  -- every scenario's formula decided in one batch, the interleaved model built once (SessionTools.ctlMany)
  let trs := reqs.map fun r => r.scenarios.map fun (_, steps) => translateScenario messages steps
  let formulas := (trs.flatMap id).filterMap (·.formula)
  let answers := SessionTools.ctlMany protoArgs formulas
  let decided : List (String × (String × String × List String)) := formulas.zip (answers.map KiroView.fromAnswer)
  for (r, i) in reqs.zipIdx do
    let mut mine : Array (String × String) := #[]
    for ((sname, steps), k) in r.scenarios.zipIdx do
      let id := s!"{i + 1}.{k + 1}"
      let tr := translateScenario messages steps
      -- a step naming no message is a question for the person, answered by a term (selfhost.requirements.openspec.terms)
      for k in ["WHEN", "THEN"] do
        if tr.formula.isNone && tr.why == s!"its {k} names no message of the protocol" then
          let text := " ".intercalate (((Ears.stepsOf steps).filter (·.1 == k)).map (·.2))
          questions := questions.push s!"{whose}: scenario {id} ({r.name} / {sname}): which message of {protoName} does {k} \"{text}\" mean? Bind the phrase to it in leanfm-terms.json"
      for u in tr.unknown do
        fs := fs.push s!"{whose}: scenario {id} ({r.name} / {sname}) names `{u}`, which is no message of {protoName}"
      let (verdict, report, path) := match tr.formula with
        | some f => (decided.lookup f).getD (KiroView.decide protoArgs tr)
        | none => ("sorry", tr.why, [])
      if let some f := KiroView.contradiction s!"{whose}: scenario {id} ({r.name} / {sname})" verdict report then
        fs := fs.push (f ++ after)
      crit := crit.push (KiroView.criterionJson id s!"{i + 1}" r.name (" ".intercalate steps) (patternName tr) tr verdict report path)
      mine := mine.push (id, verdict)
    byReq := byReq.push (r.name, mine.toList)
  return (crit.toList, byReq.toList, fs.toList, questions.toList)

/-- A task's criteria: the ids of the scenarios of each requirement it names in backquotes, or the name
itself when no requirement has it (drawn as missing). -/
def refsOf (byReq : List (String × List (String × String))) (t : OpenSpec.Task) : List String :=
  (quotedNames t.text).flatMap fun n => match byReq.lookup n with
    | some ids => ids.map (·.1)
    | none => [n]

def taskJson (byReq : List (String × List (String × String))) (t : OpenSpec.Task) : Json :=
  Json.mkObj [("text", Json.str t.text), ("done", Json.bool t.done), ("requirements", toJson (refsOf byReq t))]

def answer (args : Json) : IO (Except String (String × Json)) := do
  let (text, body) ← match ← OpenSpecView.answer args with
    | .ok x => pure x
    | .error e => return .error e
  let some file := (args.getObjValAs? String "file").toOption | return .ok (text, body)
  let r ← match ← OpenSpecView.gather args with
    | .ok r => pure r
    | .error e => return .error e
  let (protoArgs, protoName, messages) ← match ← KiroView.loadProtocol r.project file (args.getObjValAs? String "protocolName").toOption with
    | .ok x => pure x
    | .error e => return .error e
  let game ← match KiroView.gameArgs args with
    | .ok g => pure g
    | .error e => return .error e
  -- an area named for a protocol of the file is decided over it (selfhost.requirements.openspec.spectra)
  let lean := (protoArgs.getObjValAs? String "lean").toOption.getD ""
  let protoNames : List String := match LeanFM.Session.Text.readText lean with
    | .ok (defs, _) => defs.map (·.name)
    | .error _ => []
  let norm (x : String) := String.ofList (x.toLower.toList.filter Char.isAlphanum)
  let explicit := (args.getObjValAs? String "protocolName").toOption.isSome
  let mut perProto : List (String × (Json × String × List String)) := []
  for n in protoNames do
    if let .ok x ← KiroView.loadProtocol r.project file (some n) then perProto := perProto ++ [(n, x)]
  -- an area no protocol of the file is named for may be one of another specification file's
  let named (a : String) := perProto.any (norm ·.1 == norm a)
  let unmatched := ((r.main.map (·.area)).eraseDups).filter (!named ·)
  if !explicit && !unmatched.isEmpty then
    let (listed, _) ← ProjectView.protocolFiles r.project
    for f in (ProjectView.specProtocols r.project listed).toList.filter (· != file) do
      let some (t, _) ← OpenSpecView.readText r.project f | continue
      let names := (t.splitOn "\n").filterMap fun l =>
        if l.startsWith "protocol " then ((l.drop "protocol ".length).toString.splitOn " ").head?.map (·.splitOn "(" |>.headD "") else none
      for n in names.filter (fun n => unmatched.any (norm · == norm n)) do
        if let .ok x ← KiroView.loadProtocol r.project f (some n) then perProto := perProto ++ [(n, x)]
  let protocolFor (area : String) : Json × String × List String :=
    if explicit then (protoArgs, protoName, messages) else
    match perProto.find? (norm ·.1 == norm area) with
    | some (_, x) => x
    | none => (protoArgs, protoName, messages)
  let allMessages := (messages ++ perProto.flatMap (·.2.2.2)).eraseDups
  -- terms: leanfm-terms.json in the OpenSpec directory, and the terms argument, which wins per phrase
  let termsOf (j : Json) : List (String × String) := match j with
    | .obj kvs => kvs.toList.filterMap fun (k, v) => v.getStr?.toOption.map (k, ·)
    | _ => []
  let fileTerms ← match ← OpenSpecView.readText r.project s!"{r.dir}/leanfm-terms.json" with
    | some (t, _) => pure (termsOf ((Json.parse t).toOption.getD Json.null))
    | none => pure []
  let argTerms := termsOf (args.getObjValD "terms")
  let merged := argTerms ++ fileTerms.filter fun (ph, _) => !argTerms.any (·.1 == ph)
  let terms := merged.filter fun (_, m) => allMessages.contains m
  let termFindings := (merged.filter fun (_, m) => !allMessages.contains m).map fun (ph, m) =>
    s!"term \"{ph}\" names {m}, which is no message of {protoName}"
  let bindReq (rq : OpenSpec.Requirement) : OpenSpec.Requirement :=
    { rq with scenarios := rq.scenarios.map fun (n, st) => (n, st.map (Ears.bindTerms terms)) }
  let bindDelta (d : OpenSpec.Delta) : OpenSpec.Delta := { d with added := d.added.map bindReq, modified := d.modified.map bindReq }
  let bindChange (c : OpenSpec.Change) : OpenSpec.Change := { c with deltas := c.deltas.map bindDelta }
  let r : OpenSpecView.Read := { r with main := r.main.map bindReq, changes := r.changes.map bindChange }
  let openChanges := r.changes.filter (!·.archived)
  let mut findings : Array String := termFindings.toArray
  let mut questions : Array String := #[]
  let mut specs : Array Json := #[]
  let mut mainByReq : List (String × List (String × String)) := []
  let areas := (r.main.map (·.area)).eraseDups
  for area in areas do
    let reqs := r.main.filter (·.area == area)
    let (aArgs, aName, aMsgs) := protocolFor area
    let (crit, byReq, fs, qs) := decideAll aArgs aName aMsgs area "" reqs
    questions := questions ++ qs.toArray
    findings := findings ++ fs.toArray
    -- qualified by area, so a change's task naming a main-spec requirement never lands on the change's own N.k
    mainByReq := mainByReq ++ byReq.map fun (n, ids) => (n, ids.map fun (i, v) => (s!"{area} {i}", v))
    let names := reqs.map (·.name)
    let tasks := openChanges.flatMap fun c => c.tasks.filter fun t => (quotedNames t.text).any names.contains
    let (gameJ, gameFs) ← match KiroView.gameOf aArgs game area crit.toArray with
      | .ok x => pure x
      | .error e => return .error e
    findings := findings ++ gameFs.toArray
    specs := specs.push (Json.mkObj [("feature", Json.str area), ("criteria", Json.arr crit.toArray), ("game", gameJ),
      ("tasks", Json.arr (tasks.toArray.map (taskJson byReq)))])
  let mut changeSpecs : Array Json := #[]
  for c in openChanges do
    let reqs := c.deltas.flatMap fun d => d.added ++ d.modified
    let (crit, byReq, fs, qs) := decideAll protoArgs protoName messages s!"change {c.name}" s!", so applying it would contradict {protoName}" reqs
    questions := questions ++ qs.toArray
    findings := findings ++ fs.toArray
    let known := byReq ++ mainByReq
    for t in c.tasks.filter (·.done) do
      for n in quotedNames t.text do
        if let some ids := known.lookup n then
          if let some (sid, v) := ids.find? (·.2 != "proved") then
            findings := findings.push s!"change {c.name}: task \"{t.text}\" is ticked, but scenario {sid} of requirement {n} is {v}"
    -- the main-spec scenarios its tasks name, drawn beside the change's own as external
    let named := (c.tasks.flatMap fun t => quotedNames t.text).eraseDups
    let external := named.flatMap fun n => match byReq.lookup n with
      | some _ => []
      | none => ((mainByReq.lookup n).getD []).map fun (i, v) =>
          Json.mkObj [("id", Json.str i), ("verdict", Json.str v), ("title", Json.str n)]
    let (gameJ, gameFs) ← match KiroView.gameOf protoArgs game s!"change {c.name}" crit.toArray with
      | .ok x => pure x
      | .error e => return .error e
    findings := findings ++ gameFs.toArray
    changeSpecs := changeSpecs.push (Json.mkObj [("feature", Json.str c.name), ("criteria", Json.arr crit.toArray), ("game", gameJ),
      ("external", Json.arr external.toArray), ("tasks", Json.arr (c.tasks.toArray.map (taskJson known)))])
  -- the step from OpenSpec to EARS (selfhost.requirements.openspec.ears): one requirements.md per area and change
  let mdOf (reqs : List OpenSpec.Requirement) := reqs.map fun r => (r.name, r.scenarios)
  let ears := (areas.map fun area => Json.mkObj [("feature", Json.str area), ("requirementsMd", Json.str (Ears.requirementsMd area
      s!"the requirements of OpenSpec area {area} restated in EARS by openspec_check, scenario N.k as criterion N.k" (protocolFor area).2.2
      (mdOf (r.main.filter (·.area == area)))))]) ++
    (openChanges.map fun c => Json.mkObj [("feature", Json.str c.name), ("requirementsMd", Json.str (Ears.requirementsMd c.name
      s!"the ADDED and MODIFIED requirements of OpenSpec change {c.name} restated in EARS by openspec_check, scenario N.k as criterion N.k" messages
      (mdOf (c.deltas.flatMap fun d => d.added ++ d.modified))))])
  let allCrit := (specs ++ changeSpecs).toList.flatMap fun s => (((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList
  let proved := (allCrit.filter (get · "verdict" == "proved")).length
  let before := ((body.getObjValD "findings").getArr?).toOption.getD #[]
  -- a requirement the protocol decides is backed by its scenarios: the finding that no LeanFM
  -- requirement backs its task gives way to the scenarios' own (a task over one not proved is above)
  let decided := (specs ++ changeSpecs).toList.flatMap fun s =>
    ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList.map (get · "title"))
  let unbacked (f : String) : Bool := decided.any fun n => f.endsWith s!"but no LeanFM requirement named {n} backs it"
  let allFindings := (before.toList.filterMap (·.getStr?.toOption)).filter (!unbacked ·) ++ findings.toList
  let parts := (get body "reading").splitOn "; "
  -- possible should mean handled: the messages no scenario's formula names, a warning, never a finding
  let formulas := allCrit.filterMap fun c => (c.getObjValAs? String "formula").toOption
  let unhandled := messages.eraseDups.filter fun m => !(formulas.any fun f => LeanFM.Session.Coverage.named f m)
  let reading := s!"{parts.headD ""}; over {protoName}: {allCrit.length} scenario{if allCrit.length == 1 then "" else "s"}, {proved} proved; {allFindings.length} finding{if allFindings.length == 1 then "" else "s"}" ++
    String.join ((parts.drop 2).map ("; " ++ ·)) ++
    (if unhandled.isEmpty then "" else s!"; possible, named by no scenario: {", ".intercalate unhandled}")
  let lines := (specs ++ changeSpecs).toList.flatMap fun s => ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList.map fun c =>
    s!"{get s "feature"} {get c "id"} ({get c "title"}; {get c "pattern"}): {get c "verdict"}" ++
      (match c.getObjValD "formula" with
       | .str f => s!" {f}" ++ (if get c "verdict" == "proved" then "" else s!"; {get c "report"}")
       | _ => s!", {get c "report"}"))
  let body := ((((((body.setObjVal! "verdict" (Json.str (if allFindings.isEmpty then "consistent" else "findings"))).setObjVal! "reading" (Json.str reading)).setObjVal!
    "findings" (toJson allFindings)).setObjVal! "file" (Json.str file)).setObjVal! "protocol" (Json.str protoName)).setObjVal!
    "specs" (Json.arr specs)).setObjVal! "changeSpecs" (Json.arr changeSpecs) |>.setObjVal! "unhandled" (toJson unhandled) |>.setObjVal! "ears" (Json.arr ears.toArray)
    |>.setObjVal! "questions" (toJson questions.toList) |>.setObjVal! "terms" (Json.mkObj (terms.map fun (ph, m) => (ph, Json.str m)))
  let lines := lines ++ KiroView.gameLines (specs ++ changeSpecs).toList
  return .ok (reading ++ "\n" ++ "\n".intercalate lines ++
    (if allFindings.isEmpty then "" else "\n" ++ "\n".intercalate (allFindings.map ("- " ++ ·))), body)

end LeanFM.OpenSpecDecide
