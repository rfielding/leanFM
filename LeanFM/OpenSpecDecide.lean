import LeanFM.Session.Coverage
import LeanFM.KiroView
import LeanFM.SessionTools.Offer
import LeanFM.OpenSpecSource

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
  | some _, "never" => "WHEN/THEN NOT" | some _, "before" => "WHEN/THEN already" | some _, "next" => "WHEN/THEN next" | some _, "beforeEnd" => "WHEN/THEN before the end" | some _, "until" => "WHEN/THEN NOT until" | some _, "fromStart" => "WHEN it starts" | some _, "atEnd" => "WHEN it ends, last" | some _, "endAfter" => "WHEN it ends, already" | some _, "canEnd" => "it can always end" | some _, "may" => "WHEN/THEN MAY" | some _, "mayNext" => "WHEN/THEN MAY next"
  | some _, _ => "WHEN/THEN" | none, _ => match tr.pattern with
    | .event => "WHEN/THEN" | .unwanted => "WHEN/THEN NOT" | _ => "no WHEN and THEN"

/-- The scenarios of these requirements, decided: one criterion per scenario, ids N.k. Returns the
criteria, each requirement's name with its criteria's ids and verdicts, and the findings. -/
def decideAll (protoArgs : Json) (protoName : String) (messages : List String) (whose : String) (after : String)
    (reqs : List OpenSpec.Requirement) (draft : Option (Thunk (Except String (Json × Nat))) := none)
    (measured : List (String × String) := []) : List Json × List (String × List (String × String)) × List String × List String := Id.run do
  let mut crit : Array Json := #[]
  let mut questions : Array String := #[]
  let mut byReq : Array (String × List (String × String)) := #[]
  let mut fs : Array String := #[]
  -- every scenario decided in one batch, the interleaved model built once (KiroView.decideAll)
  let trs := (reqs.flatMap fun r => r.scenarios.map fun (_, steps) => translateScenario messages steps)
  let decided := trs.zip (KiroView.decideAll protoArgs trs draft) |>.map fun (tr, o) => (tr.formula, o)
  for (r, i) in reqs.zipIdx do
    let mut mine : Array (String × String) := #[]
    for ((sname, steps), k) in r.scenarios.zipIdx do
      let id := s!"{i + 1}.{k + 1}"
      let tr := translateScenario messages steps
      -- a requirement restated as a signal claim is measured, not ordered (selfhost.requirements.openspec.measured)
      if let some claim := measured.lookup r.name then
        crit := crit.push (KiroView.criterionJson id s!"{i + 1}" r.name (" ".intercalate steps) "measured" { tr with formula := none }
          "measured" s!"measured: {claim}, decided by check_signal over measured values" [])
        mine := mine.push (id, "measured")
        continue
      -- a step naming no message is a question for the person, answered by a term (selfhost.requirements.openspec.terms)
      for k in ["WHEN", "THEN"] do
        if tr.formula.isNone && tr.why == s!"its {k} names no message of the protocol" then
          let text := " ".intercalate (((Ears.stepsOf steps).filter (·.1 == k)).map (·.2))
          questions := questions.push s!"{whose}: scenario {id} ({r.name} / {sname}): which message of {protoName} does {k} \"{text}\" mean? Bind the phrase to it in leanfm-terms.json; if it speaks of a value or a time, not a message, say so: it becomes a where clause or a deadline"
      for u in tr.unknown do
        fs := fs.push s!"{whose}: scenario {id} ({r.name} / {sname}) names `{u}`, which is no message of {protoName}"
      let (verdict, report, path) := match tr.formula with
        | some f => ((decided.find? (·.1 == some f)).map (·.2)).getD (KiroView.decide protoArgs tr)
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

/-- The same sentence, case and surrounding punctuation aside (selfhost.requirements.openspec.trace). -/
def sameSentence (x y : String) : Bool :=
  let clean (t : String) := ((t.toLower.trimAscii.toString.toList.reverse.dropWhile (fun c => !c.isAlphanum)).reverse.dropWhile (fun c => !c.isAlphanum))
  clean x == clean y

/-- Each requirement these files restate as a signal claim: its sentence and the claim
(selfhost.requirements.openspec.measured). -/
def measuredIn (project : Project) (files : List String) : IO (List (String × String)) := do
  let mut out : Array (String × String) := #[]
  for f in files do
    let some (t, _) ← OpenSpecView.readText project f | continue
    let .ok (_, acc) := LeanFM.Session.Text.readText t | continue
    for (sentence, ptr) in (acc.reqMap.getD #[]).toList do
      if let .signal claim _ := ptr then out := out.push (sentence, claim)
  return out.toList

def answer (args : Json) : IO (Except String (String × Json)) := do
  -- no file: the project's own protocol, when it has one (KiroView.defaultFile)
  let (args, chosen) ← KiroView.withDefaultFile args
  match ← answerWith args with
  | .ok (t, b) => return .ok (t, if chosen then b.setObjVal! "fileChosen" (args.getObjValD "file") else b)
  | .error e => return .error e
where answerWith (args : Json) : IO (Except String (String × Json)) := do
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
  -- an area named for a protocol (of the file, or another spec file) is decided over it
  let norm (x : String) := String.ofList (x.toLower.toList.filter Char.isAlphanum)
  let perProto ← KiroView.protocolsFor r.project file ((r.main.map (·.area)).eraseDups)
  -- the main protocol's draft, built at most once for its areas, its changes and its offers
  let mainDraft := LeanFM.SessionTools.wholeDraft protoArgs
  -- the same protocol: the main one by its arguments, or by its name in the main file
  let draftFor (a : Json) (n : String) (f : String) : Option (Thunk (Except String (Json × Nat))) :=
    if a == protoArgs || (n == protoName && f == file) then some mainDraft else none
  let protocolFor (area : String) : Json × String × List String :=
    match perProto.find? (norm ·.1 == norm area) with
    | some (_, _, x) => x
    | none => (protoArgs, protoName, messages)
  -- the file an area's protocol is in, for its drawing
  let fileFor (area : String) : String := match perProto.find? (norm ·.1 == norm area) with
    | some (_, f, _) => f
    | none => file
  let allMessages := (messages ++ perProto.flatMap (·.2.2.2.2)).eraseDups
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
  -- the signal claims the files restate, each OpenSpec requirement of the same sentence measured by one
  let signals ← measuredIn r.project ((file :: perProto.map (·.2.1)).eraseDups)
  let measuredOf (reqs : List OpenSpec.Requirement) : List (String × String) :=
    reqs.filterMap fun rq => (signals.find? (sameSentence rq.name ·.1)).map fun (_, c) => (rq.name, c)
  for area in areas do
    let reqs := r.main.filter (·.area == area)
    let (aArgs, aName, aMsgs) := protocolFor area
    let (crit, byReq, fs, qs) := decideAll aArgs aName aMsgs area "" reqs (draftFor aArgs aName (fileFor area)) (measuredOf reqs)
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
    specs := specs.push (Json.mkObj [("feature", Json.str area), ("protocolName", Json.str aName), ("protocolFile", Json.str (fileFor area)),
      ("criteria", Json.arr crit.toArray), ("game", gameJ),
      ("tasks", Json.arr (tasks.toArray.map (taskJson byReq)))])
  -- traceability (selfhost.requirements.openspec.trace): each formula requirement over a protocol an
  -- area is named for is restated by a requirement of that area with the same sentence
  let named : List (String × String) := areas.filterMap fun a =>
    (perProto.find? (norm ·.1 == norm a)).map fun (n, _, _) => (n, a)
  for f in ((file :: perProto.map (·.2.1)).eraseDups) do
    let some (t, _) ← OpenSpecView.readText r.project f | continue
    let .ok (_, acc) := LeanFM.Session.Text.readText t | continue
    for (sentence, ptr) in (acc.reqMap.getD #[]).toList do
      if let .formula pn φ := ptr then
        -- a formula assuming fairness has no OpenSpec words, as an allowing entry has none
        let fair := let t := φ.trimAscii.toString; t.startsWith "(fairly " || t.startsWith "(stronglyFairly "
        if let some area := (if fair then none else named.lookup pn) then
          let theirs := (r.main.filter (·.area == area)).map (·.name)
          if !(theirs.any (sameSentence sentence ·)) then
            findings := findings.push s!"{area}: the LeanFM requirement \"{sentence}\" over {pn} ({f}) comes from no OpenSpec requirement of {area}"
  -- the reverse (selfhost.requirements.openspec.source): each declaration of a rule file names the
  -- OpenSpec requirement it comes from
  let mut sourceLines : Array String := #[]
  let reqsOf (a : String) : Option (List String) :=
    if areas.contains a then some ((r.main.filter (·.area == a)).map (·.name)) else none
  for f in ← OpenSpecView.files r.project "spec" ".lean" do
    let some (t, _) ← OpenSpecView.readText r.project f | continue
    let some (fs, line) := OpenSpecSource.judge f t reqsOf | continue
    findings := findings ++ fs.toArray
    if !line.isEmpty then sourceLines := sourceLines.push line
  let mut changeSpecs : Array Json := #[]
  for c in openChanges do
    let reqs := c.deltas.flatMap fun d => d.added ++ d.modified
    let (crit, byReq, fs, qs) := decideAll protoArgs protoName messages s!"change {c.name}" s!", so applying it would contradict {protoName}" reqs (some mainDraft)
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
  let ears := (areas.map fun area => Json.mkObj [("feature", Json.str area), ("requirementsMd", Json.str (Ears.keptEars area
      (protocolFor area).2.2 (mdOf (r.main.filter (·.area == area))) (measuredOf (r.main.filter (·.area == area)))))]) ++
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
  -- over every protocol the file holds, not only the main one: each area speaks of its own
  let unhandled := allMessages.filter fun m => !(formulas.any fun f => LeanFM.Session.Coverage.named f m)
  -- each one with what its protocol lets follow it, and the EARS that protocol proves, to accept or correct
  -- the protocol each message is in: the main one, else the first area's protocol that has it
  let sourceOf (m : String) : Option String :=
    if messages.contains m then some protoName else (perProto.find? (·.2.2.2.2.contains m)).map (·.2.2.2.1)
  let argsOf (n : String) : Option Json :=
    if n == protoName then some protoArgs else (perProto.find? (·.2.2.2.1 == n)).map (·.2.2.1)
  -- one protocol's messages answered together: its state graph and its offers' formulas once
  let lines : List (String × String) := (unhandled.filterMap sourceOf).eraseDups.flatMap fun n =>
    match argsOf n with
    | none => []
    | some a => match LeanFM.SessionTools.parseProtocol a with
    | .error _ => []
    | .ok p => (LeanFM.SessionTools.offersOf p (unhandled.filter (sourceOf · == some n)) (draftFor a n (if n == protoName then file else ((perProto.find? (·.2.2.2.1 == n)).map (·.2.1)).getD ""))).map fun (m, follows, offer) =>
      let w := LeanFM.SessionTools.followsText follows
      (m, s!"`{m}`{if w.isEmpty then "" else " " ++ w}" ++
        (match offer with
         | some (sentence, f) => s!" Offered, proved over {p.name}: {sentence} {f}"
         | none => ""))
  let agendaLine (m : String) : String := (lines.lookup m).getD s!"`{m}`"
  let reading := s!"{parts.headD ""}; over {protoName}: {allCrit.length} scenario{if allCrit.length == 1 then "" else "s"}, {proved} proved; {allFindings.length} finding{if allFindings.length == 1 then "" else "s"}" ++
    String.join ((parts.drop 2).map ("; " ++ ·)) ++ String.join (sourceLines.toList.map ("; " ++ ·)) ++
    (if unhandled.isEmpty then "" else s!"; possible, named by no scenario: {", ".intercalate unhandled}")
  let lines := (specs ++ changeSpecs).toList.flatMap fun s => ((((s.getObjValD "criteria").getArr?).toOption.getD #[]).toList.map fun c =>
    s!"{get s "feature"} {get c "id"} ({get c "title"}; {get c "pattern"}): {get c "verdict"}" ++
      (match c.getObjValD "formula" with
       | .str f => s!" {f}" ++ (if get c "verdict" == "proved" then "" else s!"; {get c "report"}")
       | _ => s!", {get c "report"}"))
  let body := ((((((body.setObjVal! "verdict" (Json.str (if allFindings.isEmpty then "consistent" else "findings"))).setObjVal! "reading" (Json.str reading)).setObjVal!
    "findings" (toJson allFindings)).setObjVal! "file" (Json.str file)).setObjVal! "protocol" (Json.str protoName)).setObjVal!
    "specs" (Json.arr specs)).setObjVal! "changeSpecs" (Json.arr changeSpecs) |>.setObjVal! "unhandled" (toJson unhandled) |>.setObjVal! "ears" (Json.arr ears.toArray)
    |>.setObjVal! "questions" (toJson questions.toList) |>.setObjVal! "sources" (toJson sourceLines.toList)
    |>.setObjVal! "agenda" (Json.str (OpenSpec.agendaMd r.project.name questions.toList
      (specs.toList.flatMap fun sp => ((((sp.getObjValD "criteria").getArr?).toOption.getD #[]).toList.filterMap fun c =>
        if get c "verdict" == "sorry" && ((get c "report").splitOn "names no message of the protocol").length == 1
        then some s!"{get sp "feature"} {get c "id"} ({get c "title"}): {get c "report"}" else none))
      (unhandled.map agendaLine))) |>.setObjVal! "terms" (Json.mkObj (terms.map fun (ph, m) => (ph, Json.str m)))
  let lines := lines ++ KiroView.gameLines (specs ++ changeSpecs).toList
  return .ok (reading ++ "\n" ++ "\n".intercalate lines ++
    (if allFindings.isEmpty then "" else "\n" ++ "\n".intercalate (allFindings.map ("- " ++ ·))), body)

end LeanFM.OpenSpecDecide
