import LeanFM.OpenSpec
import LeanFM.ProjectView

/-! # openspec_check: an OpenSpec directory, read inside a project root and checked
(clause selfhost.requirements.openspec)

Reads `<dir>/specs/<area>/spec.md` and `<dir>/changes/<name>/` (tasks.md and specs/<area>/spec.md),
with `<dir>/changes/archive/<name>/` as archived changes, every path through ProjectView.inside, at
most `maxFileBytes` a file and `maxFiles` files. A ticked task's requirement is looked up among the
project's LeanFM requirements by sentence or short name, and its standing is the one the requirements
table gives. Read-only: nothing is created, moved or archived. -/

namespace LeanFM.OpenSpecView
open Lean LeanFM.ProjectView LeanFM.OpenSpec

def maxFileBytes : Nat := 2 * 1024 * 1024
def maxFiles : Nat := 512

/-- A relative directory a client may name: no absolute part, no `..`, no empty part, no backslash. -/
def safeDir (d : String) : Bool :=
  let parts := d.splitOn "/"
  !d.isEmpty && !d.startsWith "/" && !parts.contains ".." && !parts.contains "" && !d.contains '\\'

/-- The names of the subdirectories of a directory inside the root, sorted; none when it is not there. -/
def subdirs (p : Project) (rel : String) : IO (List String) := do
  let some path ← inside p rel | return []
  if !(← path.isDir) then return []
  let entries ← path.readDir
  let mut out : Array String := #[]
  for e in entries do
    if ← e.path.isDir then out := out.push e.fileName
  return (out.qsort (· < ·)).toList

/-- The files of a directory inside the root whose names end in `suffix`, as paths relative to the
root, sorted; none when it is not there. -/
def files (p : Project) (rel suffix : String) : IO (List String) := do
  let some path ← inside p rel | return []
  if !(← path.isDir) then return []
  let mut out : Array String := #[]
  for e in ← path.readDir do
    if e.fileName.endsWith suffix && !(← e.path.isDir) then out := out.push s!"{rel}/{e.fileName}"
  return (out.qsort (· < ·)).toList

/-- A file's text, read inside the root and bounded; none when it is not there. -/
def readText (p : Project) (rel : String) : IO (Option (String × Bool)) := do
  let some path ← inside p rel | return none
  if !(← path.pathExists) || (← path.isDir) then return none
  let (bytes, over) ← headBytes path maxFileBytes
  return some ((decodeLossy bytes).replace "\r\n" "\n", over)

/-- The requirements' standings by sentence and short name, as the requirements table gives them. -/
def standings (p : Project) : IO (List (String × String)) := do
  let (listed, _) ← protocolFiles p
  let protocols := specProtocols p listed
  let (files, errs) ← readMapFiles p protocols
  let reqs ← (requirementRows p files errs (withClauses := false)).mapM (checkRow p protocols files)
  let ev ← (implementationRows files).mapM (checkRow p protocols files)
  let g (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
  return reqs.toList.flatMap fun r =>
    let t := tableRow r ev
    [(g t "id", g t "standing")] ++ (if g t "short" == "" then [] else [(g t "short", g t "standing")])

/-- An OpenSpec directory read: the project, the directory, the main requirements, the changes, the
files read and the paths cut short at the bounds. -/
structure Read where
  project : Project
  dir : String
  /-- the .spectra.yaml whose spec_dir gave dir, when one did -/
  dirFrom : Option String := none
  main : List Requirement
  changes : List Change
  read : Nat
  cut : Array String

/-- The spec_dir a .spectra.yaml names: its top-level `spec_dir:` line, quotes and a trailing comment
dropped; none when it has none. -/
def spectraSpecDir (yaml : String) : Option String :=
  (yaml.splitOn "\n").findSome? fun line =>
    if line.startsWith "spec_dir:" then
      let v := ((line.drop "spec_dir:".length).toString.splitOn " #").headD ""
      let v := (v.trimAscii.toString.replace "\"" "").replace "'" ""
      if v.isEmpty then none else some v
    else none

def gather (args : Json) : IO (Except String Read) := do
  let ps ← projects
  let name := (args.getObjValAs? String "project").toOption.getD "LeanFM"
  let some p := ps.find? (·.name == name)
    | return .error s!"project must be one of {", ".intercalate (ps.toList.map (·.name))}"
  -- a Spectra project names its spec directory in .spectra.yaml (selfhost.requirements.openspec.spectra):
  -- the root's when no dir is given, or the one in the directory dir names
  let given := (args.getObjValAs? String "dir").toOption
  if let some d := given then
    if !safeDir d then return .error s!"dir {d}: a directory is a relative path inside the project root"
  let yamlAt := match given with | some d => s!"{d}/.spectra.yaml" | none => ".spectra.yaml"
  let specDir ← match ← readText p yamlAt with
    | some (t, _) => pure (spectraSpecDir t)
    | none => pure none
  let (dir, dirFrom) := match given, specDir with
    | some d, some sd => (s!"{d}/{sd}", some yamlAt)
    | some d, none => (d, none)
    | none, some sd => (sd, some yamlAt)
    | none, none => ("openspec", none)
  if let some sd := specDir then
    if !safeDir sd then return .error s!"{yamlAt}: spec_dir {sd} is not a relative path inside the project root"
  if !safeDir dir then return .error s!"dir {dir}: a directory is a relative path inside the project root"
  if (← inside p dir).isNone then return .error s!"dir {dir}: no such directory inside {p.name}'s root"
  let mut read := 0
  let mut cut : Array String := #[]
  let mut main : List Requirement := []
  for area in ← subdirs p s!"{dir}/specs" do
    if read ≥ maxFiles then cut := cut.push s!"{dir}/specs/{area}"; continue
    if let some (t, over) ← readText p s!"{dir}/specs/{area}/spec.md" then
      read := read + 1
      if over then cut := cut.push s!"{dir}/specs/{area}/spec.md"
      main := main ++ requirementsOf area t
  let readChange (base cname : String) (archived : Bool) : IO (Change × Nat × List String) := do
    let mut n := 0
    let mut cuts : List String := []
    let mut deltas : List Delta := []
    for area in ← subdirs p s!"{base}/{cname}/specs" do
      if let some (t, over) ← readText p s!"{base}/{cname}/specs/{area}/spec.md" then
        n := n + 1
        if over then cuts := cuts ++ [s!"{base}/{cname}/specs/{area}/spec.md"]
        deltas := deltas ++ [deltaOf area t]
    let tasks ← match ← readText p s!"{base}/{cname}/tasks.md" with
      | some (t, _) => do n := n + 1; pure (tasksOf t)
      | none => pure []
    return ({ name := cname, deltas, tasks, archived }, n, cuts)
  let mut changes : List Change := []
  for cname in (← subdirs p s!"{dir}/changes").filter (· != "archive") do
    if read ≥ maxFiles then cut := cut.push s!"{dir}/changes/{cname}"; continue
    let (c, n, cuts) ← readChange s!"{dir}/changes" cname false
    read := read + n; cut := cut ++ cuts.toArray; changes := changes ++ [c]
  for cname in ← subdirs p s!"{dir}/changes/archive" do
    if read ≥ maxFiles then cut := cut.push s!"{dir}/changes/archive/{cname}"; continue
    let (c, n, cuts) ← readChange s!"{dir}/changes/archive" cname true
    read := read + n; cut := cut ++ cuts.toArray; changes := changes ++ [c]
  return .ok { project := p, dir, dirFrom, main, changes, read, cut }

def answer (args : Json) : IO (Except String (String × Json)) := do
  let r ← match ← gather args with
    | .ok r => pure r
    | .error e => return .error e
  let (p, dir, main, changes, read, cut) := (r.project, r.dir, r.main, r.changes, r.read, r.cut)
  -- the standings are read only for a ticked task that names a requirement: checking every requirement
  -- of the project is the costly part, and most calls have no such task
  let needs := changes.any fun c => !c.archived && c.tasks.any fun t => t.done && !(quotedNames t.text).isEmpty
  let st ← if needs then standings p else pure []
  let fs := findings main changes (fun n => st.lookup n)
  let openN := (changes.filter (!·.archived)).length
  let fromText := match r.dirFrom with | some y => s!" (from {y})" | none => ""
  let reading := s!"{p.name} {dir}{fromText}: {main.length} requirement{if main.length == 1 then "" else "s"}, {openN} open change{if openN == 1 then "" else "s"}" ++
    s!" ({changes.length - openN} archived); {fs.length} finding{if fs.length == 1 then "" else "s"}" ++
    (if cut.isEmpty then "" else s!"; cut short at the bounds: {", ".intercalate cut.toList}")
  let body := Json.mkObj [("tool", "openspec_check"), ("project", Json.str p.name), ("dir", Json.str dir),
    ("dirFrom", match r.dirFrom with | some y => Json.str y | none => Json.null),
    ("verdict", Json.str (if fs.isEmpty then "consistent" else "findings")), ("reading", Json.str reading),
    ("findings", toJson fs), ("requirements", Json.arr (main.toArray.map requirementJson)),
    ("changes", Json.arr (changes.toArray.map changeJson)), ("filesRead", toJson read), ("cut", toJson cut.toList)]
  return .ok (reading ++ (if fs.isEmpty then "" else "\n" ++ "\n".intercalate (fs.map ("- " ++ ·))), body)

end LeanFM.OpenSpecView
