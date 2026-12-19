import Lean
import LeanFM.ProjectView

/-! The proof view (clause selfhost.mcp.proof-view, decision proof-view): a Lean proof drawn tactic
by tactic, from the goals Lean recorded. One static HTML document, compiled in, and the read-only
tool proof_view, which reads only the steps `make proof-steps` recorded under a project's root.

Requirements this module is held to:
* positive (AG): every step answered is one the cache holds, as Lean recorded it; every answer says
  whether the cache is current, stale (the source's hash differs) or missing, and names the make
  command when it is not current.
* negative (never): elaborating, compiling or running Lean code, or starting any process; a read
  outside the project's real root (an absolute path, a `..` part, a symlink out); a file that is not
  .lean; a cache over proofCacheBytes; an answer over proofSteps or resultChars.
Tested by scripts/proof_view_check.py. Lake does not track include_str, so a change to the HTML
needs a change here too. -/

namespace LeanFM.ProofView
open Lean

def proofViewHtml : String := include_str "ProofView.html"
/-- The view's address without its version; still answered. -/
def proofViewBareUri : String := "ui://leanfm/proof-view"
/-- The view's address, versioned by a hash of its text. -/
def proofViewUri : String :=
  proofViewBareUri ++ "/" ++ String.ofList (Nat.toDigits 16 (hash proofViewHtml).toNat)

/-- The tools whose results the proof view draws. -/
def proofViewTools : List String := ["proof_view"]

def withProofView (tool : Json) : Json :=
  match tool.getObjValAs? String "name" with
  | .ok name => if proofViewTools.contains name then tool.setObjVal! "_meta" (Json.mkObj [("ui", Json.mkObj [("resourceUri", proofViewUri)])]) else tool
  | .error _ => tool

/-- FNV-1a, 64 bits, as tools/proof-steps/Extract.lean computes it over the file it elaborated. -/
def fnvStep (h : UInt64) (bs : ByteArray) : UInt64 := Id.run do
  let mut h := h
  for b in bs do
    h := (h ^^^ b.toUInt64) * 1099511628211
  return h

def fnvOffset : UInt64 := 14695981039346656037

def hex64 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- The file's hash, read a megabyte at a time. -/
def fileHash (path : System.FilePath) : IO String := do
  let h ← IO.FS.Handle.mk path .read
  let mut acc := fnvOffset
  repeat
    let chunk ← h.read 1048576
    if chunk.isEmpty then break
    acc := fnvStep acc chunk
  return "fnv1a64:" ++ hex64 acc

/-- A file argument: a relative path ending .lean with no `..` part, no empty part and no backslash. -/
def fileOk (f : String) : Bool :=
  let parts := f.splitOn "/"
  f.endsWith ".lean" && !f.startsWith "/" && !parts.contains ".." && !parts.contains "" && !f.contains '\\' && f.length ≤ 1000

/-- The nearest directory from `dir` up to `root` (real paths) holding a lakefile, as a path relative
to `root` ("" for the root itself). -/
partial def lakeRoot (root dir : String) : IO (Option String) := do
  let has (d : String) : IO Bool := do
    return (← (System.FilePath.mk d / "lakefile.toml").pathExists) || (← (System.FilePath.mk d / "lakefile.lean").pathExists)
  if dir == root then return if ← has root then some "" else none
  if !dir.startsWith (root ++ "/") then return none
  if ← has dir then return some (dir.drop (root.length + 1)).toString
  match (System.FilePath.mk dir).parent with
  | some up => lakeRoot root up.toString
  | none => return none

def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- Fit the declarations into the answer: at most `maxSteps` steps carried in order, then, while the
answer is over `room` characters, the last declaration still carrying steps leaves them out. -/
def fit (decls : Array Json) (maxSteps room : Nat) (wrap : Array Json → Json) : Array Json × Option String := Id.run do
  let leaveOut (d : Json) : Json :=
    let n := ((d.getObjValD "steps").getArr?.toOption.getD #[]).size
    ((d.setObjVal! "steps" (Json.arr #[])).setObjVal! "omitted" (Json.bool true)).setObjVal! "stepCount" (toJson n)
  let mut out : Array Json := #[]
  let mut used := 0
  let mut cut : Option String := none
  for d in decls do
    let n := ((d.getObjValD "steps").getArr?.toOption.getD #[]).size
    if used + n ≤ maxSteps then
      out := out.push (d.setObjVal! "stepCount" (toJson n)); used := used + n
    else
      out := out.push (leaveOut d)
      cut := some s!"Some declarations' steps are left out (the proofSteps limit, {maxSteps} steps): pick one to see its steps, or ask proof_view with declaration."
  let mut i := out.size
  while (wrap out).compress.length > room && i > 0 do
    i := i - 1
    if (out[i]!.getObjValD "omitted") != Json.bool true then
      out := out.set! i (leaveOut out[i]!)
      cut := some s!"Some declarations' steps are left out to keep the answer under the resultChars limit ({room} characters): pick one to see its steps, or ask proof_view with declaration."
  return (out, cut)

/-- proof_view's answer: the text a model reads and the structured content the view draws. -/
def answer (args : Json) : IO (Except Refusal (String × Json)) := do
  let projectName := (args.getObjValAs? String "project").toOption.getD "LeanFM"
  let some p := (← ProjectView.projects).find? (·.name == projectName)
    | return .error (.notListed s!"project {projectName} is not one project_view lists")
  let file := str args "file"
  if file.isEmpty then return .error "file is required: a .lean file of the project, relative to its root"
  if !fileOk file then
    return .error s!"file {file}: a .lean file named by a path relative to the project root, with no .. part"
  let some real ← ProjectView.inside p file
    | return .error (.notListed s!"file {file}: no such file inside {p.name}'s root (a path that leaves the root, through .. or a symlink, is refused)")
  let rootReal := p.real.toString
  let realStr := real.toString
  let dir := ((System.FilePath.mk realStr).parent.map (·.toString)).getD rootReal
  let some lake ← lakeRoot rootReal dir
    | return .error s!"file {file}: no Lake project (a directory with lakefile.toml or lakefile.lean) holds it inside {p.name}'s root"
  let lakeAbs := if lake.isEmpty then rootReal else rootReal ++ "/" ++ lake
  let relToLake := (realStr.drop (lakeAbs.length + 1)).toString
  let cacheRel := (if lake.isEmpty then "" else lake ++ "/") ++ ".cache/proof-steps/" ++ relToLake ++ ".json"
  let run := s!"make proof-steps FILE={realStr}"
  let base := Json.mkObj [("project", p.name), ("file", file), ("cache", cacheRel), ("run", run)]
  let some cachePath ← ProjectView.inside p cacheRel
    | let body := (base.setObjVal! "status" "missing").setObjVal! "declarations" (Json.arr #[])
      return .ok (s!"No steps are recorded for {file} in {p.name}. Run {run}, then call proof_view again.", body)
  let most := CallLimits.get args "proofCacheBytes"
  let size := (← cachePath.metadata).byteSize.toNat
  if size > most then
    return .error (.overBound s!"{cacheRel} is {size} bytes, over the proofCacheBytes limit ({most}); raise it for this call with limits {"{"}\"proofCacheBytes\": {size}}")
  let cache ← match Json.parse (← IO.FS.readFile cachePath) with
    | .ok j => pure j
    | .error e => return .error s!"{cacheRel} is not the JSON make proof-steps writes ({e}); run {run}"
  let current := str cache "sourceHash" == (← fileHash real)
  let mut decls := (cache.getObjValD "declarations").getArr?.toOption.getD #[]
  let names := decls.map (str · "name")
  if let .ok d := args.getObjValAs? String "declaration" then
    if !names.contains d then
      return .error s!"declaration {d} has no recorded steps in {file}; the declarations are {", ".intercalate names.toList}"
    decls := decls.filter (str · "name" == d)
  let msgs := (cache.getObjValD "messages").getArr?.toOption.getD #[]
  let body (ds : Array Json) : Json :=
    ((((((base.setObjVal! "status" (if current then "current" else "stale")).setObjVal! "toolchain" (cache.getObjValD "toolchain")).setObjVal!
      "generated" (cache.getObjValD "generated")).setObjVal! "sourceHash" (cache.getObjValD "sourceHash")).setObjVal!
      "declarations" (Json.arr ds)).setObjVal! "messages" (Json.arr (msgs.extract 0 50))).setObjVal! "names" (toJson names)
  let (fitted, cut) := fit decls (CallLimits.get args "proofSteps") (CallLimits.get args "resultChars" - 4000) body
  let out := match cut with | some c => (body fitted).setObjVal! "cut" (Json.str c) | none => body fitted
  let steps := fitted.foldl (fun n d => n + ((d.getObjValD "steps").getArr?.toOption.getD #[]).size) 0
  let errors := (msgs.filter (str · "severity" == "error")).size
  let head := s!"{file} in {p.name}: {fitted.size} declarations, {steps} steps shown, Lean {str cache "toolchain"}" ++
    (if errors > 0 then s!", {errors} Lean errors" else "") ++
    (if current then "." else s!". STALE: the source changed after these steps were recorded; run {run}.") ++
    (match cut with | some c => " " ++ c | none => "")
  let lines := fitted.toList.map fun d =>
    s!"{str d "name"} (line {(d.getObjValD "line").compress}): " ++
      (if (d.getObjValD "omitted") == Json.bool true then "steps left out" else
        " ; ".intercalate (((d.getObjValD "steps").getArr?.toOption.getD #[]).toList.map (str · "tactic") |>.map (fun t => (t.take 60).toString)))
  return .ok (head ++ "\n" ++ "\n".intercalate lines, out)

end LeanFM.ProofView
