import TlaExamples.All
import Lean.Data.Json

/-! `lake env lean --run Check.lean counts EXAMPLES JAR OUT [SECONDS]` runs TLC on every model and writes its counts;
`lake env lean --run Check.lean check COUNTS` runs every model with explore and compares (selfhost.logic.tla-examples). -/

open Lean TlaExamples

def key (m : Model) : String := m.dir ++ "/" ++ m.config

/-- The first number in `line` before `marker`, commas dropped. -/
def numberBefore (line marker : String) : Option Nat :=
  match line.splitOn marker with
  | pre :: _ :: _ =>
    let w := (pre.trimAscii.toString.splitOn " ").getLast?.getD ""
    (w.replace "," "").toNat?
  | _ => none

/-- TLC's outcome from its output: success, a property's name, deadlock, temporal, or none. -/
def outcomeOf (out : String) : Option String := Id.run do
  for l in out.splitOn "\n" do
    if (l.splitOn "No error has been found").length > 1 then return some "success"
    if l.startsWith "Error: Deadlock reached" then return some "deadlock"
    if l.startsWith "Error: Temporal properties were violated" then return some "temporal"
    if l.startsWith "Error: Invariant " then
      return some (((l.drop 17).toString.splitOn " ").headD "")
    if l.startsWith "Error: Action property " then
      return some (((l.drop 23).toString.splitOn " ").headD "")
  return none

def firstError (out : String) : String :=
  ((out.splitOn "\n").find? (·.startsWith "Error:")).getD "TLC gave no result"

def tlcRun (examples jar : String) (secs : Nat) (m : Model) : IO Json := do
  let specDir := examples ++ "/specifications/" ++ m.dir
  let metaDir := s!"{examples}/../tlc-states/{m.dir}/{m.config}"
  IO.FS.createDirAll metaDir
  let t0 ← IO.monoMsNow
  let tlcArgs := #[toString secs, "java", "-XX:+UseParallelGC", "-Xmx4g", "-cp", jar, "tlc2.TLC",
      "-workers", "1", "-metadir", metaDir, "-config", m.config, m.module]
  let spawn : IO.Process.SpawnArgs := { cmd := "timeout", args := tlcArgs, cwd := some specDir }
  let o ← IO.Process.output spawn
  let secsTaken := ((← IO.monoMsNow) - t0) / 1000
  let out := o.stdout ++ o.stderr
  let distinct := (out.splitOn "\n").findSome? (numberBefore · " distinct states found")
  let base := [("dir", Json.str m.dir), ("module", Json.str m.module), ("config", Json.str m.config),
    ("manifest", match m.manifest with | some n => Json.num n | none => Json.null),
    ("seconds", Json.num secsTaken)]
  if o.exitCode == 124 then
    return Json.mkObj (base ++ [("outcome", Json.null), ("reason", Json.str s!"TLC ran past {secs} s")])
  match outcomeOf out with
  | some oc =>
    return Json.mkObj (base ++ [("outcome", Json.str oc),
      ("distinct", match distinct with | some n => Json.num n | none => Json.null)])
  | none => return Json.mkObj (base ++ [("outcome", Json.null), ("reason", Json.str (firstError out))])

def counts (examples jar out : String) (secs : Nat) : IO UInt32 := do
  let mut rows : Array Json := #[]
  for m in models do
    IO.println s!"TLC {key m}"
    rows := rows.push (← tlcRun examples jar secs m)
  let dirs ← (← System.FilePath.readDir (examples ++ "/specifications")).filterMapM fun e => do
    return if (← e.path.isDir) then some e.fileName else none
  let commit ← IO.Process.output { cmd := "git", args := #["-C", examples, "rev-parse", "HEAD"] }
  let j := Json.mkObj [("source", Json.str "https://github.com/tlaplus/Examples"),
    ("commit", Json.str commit.stdout.trimAscii.toString),
    ("dirs", Json.arr ((dirs.qsort (· < ·)).map Json.str)), ("models", Json.arr rows)]
  IO.FS.writeFile out (j.pretty ++ "\n")
  return 0

def str (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def nat (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

/-- One model against TLC's counts: "match", "MISMATCH: ..." or "not compared: ...". -/
def judge (m : Model) (row : Option Json) : String := Id.run do
  let some row := row | return "not compared: no TLC row (run make tla-counts)"
  let r := m.run ()
  if r.limited then return s!"MISMATCH: explore stopped at its limit after {r.states} states"
  match str row "outcome" with
  | none =>
    match m.manifest with
    | some n => return if r.violation.isNone && r.states == n then s!"match (manifest {n}; TLC: {(str row "reason").getD ""})"
                       else s!"MISMATCH: explore {r.states} {r.violation}, manifest {n}"
    | none => return s!"not compared: {(str row "reason").getD "no TLC outcome"}; explore {r.states} states"
  | some "success" =>
    let some n := nat row "distinct" | return "not compared: TLC printed no count"
    if r.violation.isSome then return s!"MISMATCH: explore breaks {r.violation.get!}, TLC succeeds"
    if r.states != n then return s!"MISMATCH: explore {r.states} distinct states, TLC {n}"
    if let some k := m.manifest then
      if k != n then return s!"MISMATCH: TLC {n}, the manifest records {k}"
    return s!"match ({n} states)"
  | some "temporal" => return s!"not compared: TLC breaks a temporal property, which explore does not check; explore {r.states} states"
  | some p =>
    if r.violation == some p then return s!"match (breaks {p})"
    else return s!"MISMATCH: TLC breaks {p}, explore {r.violation.getD "breaks nothing"} after {r.states} states"

def check (path : String) : IO UInt32 := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rows := (j.getObjValAs? (Array Json) "models").toOption.getD #[]
  let dirs := (j.getObjValAs? (Array String) "dirs").toOption.getD #[]
  let mut bad := 0
  let mut matched := 0
  for m in models do
    let row := rows.find? fun r => str r "dir" == some m.dir && str r "config" == some m.config
    let v := judge m row
    if v.startsWith "MISMATCH" then bad := bad + 1
    if v.startsWith "match" then matched := matched + 1
    IO.println s!"{key m}: {v}{if m.note.isEmpty then "" else s!" [{m.note}]"}"
  for s in skipped do
    IO.println s!"{s.dir}: not transliterated: {s.reason}"
  let covered := models.map (·.dir) ++ skipped.map (·.dir)
  for d in dirs do
    unless covered.contains d do
      IO.println s!"{d}: MISSING: neither transliterated nor listed with a reason"
      bad := bad + 1
  IO.println s!"{matched} of {models.length} models match TLC; {skipped.length} directories listed with a reason; {bad} failing"
  return if bad == 0 then 0 else 1

def main : List String → IO UInt32
  | ["counts", examples, jar, out] => counts examples jar out 120
  | ["counts", examples, jar, out, secs] => counts examples jar out (secs.toNat?.getD 120)
  | ["check", path] => check path
  | _ => do IO.eprintln "usage: lake env lean --run Check.lean counts EXAMPLES JAR OUT [SECONDS] | check COUNTS"; return 2
