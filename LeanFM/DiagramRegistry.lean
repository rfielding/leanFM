import Lean.Data.Json

/-! The numbers of the diagrams LeanFM shows (clause selfhost.mcp.diagrams): each drawing protocol_view
or session_explore with node answers is Diagram N, the same drawing keeping its number. The registry is
the project's: kept in .cache/diagrams.jsonl under LeanFM's root (one JSON line per diagram), read
again on every use, and numbered under a lock, so servers of one project share it. Text sent inline is kept only as its hash. -/

namespace LeanFM.DiagramRegistry
open Lean

/-- Where the registry is kept; tests point it elsewhere. -/
initialize registryPath : IO.Ref System.FilePath ← IO.mkRef (System.FilePath.mk ".cache" / "diagrams.jsonl")

/-- The arguments that make a drawing what it is: its protocol (example, or project and file, or the
hash of text sent inline), its part (the path of labels down to it, which an edit that renumbers the
tree leaves alone), its run source and its crash view, nothing about how it is shown. -/
def identity (args : Json) (part : Json) : Json :=
  -- the crash view's drops, assumption and roles down make a drawing too (selfhost.mcp.protocol-view.crash)
  let keep := ["example", "project", "file", "protocolName", "source", "seed", "service", "capacity", "rate", "sessions", "measured",
    "allowing", "assuming", "down"]
  let given := keep.filterMap fun k => match args.getObjVal? k with
    -- no roles down, or no assumption, is the same drawing as leaving them out
    | .ok v => if v == Json.null || ((k == "down" || k == "assuming") && (v == Json.arr #[] || v == Json.str "")) then none else some (k, v)
    | .error _ => none
  let text := if (args.getObjVal? "file").isOk || (args.getObjVal? "example").isOk then [] else
    match args.getObjValAs? String "lean" with
    | .ok t => [("leanHash", Json.str (toString (hash t)))]
    | .error _ => []
  Json.mkObj (given ++ text ++ [("part", part)])

/-- The diagrams so far, read from the file each time: another server of the project may have added
some since. -/
def load : IO (Array Json) := do
  let path ← registryPath.get
  if !(← path.pathExists) then return #[]
  let lines := (← IO.FS.readFile path).splitOn "\n"
  return (lines.filterMap (fun l => (Json.parse l).toOption)).toArray

/-- The number of a drawing: its own if it was drawn before, else one more than the largest so far,
recorded with what it needs to be found again (its part's label path, lines and text hash). Taken
under an exclusive lock on the registry's lock file, from the file as it is then, so two servers of
the project, or two requests at once, never take one number. -/
def number (args : Json) (drawing : Json) : IO Nat := do
  let node := (drawing.getObjValAs? Nat "node").toOption.getD 0
  let part := match drawing.getObjValD "path" with | .arr a => Json.arr a | _ => toJson node
  let id := identity args part
  let path ← registryPath.get
  if let some dir := path.parent then IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (path.toString ++ ".lock") .append
  lock.lock (exclusive := true)
  try
    let es ← load
    match es.find? (fun e => e.getObjValD "args" == id) with
    | some e => return (e.getObjValAs? Nat "n").toOption.getD 0
    | none =>
      let n := es.foldl (fun m e => max m ((e.getObjValAs? Nat "n").toOption.getD 0)) 0 + 1
      let e := Json.mkObj
        [ ("n", toJson n), ("args", id), ("node", toJson node), ("label", drawing.getObjValD "label")
        , ("path", drawing.getObjValD "path"), ("first", drawing.getObjValD "first"), ("last", drawing.getObjValD "last")
        , ("textHash", drawing.getObjValD "textHash") ]
      let h ← IO.FS.Handle.mk path .append
      h.putStrLn e.compress
      h.flush
      return n
  finally
    lock.unlock

def lookup (n : Nat) : IO (Option Json) := do
  return (← load).find? fun e => (e.getObjValAs? Nat "n").toOption == some n

/-- Every entry numbered `n`: more than one only in a registry written before numbering was locked. -/
def all (n : Nat) : IO (Array Json) := do
  return (← load).filter fun e => (e.getObjValAs? Nat "n").toOption == some n

def count : IO Nat := return (← load).size

end LeanFM.DiagramRegistry
