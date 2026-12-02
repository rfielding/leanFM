import Lean.Data.Json

/-! The numbers of the diagrams LeanFM shows (clause selfhost.mcp.diagrams): each drawing protocol_view
or session_explore with node answers is Diagram N, the same drawing keeping its number. The registry is
the project's: kept in memory and in .cache/diagrams.jsonl under LeanFM's root (one JSON line per
diagram), read again after a restart. Text sent inline is kept only as its hash. -/

namespace LeanFM.DiagramRegistry
open Lean

/-- Where the registry is kept; tests point it elsewhere. -/
initialize registryPath : IO.Ref System.FilePath ← IO.mkRef (System.FilePath.mk ".cache" / "diagrams.jsonl")

/-- The diagrams so far, loaded from the file at first use. -/
initialize entries : IO.Ref (Option (Array Json)) ← IO.mkRef none

/-- The arguments that make a drawing what it is: its protocol (example, or project and file, or the
hash of text sent inline), its part (the path of labels down to it, which an edit that renumbers the
tree leaves alone) and its run source, nothing about how it is shown. -/
def identity (args : Json) (part : Json) : Json :=
  let keep := ["example", "project", "file", "protocolName", "source", "seed", "service", "capacity", "rate", "sessions", "measured"]
  let given := keep.filterMap fun k => match args.getObjVal? k with
    | .ok v => if v == Json.null then none else some (k, v)
    | .error _ => none
  let text := if (args.getObjVal? "file").isOk || (args.getObjVal? "example").isOk then [] else
    match args.getObjValAs? String "lean" with
    | .ok t => [("leanHash", Json.str (toString (hash t)))]
    | .error _ => []
  Json.mkObj (given ++ text ++ [("part", part)])

def load : IO (Array Json) := do
  match ← entries.get with
  | some es => return es
  | none =>
    let path ← registryPath.get
    let es ← if ← path.pathExists then do
        let lines := (← IO.FS.readFile path).splitOn "\n"
        pure (lines.filterMap (fun l => (Json.parse l).toOption)).toArray
      else pure #[]
    entries.set (some es)
    return es

/-- The number of a drawing: its own if it was drawn before, else the next, recorded with what it
needs to be found again (its part's label path, lines and text hash). -/
def number (args : Json) (drawing : Json) : IO Nat := do
  let node := (drawing.getObjValAs? Nat "node").toOption.getD 0
  let part := match drawing.getObjValD "path" with | .arr a => Json.arr a | _ => toJson node
  let id := identity args part
  let _ ← load
  -- found or added in one step, so two requests at once never take one number
  let (n, fresh) ← entries.modifyGet fun es? =>
    let es := es?.getD #[]
    match es.find? (fun e => e.getObjValD "args" == id) with
    | some e => (((e.getObjValAs? Nat "n").toOption.getD 0, none), some es)
    | none =>
      let n := es.size + 1
      let e := Json.mkObj
        [ ("n", toJson n), ("args", id), ("node", toJson node), ("label", drawing.getObjValD "label")
        , ("path", drawing.getObjValD "path"), ("first", drawing.getObjValD "first"), ("last", drawing.getObjValD "last")
        , ("textHash", drawing.getObjValD "textHash") ]
      ((n, some e), some (es.push e))
  let some e := fresh | return n
  let path ← registryPath.get
  if let some dir := path.parent then IO.FS.createDirAll dir
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn e.compress
  h.flush
  return n

def lookup (n : Nat) : IO (Option Json) := do
  return (← load).find? fun e => (e.getObjValAs? Nat "n").toOption == some n

def count : IO Nat := return (← load).size

end LeanFM.DiagramRegistry
