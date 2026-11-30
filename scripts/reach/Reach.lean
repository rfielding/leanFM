import Lean
open Lean

/-! Which declarations written in this repository are reached from a root. Usage:
  lake env lean --run scripts/reach/Reach.lean OUT.json ROOTMODULE tokens.txt (ROOTMODULE "keep": the tests and the library files run as scripts; "-": none)
Loads LeanFM and ROOTMODULE (one program's root; each defines `main`, so one per run), then walks
`getUsedConstants` (plus `implemented_by`) from the roots: everything in ROOTMODULE, every theorem of a
*Proofs module, every constant whose name a token of tokens.txt ends with (the names scripts and
proofs.json mention), and everything the parser reaches without a reference (syntax, macros, elaborators,
unexpanders, delaborators). Writes the user-written declarations of this repository (those with a source
range) and whether each is reached. -/

def ours (m : Name) : Bool :=
  let s := m.toString
  s.startsWith "LeanFM" || !s.contains '.'

def viaParser (ci : ConstantInfo) : Bool :=
  match ci.type.getAppFn.constName? with
  | some n => [``Lean.Macro, ``Lean.Elab.Command.CommandElab, ``Lean.Elab.Term.TermElab, ``Lean.ParserDescr,
      ``Lean.TrailingParserDescr, ``Lean.Parser.Parser, ``Lean.Parser.TrailingParser, ``Lean.PrettyPrinter.Unexpander,
      ``Lean.PrettyPrinter.Delaborator.Delab, ``Lean.Elab.Tactic.Tactic].contains n
  | none => false

def suffixes (n : Name) : List String :=
  let parts := n.components.map toString
  (List.range parts.length).map fun i => ".".intercalate (parts.drop i)

unsafe def main (args : List String) : IO Unit := do
  let [out, rootMod, tokFile] := args | throw (IO.userError "usage: OUT.json ROOTMODULE tokens.txt")
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let tokens : Std.HashSet String := ((← IO.FS.readFile tokFile).splitOn "\n").foldl (·.insert ·) {}
  let mods := #[{ module := `LeanFM : Import }] ++ (if rootMod == "-" || rootMod == "keep" then #[] else #[{ module := rootMod.toName : Import }])
  let env ← importModules mods {} (trustLevel := 1024) (loadExts := true)
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let mut roots : Array Name := #[]
  for (c, ci) in env.constants.toList do
    let some m := modOf c | continue
    if !ours m then continue
    let ms := m.toString
    let inRoot := (rootMod != "-" && m == rootMod.toName) ||
      (rootMod == "keep" && (ms.endsWith "Tests" || ms.endsWith "Test" || ms == "LeanFM.RequirementsCheck" || ms == "LeanFM.ChatUI.Validate" || ms == "LeanFM.MCPTests" || ms == "LeanFM.LogicTests"))
    let proof := (m.toString.endsWith "Proofs") && (match ci with | .thmInfo _ => true | _ => false)
    let named := (suffixes c).any tokens.contains
    if inRoot || proof || named || viaParser ci then roots := roots.push c
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet.toList do
      if !seen.contains d then stack := stack.push d
    if let some impl := Compiler.getImplementedBy? env c then stack := stack.push impl
    -- a partial definition's body is its `_unsafe_rec` companion; the opaque constant has none
    let rec_ := Name.str c "_unsafe_rec"
    if env.contains rec_ then stack := stack.push rec_
    -- an inductive's constructors and a structure's fields come with it
    if let .inductInfo ii := ci then
      for k in ii.ctors do stack := stack.push k
  let mut rows : Array Json := #[]
  for (c, ci) in env.constants.toList do
    let some m := modOf c | continue
    if !ours m || c.isInternal then continue
    -- a theorem is a proved fact, not code to delete; a derived instance goes with its deriving clause
    if (match ci with | .thmInfo _ => true | _ => false) then continue
    if c.components.any (fun p => p.toString.startsWith "inst") then continue
    -- the pretty printer's formatter and parenthesizer, which a syntax declaration generates
    if c.toString.endsWith "formatter" || c.toString.endsWith "parenthesizer" then continue
    let some r := declRangeExt.find? env c | continue
    rows := rows.push (Json.mkObj [("name", Json.str c.toString), ("module", Json.str m.toString),
      ("start", toJson r.range.pos.line), ("end", toJson r.range.endPos.line), ("reached", Json.bool (seen.contains c || seen.contains (Name.str c "_unsafe_rec")))])
  IO.FS.writeFile out (Json.arr rows).compress
  IO.println s!"{rootMod}: {rows.size} declarations, {(rows.filter (·.getObjValD "reached" == Json.bool true)).size} reached"
