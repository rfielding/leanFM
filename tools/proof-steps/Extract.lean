import Lean

/-! # The proof view's extractor (clause selfhost.mcp.proof-view, decision proof-view)

Elaborates one Lean file with Lean's own frontend and prints, as JSON on standard output, every
tactic a person wrote in it with the goals Lean recorded before and after it, grouped by the
declaration it belongs to. Nothing is reconstructed: the goals are `ppGoal` of the info tree's
`goalsBefore` under `mctxBefore` and `goalsAfter` under `mctxAfter`.

It is not part of the LeanFM library: it is run with the target project's own toolchain, from that
project's root (`lake env lean --run Extract.lean FILE`, which `make proof-steps` does, memory
capped), so a project's Lean code is executed only there and never inside LeanFM's server. It uses
only APIs that Lean v4.27 and the checkout's toolchain share.

A step is a tactic that is an element of a tactic sequence in the source (`tac1; tac2` or one per
line): the expansions Lean adds (the `rfl` that closes `rw [...]`, a macro's inner tactics) are
not steps, since they are not elements of any written sequence. -/

open Lean Elab Meta

/-- FNV-1a, 64 bits, over the file's bytes: what the server compares to say a cache is stale. -/
def fnv1a64 (bs : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for b in bs do
    h := (h ^^^ b.toUInt64) * 1099511628211
  return h

def hex64 (x : UInt64) : String :=
  let s := (Nat.toDigits 16 x.toNat).foldl String.push ""
  "".pushn '0' (16 - s.length) ++ s

/-- The sequence kinds whose elements are the written steps. -/
def seqKinds : List Name :=
  [``Lean.Parser.Tactic.tacticSeq1Indented, ``Lean.Parser.Tactic.tacticSeqBracketed]

/-- The canonical range of a syntax, when it has one. -/
def range? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) :=
  match stx.getPos? (canonicalOnly := true), stx.getTailPos? (canonicalOnly := true) with
  | some p, some q => some (p, q)
  | _, _ => none

/-- The leading keyword of a step (`rw`, `simp`, `·`), its first atom. -/
partial def headAtom : Syntax → Option String
  | .atom _ v => some v
  | .node _ _ args => args.findSome? headAtom
  | _ => none

structure Step where
  decl : Name
  line : Nat
  endLine : Nat
  range : String.Pos.Raw × String.Pos.Raw
  tactic : String
  kind : String
  head : String
  before : Array String
  after : Array String

structure St where
  /-- ranges of the elements of every written tactic sequence seen so far -/
  steps : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  /-- ranges already recorded -/
  seen : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  out : Array Step := #[]
  /-- each declaration's statement: the goals before its first tactic block, and that block's line -/
  statements : Array (Name × Nat × Array String) := #[]

partial def walk (input : String) (fm : FileMap) (ctx? : Option ContextInfo) (t : InfoTree)
    (st : IO.Ref St) : IO Unit := do
  match t with
  | .context pc t => walk input fm (pc.mergeIntoOuter? ctx?) t st
  | .node info cs =>
    if let (some ctx, .ofTacticInfo ti) := (ctx?, info) then
      let stx := ti.stx
      let decl := ctx.parentDecl?.getD .anonymous
      let pp (mctx : MetavarContext) (gs : List MVarId) : IO (Array String) :=
        ({ ctx with mctx }).runMetaM {} (gs.toArray.mapM fun g => do return toString (← ppGoal g))
      -- a declaration's first tactic block gives its statement
      if (stx.getKind == ``Lean.Parser.Term.byTactic || seqKinds.contains stx.getKind) &&
          !((← st.get).statements.any (·.1 == decl)) then
        if let some (p, _) := range? stx then
          let before ← pp ti.mctxBefore ti.goalsBefore
          st.modify fun s => { s with statements := s.statements.push (decl, (fm.toPosition p).line, before) }
      -- a written sequence: its elements are the steps
      if seqKinds.contains stx.getKind then
        let elems := stx[0].getSepArgs
        st.modify fun s => { s with steps := s.steps ++ elems.filterMap range? }
      if let some r := range? stx then
        let s ← st.get
        -- a sequence of one element has that element's range: the element is the step, not the sequence
        if s.steps.contains r && !s.seen.contains r && !seqKinds.contains stx.getKind &&
            stx.getKind != ``Lean.Parser.Tactic.tacticSeq then
          let before ← pp ti.mctxBefore ti.goalsBefore
          let after ← pp ti.mctxAfter ti.goalsAfter
          let step : Step := {
            decl, range := r, line := (fm.toPosition r.1).line, endLine := (fm.toPosition r.2).line
            tactic := String.Pos.Raw.extract input r.1 r.2, kind := stx.getKind.toString
            head := (headAtom stx).getD "", before, after }
          st.modify fun s => { s with seen := s.seen.push r, out := s.out.push step }
    for c in cs do walk input fm ctx? c st
  | .hole _ => pure ()

/-- A step and how deeply it is nested in other steps (the `simp` of `have h : t := by simp` is 1). -/
def stepJson (s : Step) (depth : Nat) : Json :=
  Json.mkObj [("line", s.line), ("endLine", s.endLine), ("depth", depth), ("tactic", s.tactic),
    ("kind", s.kind), ("head", s.head), ("before", toJson s.before), ("after", toJson s.after)]

/-- The steps of `steps` whose range strictly contains `x`'s. -/
def depthOf (steps : Array Step) (x : Step) : Nat :=
  (steps.filter fun y => y.range != x.range && y.range.1 ≤ x.range.1 && x.range.2 ≤ y.range.2).size

/-- The most messages kept, so a file full of errors still gives a bounded answer. -/
def maxMessages : Nat := 200

unsafe def main (args : List String) : IO UInt32 := do
  let some file := args.head? | IO.eprintln "usage: lake env lean --run Extract.lean FILE.lean"; return 2
  unless file.endsWith ".lean" do IO.eprintln s!"{file}: not a .lean file"; return 2
  let bytes ← IO.FS.readBinFile file
  let some input := String.fromUTF8? bytes | IO.eprintln s!"{file}: not UTF-8"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let cmdState := { Command.mkState env messages {} with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let mut msgs : Array Json := #[]
  for m in s.commandState.messages.toList do
    if msgs.size ≥ maxMessages then break
    let sev := match m.severity with | .error => "error" | .warning => "warning" | .information => "information"
    msgs := msgs.push (Json.mkObj [("line", m.pos.line), ("severity", sev), ("text", (← m.data.toString))])
  let st ← IO.mkRef ({} : St)
  for t in s.commandState.infoState.trees do walk input inputCtx.fileMap none t st
  let st ← st.get
  -- declarations in the order their steps appear, each with its statement and steps
  let mut names : Array Name := #[]
  for x in st.out do
    unless names.contains x.decl do names := names.push x.decl
  let decls := names.map fun n =>
    let steps : Array Step := st.out.filter (·.decl == n)
    let (line, statement) := match st.statements.find? (·.1 == n) with
      | some (_, l, g) => (l, g)
      | none => ((steps[0]?.map Step.line).getD 0, (steps[0]?.map Step.before).getD #[])
    Json.mkObj [("name", n.toString), ("line", line), ("statement", toJson statement),
      ("steps", Json.arr (steps.map fun x => stepJson x (depthOf steps x)))]
  let out := Json.mkObj [("file", file), ("toolchain", Lean.versionString),
    ("sourceHash", "fnv1a64:" ++ hex64 (fnv1a64 bytes)), ("declarations", Json.arr decls),
    ("messages", Json.arr msgs)]
  IO.println out.compress
  return 0
