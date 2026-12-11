/-! # Everything a Lean rule file states starts as OpenSpec (clause selfhost.requirements.openspec.source)

A Lean file of a project's `spec/` directory that defines an area's rules says so with a line
`OpenSpec area: A`. Each of its top-level declarations then names, in the comment directly above it,
the OpenSpec requirements it comes from: a line `OpenSpec: N1; N2`, each N a requirement of A or
`Purpose`, the vocabulary A's Purpose section defines. This module reads such a file; openspec_check
compares what it read with the OpenSpec. Instances are not asked: they only say how Lean computes
what a declaration states.
-/

namespace LeanFM.OpenSpecSource

/-- A top-level declaration of a rule file: its line (from 1), keyword, name, and the OpenSpec names
in the comment directly above it (none when it has no OpenSpec line). -/
structure Decl where
  line : Nat
  keyword : String
  name : String
  cites : Option (List String)
  deriving Repr, BEq, Inhabited

/-- The keywords of the declarations a rule file must account for. -/
def keywords : List String :=
  ["def", "theorem", "lemma", "structure", "inductive", "abbrev", "class", "opaque", "axiom"]

/-- The words that may come before a declaration's keyword. -/
def modifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "nonrec"]

/-- The area a file names in a line `OpenSpec area: A`, if it names one. -/
def areaOf (text : String) : Option String :=
  (text.splitOn "\n").findSome? fun l =>
    match l.splitOn "OpenSpec area:" with
    | _ :: rest :: _ => some (String.ofList (((rest.splitOn "-/").headD "").trimAscii.toString.toList.reverse.dropWhile (fun c => c == '.' || c == ' ')).reverse)
    | _ => none

/-- The names an `OpenSpec:` line gives, split at semicolons, the end of a doc comment left out. -/
def citesIn (l : String) : Option (List String) :=
  match l.splitOn "OpenSpec:" with
  | _ :: rest :: _ =>
    let body := (rest.splitOn "-/").headD ""
    some ((body.splitOn ";").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
  | _ => none

/-- A line with its attributes and modifiers dropped, as words. -/
def declWords (l : String) : List String :=
  let rec strip : List String → List String
    | w :: ws => if w.startsWith "@[" || modifiers.contains w then strip ws else w :: ws
    | [] => []
  strip ((l.splitOn " ").filter (!·.isEmpty))

/-- The top-level declarations of a file, each with the OpenSpec line of the comment directly above
it. A doc comment or line comments directly above attach; a blank line, a section comment or any
other line between them does not. -/
def decls (text : String) : List Decl := Id.run do
  let lines := (text.splitOn "\n").toArray
  let mut out : Array Decl := #[]
  -- the OpenSpec names of the comment just above, and whether a comment is just above
  let mut pending : Option (Option (List String)) := none
  let mut inDoc := false
  let mut inOther := false
  let mut docCites : Option (List String) := none
  for i in [0:lines.size] do
    let l := lines[i]!
    let t := l.trimAscii.toString
    if inDoc then
      if docCites.isNone then docCites := citesIn t
      if (t.splitOn "-/").length > 1 then inDoc := false; pending := some docCites
      continue
    if inOther then
      if (t.splitOn "-/").length > 1 then inOther := false
      continue
    if l.startsWith "/--" then
      docCites := citesIn t
      if (t.drop 3 |>.toString.splitOn "-/").length > 1 then pending := some docCites else inDoc := true
      continue
    if l.startsWith "/-" then
      pending := none
      if (t.drop 2 |>.toString.splitOn "-/").length ≤ 1 then inOther := true
      continue
    if l.startsWith "--" then
      let c := citesIn t
      pending := some (match pending with | some (some p) => some p | _ => c)
      continue
    if t.isEmpty then pending := none; continue
    -- a line that starts at the left edge: a declaration, or anything else
    if !(l.startsWith " ") && !(l.startsWith "\t") then
      match declWords l with
      | kw :: rest =>
        if keywords.contains kw then
          let name := (rest.headD "").takeWhile (fun c => c != ' ' && c != ':' && c != '(' && c != '{' && c != '[') |>.toString
          out := out.push { line := i + 1, keyword := kw, name, cites := pending.join }
        else pure ()
      | [] => pure ()
      pending := none
  return out.toList

-- a doc comment's OpenSpec line attaches to the declaration under it; a blank line breaks it
#guard decls "/-- A cell.\nOpenSpec: Purpose -/\ninductive Cell where\n  | a\n" ==
  [{ line := 3, keyword := "inductive", name := "Cell", cites := some ["Purpose"] }]
#guard decls "-- OpenSpec: The turn goes round; Purpose\ndef next (t : Nat) : Nat := t + 1" ==
  [{ line := 2, keyword := "def", name := "next", cites := some ["The turn goes round", "Purpose"] }]
#guard decls "/-- OpenSpec: Purpose -/\n\ndef far := 1" == [{ line := 3, keyword := "def", name := "far", cites := none }]
#guard decls "/-! OpenSpec: Purpose -/\ndef sec := 1" == [{ line := 2, keyword := "def", name := "sec", cites := none }]
-- modifiers and attributes come off; instances, variables and indented lines are not declarations
#guard decls "/-- OpenSpec: Purpose -/\n@[simp] private theorem t : True := trivial\ninstance : Inhabited Nat := ⟨0⟩\nvariable {n : Nat}\n  def inner := 1" ==
  [{ line := 2, keyword := "theorem", name := "t", cites := some ["Purpose"] }]
-- a multi-line doc comment, its OpenSpec line last
#guard (decls "/-- What placing does.\n\nOpenSpec: A group with no liberty is captured; A capture comes first -/\ndef rules := 1").map (·.cites) ==
  [some ["A group with no liberty is captured", "A capture comes first"]]
#guard areaOf "/-!\n# Board\nOpenSpec area: play-move-p\n-/" == some "play-move-p"
#guard areaOf "def x := 1" == none
#guard areaOf "the board's.\n\nOpenSpec area: play-move-p -/" == some "play-move-p"

/-- Two requirement sentences are one when they differ only in case and in punctuation at the ends. -/
def sameSentence (x y : String) : Bool :=
  let clean (t : String) := ((t.toLower.trimAscii.toString.toList.reverse.dropWhile (fun c => !c.isAlphanum)).reverse.dropWhile (fun c => !c.isAlphanum))
  clean x == clean y

/-- One rule file against the OpenSpec: `reqsOf A` is area A's requirement names, none when the
OpenSpec has no area A. The findings, and the line the answer gives for the file; nothing when the
file names no area. -/
def judge (file text : String) (reqsOf : String → Option (List String)) : Option (List String × String) := do
  let area ← areaOf text
  let some theirs := reqsOf area | return ([s!"{file}: OpenSpec area {area} is no area of this OpenSpec"], "")
  let ds := decls text
  let mut findings : Array String := #[]
  let mut named : List String := []
  for d in ds do
    match d.cites with
    | none => findings := findings.push s!"{file}:{d.line}: {d.keyword} {d.name} names no OpenSpec requirement of {area} it comes from"
    | some ns =>
      for n in ns do
        if !sameSentence n "Purpose" then
          match theirs.find? (sameSentence n ·) with
          | some m => named := m :: named
          | none => findings := findings.push s!"{file}:{d.line}: {d.keyword} {d.name} names \"{n}\", which is no requirement of {area}"
  let unnamed := theirs.filter (!named.contains ·)
  return (findings.toList, s!"{file}: {ds.length} declarations, each checked against the OpenSpec of {area}" ++
    (if unnamed.isEmpty then "" else s!"; named by no declaration: {"; ".intercalate unnamed}"))

-- a rule file against an area of two requirements
def tiny := "/-! OpenSpec area: moves -/\n/-- A move.\nOpenSpec: Purpose -/\ninductive Move where\n  | pass\n/-- OpenSpec: Turns go round. -/\ndef next (t : Nat) := t + 1"
def tinyReqs (a : String) : Option (List String) := if a == "moves" then some ["Turns go round", "Moves are answered"] else none
#guard judge "spec/T.lean" tiny tinyReqs == some ([], "spec/T.lean: 2 declarations, each checked against the OpenSpec of moves; named by no declaration: Moves are answered")
#guard (judge "spec/T.lean" (tiny.replace "/-- OpenSpec: Turns go round. -/\n" "") tinyReqs).map (·.1) ==
  some ["spec/T.lean:6: def next names no OpenSpec requirement of moves it comes from"]
#guard (judge "spec/T.lean" (tiny.replace "Turns go round." "Turns go backwards") tinyReqs).map (·.1) ==
  some ["spec/T.lean:7: def next names \"Turns go backwards\", which is no requirement of moves"]
#guard (judge "spec/T.lean" (tiny.replace "area: moves" "area: jumps") tinyReqs).map (·.1) == some ["spec/T.lean: OpenSpec area jumps is no area of this OpenSpec"]
#guard judge "spec/T.lean" "def x := 1" tinyReqs == none

end LeanFM.OpenSpecSource
