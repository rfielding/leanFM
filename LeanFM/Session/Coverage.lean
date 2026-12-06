import LeanFM.Session.Text

/-! Possible should mean handled (clause selfhost.requirements.handled, decision
requirements-handled): for each protocol a requirement's formula speaks of, the messages and events
it allows that no requirement of its file names with (on Label). Pure; the requirements gate reports
the answer as warnings. -/

namespace LeanFM.Session.Coverage

/-- One protocol's coverage: its labels in order, the ones some formula names, and the rest. -/
structure Row where
  name : String
  labels : List String
  named : List String
  unnamed : List String
  deriving Repr, BEq

/-- `sx` with every run of whitespace one space and none inside a parenthesis's edge, so
(on  Load ) reads as (on Load). -/
def squeeze (sx : String) : String :=
  let spaced := String.ofList (sx.toList.map fun c => if c.isWhitespace then ' ' else c)
  let words := (spaced.splitOn " ").filter (· != "")
  ((" ".intercalate words).replace "( " "(").replace " )" ")"

/-- Whether the s-expression `sx` has the atom (on l), as a whole token: (on Load) is not named by
(on LoadDone), and spacing does not matter. -/
def named (sx l : String) : Bool :=
  ((squeeze sx).splitOn s!"(on {l})").length > 1

/-- The coverage of each protocol of `text` that a formula entry of its requirements map names; a
protocol named only by protocol entries (conformance) is left out. -/
def ofText (text : String) : Except String (List Row) := do
  let (defs, acc) ← Text.readMaps text
  let entries := (acc.reqMap.getD #[]).toList
  let formulas := entries.filterMap fun (_, ptr) => match ptr with
    | .formula name sx | .allowing name sx _ _ => some (name, sx)
    | _ => none
  -- a grammar the protocol follows says what each of its messages may be followed by, so its labels
  -- are named too (selfhost.session.api-grammar)
  let grammarLabels (n : String) : List String := entries.flatMap fun (_, ptr) => match ptr with
    | .follows name api _ => if name != n then [] else
        ((defs.filter (·.name == api)).getLast?.map fun d => Text.labelsOf d.body).getD []
    | _ => []
  -- the newest definition of each name, in the file's order
  let names := (defs.map (·.name)).eraseDups
  return names.filterMap fun n =>
    let mine := formulas.filter (·.1 == n)
    let fromGrammar := grammarLabels n
    if mine.isEmpty && fromGrammar.isEmpty then none else
    match (defs.filter (·.name == n)).getLast? with
    | none => none
    | some d =>
      let labels := (Text.labelsOf d.body).eraseDups
      let hit := labels.filter fun l => fromGrammar.contains l || mine.any fun (_, sx) => named sx l
      some { name := n, labels, named := hit, unnamed := labels.filter (!hit.contains ·) }

end LeanFM.Session.Coverage
