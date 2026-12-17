import LeanFM.Inductive

/-! A TLC model of a transliterated specification: its source, what TLC finds on it (recorded here, from
the manifest or from a TLC run made when it was transliterated), and a run of `LeanFM.Inductive.explore`
over the same state graph (selfhost.logic.tla-examples). -/

namespace TlaExamples
open LeanFM.Inductive

/-- What a run found: distinct states, transitions, and the first property broken ("deadlock" for a
reached state with no enabled action, when the model checks deadlock). -/
structure Outcome where
  states : Nat
  transitions : Nat
  violation : Option String
  limited : Bool
  deriving Repr

structure Model where
  /-- The specification's directory under the examples' `specifications/`. -/
  dir : String
  /-- The module TLC checks and its config, relative to that directory. -/
  module : String
  config : String
  /-- TLC's distinct states as the directory's manifest.json records them, if it does. -/
  manifest : Option Nat := none
  /-- TLC's distinct states from a run made when the model was transliterated, where the manifest records none. -/
  tlc : Option Nat := none
  /-- What TLC finds: "success", the name of the invariant it breaks, "deadlock", or "liveness" (a temporal
  property broken; the count alone is compared). -/
  result : String := "success"
  /-- Slow to run whatever its count (a deep search that breaks late): kept out of the fast check. -/
  slow : Bool := false
  /-- Whatever differs from TLC's run of the config, said in words (empty when nothing does). -/
  note : String := ""
  run : Unit → Outcome

/-- A model from a search: `invariants` are the config's INVARIANTs, `constraint` its CONSTRAINT (a
state outside it is not counted, as TLC does not count it), and `deadlock` whether TLC checks for a
reached state with no enabled action (true unless the config says CHECK_DEADLOCK FALSE). -/
def Model.ofSearch (dir module config : String) (S : Search σ) (invariants : List (String × (σ → Bool)))
    (constraint : σ → Bool := fun _ => true) (deadlock := true) (manifest : Option Nat := none)
    (tlc : Option Nat := none) (result := "success") (slow := false) (note := "") (limit := 5000000) : Model where
  dir := dir
  module := module
  config := config
  manifest := manifest
  tlc := tlc
  result := result
  slow := slow
  note := note
  run := fun _ =>
    let kept : Search σ := { S with
      init := S.init.filter constraint
      actions := S.actions.map fun (n, f) => (n, fun s => (f s).filter constraint) }
    let r := explore kept invariants limit
    let stuck := if deadlock && r.violation.isNone then
        r.reached.find? fun s => S.actions.all fun (_, f) => (f s).isEmpty
      else none
    { states := r.states, transitions := r.transitions, limited := r.limited,
      violation := match r.violation, stuck with
        | some (n, _), _ => some n
        | none, some _ => some "deadlock"
        | none, none => none }

/-- One model judged against what TLC finds: "match ...", "MISMATCH: ..." or "not compared: ...". -/
def Model.judge (m : Model) : String := Id.run do
  let expected := m.manifest <|> m.tlc
  let source := if m.manifest.isSome then "manifest" else "a TLC run"
  if let (some a, some b) := (m.manifest, m.tlc) then
    if a != b then return s!"MISMATCH: the manifest records {a} states, the TLC run {b}"
  let r := m.run ()
  if r.limited then return s!"MISMATCH: explore stopped at its limit after {r.states} states"
  match m.result with
  | "success" =>
    let some n := expected | return s!"not compared: no TLC count recorded; explore {r.states} states"
    if let some v := r.violation then return s!"MISMATCH: explore breaks {v}, TLC succeeds"
    if r.states != n then return s!"MISMATCH: explore {r.states} distinct states, TLC {n} ({source})"
    return s!"match ({n} states, {source})"
  | "liveness" =>
    let some n := expected | return s!"not compared: no TLC count recorded; explore {r.states} states"
    if let some v := r.violation then return s!"MISMATCH: explore breaks {v}; TLC breaks only a temporal property"
    if r.states != n then return s!"MISMATCH: explore {r.states} distinct states, TLC {n} ({source})"
    return s!"match ({n} states, {source}; TLC breaks a temporal property, which explore does not check)"
  | p =>
    if r.violation == some p then return s!"match (breaks {p}, as TLC does)"
    return s!"MISMATCH: TLC breaks {p}, explore {r.violation.getD "breaks nothing"} after {r.states} states"

/-- The fast check runs a model whose recorded TLC count is at most this many states. -/
def fastStates : Nat := 100000

/-- A model the fast check leaves to the slow one: marked slow, or more than `fastStates` states. -/
def Model.isSlow (m : Model) : Bool := m.slow || ((m.manifest <|> m.tlc).getD 0) > fastStates

/-- A directory of the examples with no model compared, and why. -/
structure Skipped where
  dir : String
  reason : String

end TlaExamples
