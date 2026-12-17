import LeanFM.Inductive

/-! A TLC model of a transliterated specification: its source, the outcome TLC is expected to reach,
and a run of `LeanFM.Inductive.explore` over the same state graph (selfhost.logic.tla-examples). -/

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
  /-- Whatever differs from TLC's run of the config, said in words (empty when nothing does). -/
  note : String := ""
  run : Unit → Outcome

/-- A model from a search: `invariants` are the config's INVARIANTs, `constraint` its CONSTRAINT (a
state outside it is not counted, as TLC does not count it), and `deadlock` whether TLC checks for a
reached state with no enabled action (true unless the config says CHECK_DEADLOCK FALSE). -/
def Model.ofSearch (dir module config : String) (S : Search σ) (invariants : List (String × (σ → Bool)))
    (constraint : σ → Bool := fun _ => true) (deadlock := true) (manifest : Option Nat := none)
    (note := "") (limit := 5000000) : Model where
  dir := dir
  module := module
  config := config
  manifest := manifest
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

/-- A directory of the examples with no model compared, and why. -/
structure Skipped where
  dir : String
  reason : String

end TlaExamples
