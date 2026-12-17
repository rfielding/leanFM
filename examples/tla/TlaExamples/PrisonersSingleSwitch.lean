import TlaExamples.Model

/-! Transliterated from specifications/Prisoners_Single_Switch of github.com/tlaplus/Examples (MIT licence):
Prisoner.tla. Prisoners are 0 … n-1; prisoner 0 is the designated counter (TLC's CHOOSE picks the
first of the set; which one it is does not change the counts). -/

namespace TlaExamples.PrisonersSingleSwitch
open LeanFM.Inductive

structure St where
  count : Nat
  announced : Bool
  /-- `signalled[p - 1]` for each normal prisoner p in 1 … n-1. -/
  signalled : List Nat
  lightOn : Bool
  hasVisited : List Bool

def setAt (l : List α) (i : Nat) (v : α) : List α := l.set i v

def spec (n : Nat) (lightUnknown : Bool) : Search St :=
  let signalLimit := if lightUnknown then 2 else 1
  let threshold := if lightUnknown then n * 2 - 1 else n
  let warden (p : Nat) (s : St) : List St :=
    let visited := setAt s.hasVisited p true
    if p = 0 then
      let (lightOn, count) := if s.lightOn then (false, s.count + 1) else (s.lightOn, s.count)
      [{ s with lightOn, count, announced := decide (count ≥ threshold), hasVisited := visited }]
    else
      let sg := s.signalled.getD (p - 1) 0
      if !s.lightOn && sg < signalLimit then
        [{ s with lightOn := true, signalled := setAt s.signalled (p - 1) (sg + 1), hasVisited := visited }]
      else [{ s with hasVisited := visited }]
  { init := (if lightUnknown then [false, true] else [false]).map fun l =>
      ⟨1, false, List.replicate (n - 1) 0, l, List.replicate n false⟩
    actions := (List.range n).map fun p => (s!"WardenAction({p})", warden p)
    key := fun s => s!"{s.count},{s.announced},{s.signalled},{s.lightOn},{s.hasVisited}" }

def invariants (n : Nat) (lightUnknown : Bool) : List (String × (St → Bool)) :=
  let threshold := if lightUnknown then n * 2 - 1 else n
  [("TypeOK", fun s => decide (1 ≤ s.count ∧ s.count ≤ threshold + 1) && s.signalled.all (· ≤ 2)),
   ("VictoryOK", fun s => !s.announced || s.hasVisited.all id)]

def model (config : String) (n : Nat) (lightUnknown : Bool) (states : Nat) : Model :=
  Model.ofSearch "Prisoners_Single_Switch" "Prisoner.tla" config (spec n lightUnknown)
    (invariants n lightUnknown) (manifest := some states)
    (note := "PROPERTY Terminating (temporal) is not checked by explore")

def models : List Model :=
  [model "Prisoner.cfg" 3 false 16, model "PrisonerLightUnknown.cfg" 3 true 62,
   model "PrisonerSolo.cfg" 1 false 2, model "PrisonerSoloLightUnknown.cfg" 1 true 4]

end TlaExamples.PrisonersSingleSwitch
