import TlaExamples.Model

/-! Transliterated from specifications/Prisoners of github.com/tlaplus/Examples (MIT licence):
Prisoners.tla with Prisoner = {p1, p2, p3, p4} and Counter = p1. -/

namespace TlaExamples.Prisoners
open LeanFM.Inductive

/-- `timesSwitched` lists the other prisoners p2, p3, p4 in order. -/
structure St where
  switchAUp : Bool
  switchBUp : Bool
  timesSwitched : List Nat
  count : Nat

def prisoners : Nat := 4

def spec : Search St where
  init := [false, true].flatMap fun a => [false, true].map fun b =>
    ⟨a, b, List.replicate (prisoners - 1) 0, 0⟩
  actions :=
    [("CounterStep", fun s =>
        if s.switchAUp then [{ s with switchAUp := false, count := s.count + 1 }]
        else [{ s with switchBUp := !s.switchBUp }]),
     ("NonCounterStep", fun s => (List.range (prisoners - 1)).map fun i =>
        if !s.switchAUp && s.timesSwitched[i]! < 2 then
          { s with switchAUp := true, timesSwitched := s.timesSwitched.set i (s.timesSwitched[i]! + 1) }
        else { s with switchBUp := !s.switchBUp })]
  key := fun s => s!"{s.switchAUp},{s.switchBUp},{s.timesSwitched},{s.count}"

def typeOK (s : St) : Bool :=
  s.timesSwitched.length = prisoners - 1 && s.timesSwitched.all (· ≤ 2) && s.count ≤ 2 * prisoners - 1

def countInvariant (s : St) : Bool :=
  let total : Int := (s.timesSwitched.foldl (· + ·) 0 : Nat)
  let up : Int := if s.switchAUp then 1 else 0
  (s.count : Int) = total - up || (s.count : Int) = total - up + 1

def models : List Model :=
  [Model.ofSearch "Prisoners" "Prisoners.tla" "Prisoners.cfg" spec
    [("TypeOK", typeOK), ("CountInvariant", countInvariant)] (manifest := some 214)
    (note := "PROPERTIES Safety and Liveness are temporal and not checked by explore.")]

end TlaExamples.Prisoners
