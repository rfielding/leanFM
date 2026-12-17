import TlaExamples.Model

/-! Transliterated from specifications/DieHard of github.com/tlaplus/Examples (MIT licence):
DieHard.tla, the 3- and 5-gallon jugs. -/

namespace TlaExamples.DieHard
open LeanFM.Inductive

structure St where
  big : Nat
  small : Nat

def spec : Search St where
  init := [⟨0, 0⟩]
  actions :=
    [("FillSmallJug", fun s => [{ s with small := 3 }]),
     ("FillBigJug", fun s => [{ s with big := 5 }]),
     ("EmptySmallJug", fun s => [{ s with small := 0 }]),
     ("EmptyBigJug", fun s => [{ s with big := 0 }]),
     ("SmallToBig", fun s => let b := min (s.big + s.small) 5; [⟨b, s.small - (b - s.big)⟩]),
     ("BigToSmall", fun s => let m := min (s.big + s.small) 3; [⟨s.big - (m - s.small), m⟩])]
  key := fun s => s!"{s.big},{s.small}"

def models : List Model :=
  [Model.ofSearch "DieHard" "DieHard.tla" "DieHard.cfg" (result := "NotSolved") spec
    [("TypeOK", fun s => decide (s.small ≤ 3 ∧ s.big ≤ 5)), ("NotSolved", fun s => decide (s.big ≠ 4))]]

end TlaExamples.DieHard
