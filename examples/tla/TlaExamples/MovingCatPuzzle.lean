import TlaExamples.Model

/-! Transliterated from specifications/Moving_Cat_Puzzle of github.com/tlaplus/Examples (MIT licence):
Cat.tla, the cat moving between Number_Of_Boxes boxes and the search for her. -/

namespace TlaExamples.MovingCatPuzzle
open LeanFM.Inductive

structure St where
  catBox : Nat
  observedBox : Nat
  /-- true is "right", false is "left". -/
  right : Bool

def spec (n : Nat) : Search St :=
  let boxes := (List.range n).map (· + 1)
  let observed := (List.range (n - 2)).map (· + 2)
  { init := boxes.flatMap fun c => observed.flatMap fun o => [true, false].map fun d => ⟨c, o, d⟩
    actions :=
      [("Next", fun s =>
        let cats := [s.catBox + 1, s.catBox - 1].filter (· ∈ boxes)
        let nextBox := if s.right then s.observedBox + 1 else s.observedBox - 1
        let obs : List (Nat × Bool) :=
          if nextBox ∈ observed then [(nextBox, s.right)] else [(s.observedBox, !s.right)]
        cats.flatMap fun c => obs.map fun (o, d) => ⟨c, o, d⟩)]
    key := fun s => s!"{s.catBox},{s.observedBox},{s.right}" }

def typeOK (n : Nat) (s : St) : Bool :=
  1 ≤ s.catBox && s.catBox ≤ n && 2 ≤ s.observedBox && s.observedBox ≤ n - 1

def model (cfg : String) (n states : Nat) : Model :=
  Model.ofSearch "Moving_Cat_Puzzle" "Cat.tla" cfg (spec n) [("TypeOK", typeOK n)]
    (manifest := some states) (note := "PROPERTY Victory (temporal) is not checked")

def models : List Model :=
  [model "CatEvenBoxes.cfg" 6 48, model "CatOddBoxes.cfg" 5 30]

end TlaExamples.MovingCatPuzzle
