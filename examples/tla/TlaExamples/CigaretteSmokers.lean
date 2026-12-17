import TlaExamples.Model

/-! Transliterated from specifications/CigaretteSmokers of github.com/tlaplus/Examples (MIT licence):
CigaretteSmokers.tla with Ingredients = {matches, paper, tobacco} (0, 1, 2 here) and Offers every pair.
An offer is named by the one ingredient it lacks; `dealer = none` is the empty offer. -/

namespace TlaExamples.CigaretteSmokers
open LeanFM.Inductive

def ingredients : List Nat := [0, 1, 2]

structure St where
  smoking : List Bool
  dealer : Option Nat

def spec : Search St where
  init := ingredients.map fun k => ⟨[false, false, false], some k⟩
  actions :=
    [("startSmoking", fun s => match s.dealer with
        | some k => [⟨ingredients.map (· == k), none⟩]
        | none => []),
     ("stopSmoking", fun s => match s.dealer, ingredients.filter (s.smoking[·]!) with
        | none, [r] => ingredients.map fun k => ⟨s.smoking.set r false, some k⟩
        | _, _ => [])]
  key := fun s => s!"{s.smoking}|{s.dealer}"

def models : List Model :=
  [Model.ofSearch "CigaretteSmokers" "CigaretteSmokers.tla" "CigaretteSmokers.cfg" spec
    [("TypeOK", fun s => s.smoking.length == 3 && (s.dealer.all ingredients.contains)),
     ("AtMostOne", fun s => (s.smoking.filter id).length ≤ 1)] (manifest := some 6)]

end TlaExamples.CigaretteSmokers
