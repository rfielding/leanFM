import TlaExamples.Model

/-! Transliterated from specifications/MissionariesAndCannibals of github.com/tlaplus/Examples (MIT
licence): MissionariesAndCannibals.tla with three of each. A set of people is a bit mask: bits 0 to 2
are the missionaries m1..m3, bits 3 to 5 the cannibals c1..c3. `Solution` (someone is still on the east
bank) is meant to break: its counterexample is the solution. -/

namespace TlaExamples.MissionariesAndCannibals
open LeanFM.Inductive

structure St where
  /-- true for "E", false for "W". -/
  boatEast : Bool
  east : Nat
  west : Nat

def missionaries : Nat := 7
def cannibals : Nat := 56

def card (m : Nat) : Nat := (List.range 6).countP fun i => m.testBit i

def isSafe (S : Nat) : Bool :=
  S &&& missionaries == 0 || card (S &&& cannibals) ≤ card (S &&& missionaries)

def spec : Search St where
  init := [⟨true, 63, 0⟩]
  actions :=
    [("Move", fun s =>
        let here := if s.boatEast then s.east else s.west
        let there := if s.boatEast then s.west else s.east
        (List.range 64).filterMap fun S =>
          if S &&& here == S ∧ card S ∈ [1, 2] then
            let h := here - S
            let t := there ||| S
            if isSafe h ∧ isSafe t then
              some (if s.boatEast then ⟨false, h, t⟩ else ⟨true, t, h⟩)
            else none
          else none)]
  key := fun s => s!"{s.boatEast}|{s.east}|{s.west}"

def models : List Model :=
  [Model.ofSearch "MissionariesAndCannibals" "MissionariesAndCannibals.tla" "MissionariesAndCannibals.cfg" (result := "Solution")
    spec [("TypeOK", fun s => s.east < 64 && s.west < 64), ("Solution", fun s => s.east ≠ 0)]]

end TlaExamples.MissionariesAndCannibals
