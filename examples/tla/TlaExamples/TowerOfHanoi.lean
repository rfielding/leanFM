import TlaExamples.Model

/-! Transliterated from specifications/tower_of_hanoi of github.com/tlaplus/Examples (MIT licence):
Hanoi.tla with Bits.tla (a tower is a bit set of its disks, disk d being the power of two 2^(d-1)),
as Hanoi.toolbox/Model_1/MC.tla instantiates it (D = 5 disks, N = 3 towers) and as Hanoi_anim.tla
does (D = 3, N = 3; its ALIAS only draws SVG frames). -/

namespace TlaExamples.TowerOfHanoi
open LeanFM.Inductive

/-- towers[i + 1]. -/
abbrev St := List Nat

def spec (D N : Nat) : Search St where
  init := [(List.range N).map fun i => if i = 0 then 2 ^ D - 1 else 0]
  actions := (List.range D).flatMap fun k => (List.range N).flatMap fun a => (List.range N).map fun b =>
    let d := 2 ^ k
    (s!"Move({a + 1},{b + 1},{d})", fun (t : St) =>
      let f := t[a]!
      let g := t[b]!
      if a ≠ b ∧ f &&& d = d ∧ f &&& (d - 1) = 0 ∧ (g &&& (d - 1) = 0 ∨ g = 0) then
        [(t.set a (f - d)).set b (g + d)]
      else [])
  key := fun t => s!"{t}"

def notSolved (D N : Nat) (t : St) : Bool := t[N - 1]! ≠ 2 ^ D - 1

def models : List Model :=
  [Model.ofSearch "tower_of_hanoi" "Hanoi.toolbox/Model_1/MC.tla" "Hanoi.toolbox/Model_1/MC.cfg" (result := "NotSolved")
    (spec 5 3) [("NotSolved", notSolved 5 3)],
   Model.ofSearch "tower_of_hanoi" "Hanoi_anim.tla" "Hanoi_anim.cfg" (result := "NotSolved")
    (spec 3 3) [("NotSolved", notSolved 3 3)] (note := "ALIAS AnimAlias (SVG frames) is not drawn.")]

end TlaExamples.TowerOfHanoi
