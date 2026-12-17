import TlaExamples.Model

/-! Transliterated from specifications/TwoPhase of github.com/tlaplus/Examples (MIT licence):
TwoPhase.tla as MCTwoPhase.tla instantiates it (XInit(v) == v = 0, XAct(i, x, x') == x' = x). -/

namespace TlaExamples.TwoPhase
open LeanFM.Inductive

structure St where
  p : Nat
  c : Nat
  x : Nat

def spec : Search St where
  init := [⟨0, 0, 0⟩]
  actions :=
    [("ProducerStep", fun s => if s.p = s.c then [{ s with p := (s.p + 1) % 2 }] else []),
     ("ConsumerStep", fun s => if s.p ≠ s.c then [{ s with c := (s.c + 1) % 2 }] else [])]
  key := fun s => s!"{s.p},{s.c},{s.x}"

def models : List Model :=
  [Model.ofSearch "TwoPhase" "MCTwoPhase.tla" "MCTwoPhase.cfg" spec
    [("Inv", fun s => decide (s.p ≤ 1 ∧ s.c ≤ 1))] (manifest := some 4)]

end TlaExamples.TwoPhase
