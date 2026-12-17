import TlaExamples.Model

/-! Transliterated from specifications/Majority of github.com/tlaplus/Examples (MIT licence):
Majority.tla as MCMajority.tla instantiates it: Value = {A, B, C} (coded 0, 1, 2) and Seq(Value)
replaced by the sequences of length at most bound = 5. -/

namespace TlaExamples.Majority
open LeanFM.Inductive

structure St where
  seq : List Nat
  i : Nat
  cand : Nat
  cnt : Nat

def values : List Nat := [0, 1, 2]

def seqsOfLen : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (seqsOfLen n).flatMap fun s => values.map (· :: s)

def boundedSeqs (bound : Nat) : List (List Nat) := (List.range (bound + 1)).flatMap seqsOfLen

def spec (bound : Nat) : Search St where
  init := (boundedSeqs bound).flatMap fun sq => values.map fun c => ⟨sq, 1, c, 0⟩
  actions :=
    [("Next", fun s =>
        if s.i ≤ s.seq.length then
          let x := s.seq[s.i - 1]!
          if s.cnt = 0 then [{ s with i := s.i + 1, cand := x, cnt := 1 }]
          else if s.cand = x then [{ s with i := s.i + 1, cnt := s.cnt + 1 }]
          else [{ s with i := s.i + 1, cnt := s.cnt - 1 }]
        else [])]
  key := fun s => s!"{s.seq},{s.i},{s.cand},{s.cnt}"

/-- `OccurrencesBefore(v, j)`: positions `1 .. j-1` holding `v`. -/
def occBefore (s : St) (v j : Nat) : Int :=
  ((List.range (j - 1)).filter fun k => s.seq[k]? = some v).length

def typeOK (bound : Nat) (s : St) : Bool :=
  s.seq.length ≤ bound && s.seq.all (· ∈ values) && 1 ≤ s.i && s.i ≤ s.seq.length + 1 && s.cand ∈ values

def correct (s : St) : Bool :=
  !(s.i > s.seq.length) ||
    values.all fun v => !(2 * occBefore s v (s.seq.length + 1) > s.seq.length) || v = s.cand

def inv (s : St) : Bool :=
  let c : Int := s.cnt
  let i : Int := s.i
  c ≤ occBefore s s.cand s.i &&
  2 * (occBefore s s.cand s.i - c) ≤ i - 1 - c &&
  values.all fun v => v = s.cand || 2 * occBefore s v s.i ≤ i - 1 - c

def models : List Model :=
  [Model.ofSearch "Majority" "MCMajority.tla" "MCMajority.cfg" (spec 5)
    [("TypeOK", typeOK 5), ("Correct", correct), ("Inv", inv)] (deadlock := false)
    (manifest := some 2733)]

end TlaExamples.Majority
