import TlaExamples.Model

/-! Transliterated from specifications/LearnProofs of github.com/tlaplus/Examples (MIT licence):
FindHighest.tla (its PlusCal translation) as MCFindHighest.tla instantiates it (Nat <- 0..MaxNat,
Seq(S) <- the sequences over S of any length in Nat, CONSTRAINT Len(f) <= MaxLength). -/

namespace TlaExamples.LearnProofs
open LeanFM.Inductive

structure St where
  f : List Nat
  h : Int
  i : Nat
  pc : String

/-- The sequences of length exactly `len`. -/
def seqsOf (maxNat : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (seqsOf maxNat len).flatMap fun s => (List.range (maxNat + 1)).map fun v => s ++ [v]

/-- Init draws f from Seq(0..maxNat), of each length n in 0..maxNat (MCSeq ranges n over MCNat; the constraint keeps Len(f) <= MaxLength). -/
def spec (maxNat : Nat) : Search St where
  init := (List.range (maxNat + 1)).flatMap fun n => (seqsOf maxNat n).map fun f => ⟨f, -1, 1, "lb"⟩
  actions :=
    [("lb", fun s => if s.pc ≠ "lb" then [] else
        if s.i ≤ s.f.length then [{ s with h := max s.h (s.f[s.i - 1]! : Int), i := s.i + 1 }]
        else [{ s with pc := "Done" }]),
     ("Terminating", fun s => if s.pc = "Done" then [s] else [])]
  key := fun s => s!"{s.f}|{s.h}|{s.i}|{s.pc}"

def models : List Model :=
  [Model.ofSearch "LearnProofs" "MCFindHighest.tla" "MCFindHighest.cfg" (spec 4)
    [("TypeOK", fun s => decide (s.f.all (· ≤ 4) ∧ 1 ≤ s.i ∧ s.i ≤ s.f.length + 1 ∧ -1 ≤ s.h ∧ s.h ≤ 4)),
     ("InductiveInvariant", fun s => (List.range (s.i - 1)).all fun k => decide ((s.f[k]! : Int) ≤ s.h)),
     ("DoneIndexValue", fun s => s.pc ≠ "Done" || s.i == s.f.length + 1),
     ("Correctness", fun s => s.pc ≠ "Done" || s.f.all fun v => decide ((v : Int) ≤ s.h))]
    (constraint := fun s => s.f.length ≤ 3) (manifest := some 742)]

end TlaExamples.LearnProofs
