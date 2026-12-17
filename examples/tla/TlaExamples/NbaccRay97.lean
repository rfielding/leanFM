import TlaExamples.Model

/-! Transliterated from specifications/nbacc_ray97 of github.com/tlaplus/Examples (MIT licence):
nbacc_ray97.tla, Raynal's non-blocking atomic commitment with crashes (Konnov, Tran, Widder), N = 2.
A message <<p, m>> is the number `2 * p + (0 for "YES", 1 for "NO")`, processes numbered from 0; a set
of messages is a sorted list. -/

namespace TlaExamples.NbaccRay97
open LeanFM.Inductive

structure St where
  pc : List String
  rcvd : List (List Nat)
  sent : List Nat
  fd : List Bool

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  if x ∈ l then l else (x :: l).mergeSort

/-- Every subset of a sorted list, each sorted. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (subsets xs).flatMap fun s => [s, x :: s]

/-- Every function from `n` points into `vs`. -/
def funs (vs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (funs vs n).flatMap fun f => vs.map fun v => f ++ [v]

def step (n : Nat) (s : St) (self : Nat) : List St := Id.run do
  let mut out : List St := []
  let old := s.rcvd[self]!
  for r in subsets s.sent do
    unless old.all (· ∈ r) do continue
    let rcvd' := s.rcvd.set self r
    for f in [false, true] do
      let fd' := s.fd.set self f
      let mk (v : String) (sent' : List Nat) : St := ⟨s.pc.set self v, rcvd', sent', fd'⟩
      let p := s.pc[self]!
      if p = "YES" then out := mk "SENT" (insertSorted (2 * self) s.sent) :: out
      if p = "NO" then out := mk "SENT" (insertSorted (2 * self + 1) s.sent) :: out
      if p ≠ "CRASH" then out := mk "CRASH" s.sent :: out
      if p = "SENT" then
        if f || old.any (· % 2 == 1) then out := mk "ABORT" s.sent :: out
        if !f && (List.range n).all (fun q => (2 * q) ∈ r) then out := mk "COMMIT" s.sent :: out
      out := ⟨s.pc, rcvd', s.sent, fd'⟩ :: out
  return out

def spec (n : Nat) : Search St where
  init := (funs ["YES", "NO"] n).flatMap fun pc => (funs [false, true] n).map fun fd =>
    ⟨pc, List.replicate n [], [], fd⟩
  actions := [("Step", fun s => (List.range n).flatMap (step n s))]
  key := fun s => s!"{s.pc}|{s.rcvd}|{s.sent}|{s.fd}"

def typeOK (n : Nat) (s : St) : Bool :=
  s.sent.all (· < 2 * n) &&
  s.pc.all (· ∈ ["NO", "YES", "ABORT", "COMMIT", "SENT", "CRASH"]) &&
  s.rcvd.all (·.all (· < 2 * n))

def models : List Model :=
  [Model.ofSearch "nbacc_ray97" "nbacc_ray97.tla" "nbacc_ray97.cfg" (spec 2)
    [("TypeOK", typeOK 2)] (manifest := some 3016)]

end TlaExamples.NbaccRay97
