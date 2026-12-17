import TlaExamples.Model

/-! Transliterated from specifications/LeastCircularSubstring of github.com/tlaplus/Examples (MIT
licence): LeastCircularSubstring.tla (the PlusCal translation of Booth's algorithm) and ZSequences.tla,
as MCLeastCircularSubstring.tla instantiates them (CharacterSet <- 0..CharSetSize-1, Nat in ZSeq <-
0..MaxStringLength). A zero-indexed sequence is a list. -/

namespace TlaExamples.LeastCircularSubstring
open LeanFM.Inductive

def nil : Int := -1

structure St where
  b : List Nat
  n : Nat
  f : List Int
  i : Int
  j : Int
  k : Int
  pc : String

def strings (chars : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (strings chars len).flatMap fun s => (List.range chars).map (· :: s)

def at? (b : List Nat) (x : Int) : Nat := b.getD (x % (b.length : Int)).toNat 0

def fAt (f : List Int) (x : Int) : Int := f[x.toNat]!

def step (s : St) : List St :=
  let bj := at? s.b s.j
  let bk := at? s.b (s.k + s.i + 1)
  match s.pc with
  | "L3" => [{ s with pc := if s.j < 2 * s.n then "L5" else "Done" }]
  | "L5" => [{ s with i := fAt s.f (s.j - s.k - 1), pc := "L6" }]
  | "L6" => [{ s with pc := if bj ≠ bk ∧ s.i ≠ nil then "L7" else "L10" }]
  | "L7" => [{ s with pc := if bj < bk then "L8" else "L9" }]
  | "L8" => [{ s with k := s.j - s.i - 1, pc := "L9" }]
  | "L9" => [{ s with i := fAt s.f s.i, pc := "L6" }]
  | "L10" => [{ s with pc := if bj ≠ bk ∧ s.i = nil then "L11" else "L14" }]
  | "L11" => [{ s with pc := if bj < bk then "L12" else "L13" }]
  | "L12" => [{ s with k := s.j, pc := "L13" }]
  | "L13" => [{ s with f := s.f.set (s.j - s.k).toNat nil, pc := "LVR" }]
  | "L14" => [{ s with f := s.f.set (s.j - s.k).toNat (s.i + 1), pc := "LVR" }]
  | "LVR" => [{ s with j := s.j + 1, pc := "L3" }]
  | _ => []

def spec (chars maxLen : Nat) : Search St where
  init := (List.range (maxLen + 1)).flatMap fun len => (strings chars len).map fun b =>
    ⟨b, b.length, List.replicate (2 * b.length + 1) nil, nil, 1, 0, "L3"⟩
  actions :=
    [("Step", step),
     ("Terminating", fun s => if s.pc = "Done" then [s] else [])]
  key := fun s => s!"{s.b}|{s.n}|{s.f}|{s.i}|{s.j}|{s.k}|{s.pc}"

def rotation (s : List Nat) (r : Nat) : List Nat :=
  (List.range s.length).map fun x => s[(x + r) % s.length]!

/-- `a \preceq b`, ZSequences' lexicographic order. -/
def preceq : List Nat → List Nat → Bool
  | [], _ => true
  | _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x > y then false else preceq xs ys

def correctness (s : St) : Bool :=
  s.pc ≠ "Done" || s.b.isEmpty ||
    let r := s.k.toNat
    let rot := rotation s.b r
    (List.range s.b.length).all fun o =>
      preceq rot (rotation s.b o) && (rot ≠ rotation s.b o || r ≤ o)

def typeInvariant (chars maxLen : Nat) (s : St) : Bool :=
  let n : Int := s.n
  s.b.length ≤ maxLen && s.b.all (· < chars) && s.n == s.b.length &&
  s.f.length == 2 * s.n + 1 && s.f.all (fun v => v == nil || (0 ≤ v && v ≤ 2 * n)) &&
  (s.i == nil || (0 ≤ s.i && s.i ≤ 2 * n)) && ((0 ≤ s.j && s.j ≤ 2 * n) || s.j == 1) &&
  ((0 ≤ s.k && s.k < n) || s.k == 0)

def models : List Model :=
  [Model.ofSearch "LeastCircularSubstring" "MCLeastCircularSubstring.tla" "MCLeastCircularSubstringSmall.cfg"
    (spec 2 6) [("TypeInvariant", typeInvariant 2 6), ("Correctness", correctness)] (manifest := some 8554)]

end TlaExamples.LeastCircularSubstring

-- not included: MCLeastCircularSubstringMedium.cfg: 1007232 distinct states, over the size limit; `spec 3 8`
-- reaches exactly that many with no violation (TLC run here: 1007232, no error), in about 25 seconds
