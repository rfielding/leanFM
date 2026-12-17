import TlaExamples.Model

/-! Transliterated from specifications/LoopInvariance of github.com/tlaplus/Examples (MIT licence):
BinarySearch.tla as MCBinarySearch.tla instantiates it (Values = {1, ..., 5}, Seq(Values) replaced by
the sequences of length 1 to MaxSeqLen = 8) and Quicksort.tla as MCQuicksort.tla does
(Values = {1, 2, 3}, MaxSeqLen = 4). Sequences are 1-indexed as in TLA+: `seq[i]` is `s.seq[i - 1]`. -/

namespace TlaExamples.LoopInvariance
open LeanFM.Inductive

/-- Sequences over `values` of length exactly `n`. -/
def seqsOfLen (values : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (seqsOfLen values n).flatMap fun s => values.map (· :: s)

/-- `LimitedSeq(values)`: sequences of length 1 to `maxLen`. -/
def limitedSeqs (values : List Nat) (maxLen : Nat) : List (List Nat) :=
  (List.range maxLen).flatMap fun n => seqsOfLen values (n + 1)

def sorted (s : List Nat) : Bool := (List.range s.length).all fun i => i + 1 ≥ s.length || s[i]! ≤ s[i + 1]!

/-- `seq[i]`, 1-indexed. -/
def at1 (s : List Nat) (i : Nat) : Nat := s[i - 1]!

/-! ## BinarySearch: pc false = "a", true = "Done" -/

structure BS where
  seq : List Nat
  val : Nat
  low : Nat
  high : Nat
  result : Nat
  done : Bool

def binarySearch (values : List Nat) (maxLen : Nat) : Search BS where
  init := ((limitedSeqs values maxLen).filter sorted).flatMap fun sq =>
    values.map fun v => ⟨sq, v, 1, sq.length, 0, false⟩
  actions :=
    [("a", fun s =>
        if s.done then []
        else if s.low ≤ s.high && s.result = 0 then
          let mid := (s.low + s.high) / 2
          let mval := at1 s.seq mid
          if mval = s.val then [{ s with result := mid }]
          else if s.val < mval then [{ s with high := mid - 1 }]
          else [{ s with low := mid + 1 }]
        else [{ s with done := true }]),
     ("Terminating", fun s => if s.done then [s] else [])]
  key := fun s => s!"{s.seq},{s.val},{s.low},{s.high},{s.result},{s.done}"

def bsFound (s : BS) : Bool := (List.range s.seq.length).any fun i => s.seq[i]! = s.val

def resultCorrect (s : BS) : Bool :=
  !s.done || if bsFound s then s.result ≥ 1 && at1 s.seq s.result = s.val else s.result = 0

def bsTypeOK (values : List Nat) (maxLen : Nat) (s : BS) : Bool :=
  1 ≤ s.seq.length && s.seq.length ≤ maxLen && s.seq.all (· ∈ values) && sorted s.seq &&
  s.val ∈ values && 1 ≤ s.low && s.low ≤ s.seq.length + 1 && s.high ≤ s.seq.length &&
  s.result ≤ s.seq.length

def bsInv (values : List Nat) (maxLen : Nat) (s : BS) : Bool :=
  bsTypeOK values maxLen s &&
  (s.result = 0 || (s.seq.length > 0 && at1 s.seq s.result = s.val)) &&
  (s.done || if bsFound s then (List.range (s.high + 1 - s.low)).any fun k => at1 s.seq (s.low + k) = s.val
             else s.result = 0) &&
  (!s.done || s.result ≠ 0 || !bsFound s)

/-! ## Quicksort: `U` a set of index intervals `(lo, hi)`, kept sorted; pc false = "a", true = "Done" -/

structure QS where
  done : Bool
  seq : List Nat
  seq0 : List Nat
  U : List (Nat × Nat)

def insertSorted (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x = y then y :: ys
    else if x.1 < y.1 || (x.1 = y.1 && x.2 < y.2) then x :: y :: ys else y :: insertSorted x ys

/-- The distinct permutations of a list (`fuel` its length). -/
def permsN : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel + 1, l => (l.eraseDups).flatMap fun x => (permsN fuel (l.erase x)).map (x :: ·)

def perms (l : List Nat) : List (List Nat) := permsN l.length l

def msEq (a b : List Nat) : Bool := a.length = b.length && a.all fun x => a.count x = b.count x

def quicksort (values : List Nat) (maxLen : Nat) : Search QS where
  init := (limitedSeqs values maxLen).map fun sq => ⟨false, sq, sq, [(1, sq.length)]⟩
  actions :=
    [("a", fun s =>
        if s.done then []
        else if s.U.isEmpty then [{ s with done := true }]
        else s.U.flatMap fun (lo, hi) =>
          let rest := s.U.erase (lo, hi)
          if lo = hi then [{ s with U := rest }]
          else (List.range (hi - lo)).flatMap fun k =>
            let p := lo + k
            let inner := (List.range (hi + 1 - lo)).map fun j => at1 s.seq (lo + j)
            (perms inner).filterMap fun t =>
              -- Partitions(I, p, seq): t[i] ≤ t[j] for i ≤ p < j in I
              let ok := (List.range (p + 1 - lo)).all fun a => (List.range (hi - p)).all fun b =>
                t[a]! ≤ t[p - lo + 1 + b]!
              if ok then
                some { s with seq := s.seq.take (lo - 1) ++ t ++ s.seq.drop hi,
                              U := insertSorted (p + 1, hi) (insertSorted (lo, p) rest) }
              else none),
     ("Terminating", fun s => if s.done then [s] else [])]
  key := fun s => s!"{s.done},{s.seq},{s.seq0},{s.U}"

def pCorrect (s : QS) : Bool := !s.done || (msEq s.seq s.seq0 && sorted s.seq)

def qsTypeOK (values : List Nat) (maxLen : Nat) (s : QS) : Bool :=
  1 ≤ s.seq.length && s.seq.length ≤ maxLen && s.seq.all (· ∈ values) &&
  1 ≤ s.seq0.length && s.seq0.length ≤ maxLen && s.seq0.all (· ∈ values) &&
  s.U.all fun (lo, hi) => 1 ≤ lo && lo ≤ hi && hi ≤ s.seq0.length

def qsInv (values : List Nat) (maxLen : Nat) (s : QS) : Bool :=
  let n := s.seq0.length
  let covered := fun (i : Nat) => s.U.any fun (lo, hi) => lo ≤ i && i ≤ hi
  -- UV: U and the singletons not covered by U
  let uv := s.U ++ ((List.range s.seq.length).map (· + 1) |>.filter (!covered ·) |>.map fun i => (i, i))
  let mem := fun (I : Nat × Nat) (i : Nat) => I.1 ≤ i && i ≤ I.2
  let idx := (List.range n).map (· + 1)
  qsTypeOK values maxLen s &&
  (!s.done || s.U.isEmpty) &&
  -- UV ∈ DomainPartitions, and UNION UV = 1..Len(seq0)
  (uv.all fun I => I.2 ≤ n) && (idx.all fun i => uv.any (mem · i)) &&
  (uv.all fun I => uv.all fun J => I = J || idx.all fun i => !(mem I i && mem J i)) &&
  msEq s.seq s.seq0 &&
  uv.all fun I => uv.all fun J => I = J ||
    idx.all fun i => idx.all fun j => !(mem I i && mem J j && i < j) || at1 s.seq i ≤ at1 s.seq j

def models : List Model :=
  [Model.ofSearch "LoopInvariance" "MCBinarySearch.tla" "MCBinarySearch.cfg"
    (binarySearch [1, 2, 3, 4, 5] 8)
    [("resultCorrect", resultCorrect), ("TypeOK", bsTypeOK [1, 2, 3, 4, 5] 8),
     ("Inv", bsInv [1, 2, 3, 4, 5] 8)] (manifest := some 27953)
    (note := "PROPERTY Termination is temporal and not checked by explore."),
   Model.ofSearch "LoopInvariance" "MCQuicksort.tla" "MCQuicksort.cfg" (quicksort [1, 2, 3] 4)
    [("PCorrect", pCorrect), ("TypeOK", qsTypeOK [1, 2, 3] 4), ("Inv", qsInv [1, 2, 3] 4)]
    (manifest := some 4548)
    (note := "PROPERTY Termination is temporal and not checked by explore.")]

end TlaExamples.LoopInvariance
