import TlaExamples.Model

/-! Transliterated from specifications/braf of github.com/tlaplus/Examples (MIT licence):
BufferedRandomAccessFile.tla (with its Common module) under BufferedRandomAccessFile.cfg: Symbols =
{A, B} (0 and 1 here), ArbitrarySymbol (2 here), MaxOffset = 3, BuffSz = 2. A 0-indexed array is a
list. -/

namespace TlaExamples.Braf
open LeanFM.Inductive

def maxOffset : Nat := 3
def buffSz : Nat := 2
def arb : Nat := 2
def symbolOrArbitrary : List Nat := [0, 1, 2]
def offsets : List Nat := List.range (maxOffset + 1)

structure St where
  dirty : Bool
  length : Nat
  curr : Nat
  lo : Nat
  buff : List Nat
  diskPos : Nat
  fileContent : List Nat
  filePointer : Nat

def slice (a : List Nat) (i j : Nat) : List Nat := (a.drop i).take (j - i)

def writeToFile (file : List Nat) (offset : Nat) (data : List Nat) : List Nat :=
  let len := max file.length (offset + data.length)
  (List.range len).map fun i =>
    if i < offset then (if i < file.length then file[i]! else arb)
    else if i < offset + data.length then data[i - offset]!
    else file[i]!

def truncateOrExtend (file : List Nat) (n : Nat) : List Nat :=
  if n > file.length then file ++ List.replicate (n - file.length) arb else file.take n

def relevantBufferContent (s : St) : List Nat := slice s.buff 0 (min buffSz (s.length - s.lo))

def logicalFileContent (s : St) : List Nat :=
  let r := relevantBufferContent s
  if r.length > 0 then writeToFile s.fileContent s.lo r else s.fileContent

def diskF (s : St) (i : Nat) : Nat := if i < s.fileContent.length then s.fileContent[i]! else arb

def bufferedIndexes (s : St) : List Nat :=
  (List.range (min (s.lo + buffSz) s.length)).filter (s.lo ≤ ·)

def inv2 (s : St) : Bool := s.lo ≤ s.curr && s.curr < s.lo + buffSz

def fillBuffer (s : St) (lo : Nat) : St :=
  { s with lo := lo,
           buff := (List.range buffSz).map fun i => if lo + i < s.fileContent.length then s.fileContent[lo + i]! else arb,
           filePointer := min (lo + buffSz) s.fileContent.length,
           diskPos := min (lo + buffSz) s.fileContent.length }

/-- Every array of length `n` over the symbols and ArbitrarySymbol. -/
def arrays : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (arrays n).flatMap fun a => symbolOrArbitrary.map (· :: a)

def spec (key : St → String) : Search St where
  init := [⟨false, 0, 0, 0, List.replicate buffSz arb, 0, [], 0⟩]
  actions :=
    [("FlushBuffer", fun s => if !s.dirty then [] else
        let len := min (s.length - s.lo) buffSz
        if len > 0 then
          [{ s with fileContent := writeToFile s.fileContent s.lo (slice s.buff 0 len),
                    filePointer := s.lo + len, diskPos := s.lo + len, dirty := false }]
        else [{ s with dirty := false }]),
     ("Seek", fun s => offsets.filterMap fun pos =>
        if pos < s.lo ∨ pos ≥ s.lo + buffSz then
          if s.dirty then none else some { fillBuffer s (pos / buffSz * buffSz) with curr := pos }
        else some { s with curr := pos }),
     ("SetLength", fun s => offsets.flatMap fun n =>
        let fps := if s.fileContent.length > n ∧ s.filePointer > n then [n] else offsets
        fps.map fun fp =>
          { s with fileContent := truncateOrExtend s.fileContent n, filePointer := fp, length := n, diskPos := fp,
                   curr := if s.curr > n then n else s.curr,
                   buff := (List.range buffSz).map fun i => if s.lo + i < n then s.buff[i]! else arb }),
     ("Read1", fun s => symbolOrArbitrary.filterMap fun b =>
        if inv2 s ∧ s.curr < s.length ∧ b = s.buff[s.curr - s.lo]! then some { s with curr := s.curr + 1 }
        else none),
     ("Write1", fun s => symbolOrArbitrary.filterMap fun b =>
        if s.curr + 1 ≤ maxOffset ∧ inv2 s then
          some { s with buff := s.buff.set (s.curr - s.lo) b, curr := s.curr + 1, dirty := true,
                        length := max s.length (s.curr + 1) }
        else none),
     ("WriteAtMost", fun s => (List.range maxOffset).flatMap fun l => (arrays (l + 1)).filterMap fun data =>
        let n := min data.length (s.lo + buffSz - s.curr)
        let off := s.curr - s.lo
        if inv2 s ∧ s.curr + n ≤ maxOffset then
          some { s with buff := slice s.buff 0 off ++ slice data 0 n ++ slice s.buff (off + n) s.buff.length,
                        dirty := true, curr := s.curr + n, length := max s.length (s.curr + n) }
        else none),
     ("Read", fun s =>
        -- data = ArraySlice(buff, buffOff, buffOff + numToRead) holds for exactly the one array of each
        -- length len <= numReadableWithoutSeeking
        if !inv2 s ∨ s.length < s.curr then [] else
        let readable := min (s.lo + buffSz) s.length - s.curr
        if min (s.lo + buffSz) s.length < s.curr then [] else
        ((List.range maxOffset).map (· + 1)).filterMap fun len =>
          if len ≤ readable then some { s with curr := s.curr + len } else none)]
  key := key

def render (s : St) : String :=
  s!"{s.dirty}|{s.length}|{s.curr}|{s.lo}|{s.buff}|{s.diskPos}|{s.fileContent}|{s.filePointer}"

/-- SYMMETRY Permutations(Symbols): the least rendering over swapping A and B. -/
def symmetricKey (s : St) : String :=
  let swap := fun (x : Nat) => if x = 0 then 1 else if x = 1 then 0 else x
  let t := { s with buff := s.buff.map swap, fileContent := s.fileContent.map swap }
  let a := render s
  let b := render t
  if b < a then b else a

def typeOK (s : St) : Bool :=
  s.length ≤ maxOffset && s.curr ≤ maxOffset && s.lo ≤ maxOffset && s.buff.length == buffSz &&
  s.buff.all symbolOrArbitrary.contains && s.diskPos ≤ maxOffset && s.fileContent.all symbolOrArbitrary.contains &&
  s.fileContent.length ≤ maxOffset && s.filePointer ≤ maxOffset

def inv1 (s : St) : Bool := s.length == (logicalFileContent s).length && s.diskPos == s.filePointer
def inv3 (s : St) : Bool := (bufferedIndexes s).all fun i => (logicalFileContent s)[i]! == s.buff[i - s.lo]!
def inv4 (s : St) : Bool :=
  (List.range s.length).all fun i => (bufferedIndexes s).contains i || (logicalFileContent s)[i]! == diskF s i
def inv5 (s : St) : Bool := !((bufferedIndexes s).any fun i => diskF s i != s.buff[i - s.lo]!) || s.dirty

def models : List Model :=
  [Model.ofSearch "braf" "BufferedRandomAccessFile.tla" "BufferedRandomAccessFile.cfg" (spec symmetricKey)
    [("TypeOK", typeOK), ("Inv1", inv1), ("Inv3", inv3), ("Inv4", inv4), ("Inv5", inv5)] (manifest := some 3316)
    (note := "SYMMETRY Symmetry as the least rendering over swapping A and B; PROPERTY Inv2CanAlwaysBeRestored, Safety and the other action properties are not checked")]

end TlaExamples.Braf
