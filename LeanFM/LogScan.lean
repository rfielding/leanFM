/-
Reading a log by line ranges (clause selfhost.session.log-paging, decision session-log-paging).

A log is only appended to, so a line, once its newline is written, never changes: a window of lines
can be cached by anyone and only the totals grow. The index here keeps the byte offset of every
1024th line, extended by reading only what was appended, so a window is read from the nearest kept
offset rather than from the start of the log.
-/

namespace LeanFM.LogIndex

/-- Every `markEvery`th line's start offset is kept. -/
def markEvery : Nat := 1024
/-- One window reads at most this many bytes of lines, then stops (nextLine says where to go on). -/
def windowBytes : Nat := 64 * 1024 * 1024
/-- The fingerprint covers the first line, up to this many bytes. -/
def fingerprintBytes : Nat := 4096

/-! ## Pure parts -/

/-- 64-bit FNV-1a. -/
def fnv1a (bytes : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in bytes do
    h := (h ^^^ b.toUInt64) * 0x100000001b3
  return h

def hex16 (x : UInt64) : String :=
  let digits := (Nat.toDigits 16 x.toNat)
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The first line of a file's first bytes (all of them when no newline is among them). -/
def firstLine (bytes : ByteArray) : ByteArray := Id.run do
  for i in [0:bytes.size] do
    if bytes[i]! == 10 then return bytes.extract 0 i
  return bytes

def fingerprint (head : ByteArray) : String := hex16 (fnv1a (firstLine head))

/-- What an index knows of a file: its complete lines, the bytes read, the start offset of lines
1, 1025, 2049, ... (`marks`), and how many bytes after the last newline belong to a line still
being written. -/
structure Index where
  lines : Nat := 0
  size : Nat := 0
  marks : Array Nat := #[0]
  partialBytes : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The index extended by the next `chunk` of the file. -/
def Index.scan (ix : Index) (chunk : ByteArray) : Index := Id.run do
  let mut lines := ix.lines
  let mut marks := ix.marks
  let mut partialBytes := ix.partialBytes
  for i in [0:chunk.size] do
    if chunk[i]! == 10 then
      lines := lines + 1
      partialBytes := 0
      -- the line after this one starts at the next byte
      if lines % markEvery == 0 then marks := marks.push (ix.size + i + 1)
    else
      partialBytes := partialBytes + 1
  return { lines, size := ix.size + chunk.size, marks, partialBytes }

/-- The kept offset at or before line `n` (from 1), and the number of the line starting there. -/
def Index.markFor (ix : Index) (n : Nat) : Nat × Nat :=
  let k := min ((n - 1) / markEvery) (ix.marks.size - 1)
  (ix.marks[k]!, k * markEvery + 1)

/-- A line range as HTTP writes one: `lines=A-B`, `lines=A-` or `lines=-N`. -/
inductive Range where
  | span (first last : Nat)
  | from_ (first : Nat)
  | last (count : Nat)
  deriving Repr, BEq

def parseRange (header : String) : Except String Range := do
  let h := header.trimAscii.toString
  unless h.startsWith "lines=" do throw "a range of lines is written lines=A-B, lines=A- or lines=-N"
  let spec := (h.drop 6).toString
  if spec.contains ',' then throw "one range of lines at a time"
  match spec.splitOn "-" with
  | ["", n] =>
      let some c := n.toNat? | throw "lines=-N takes a whole number"
      if c == 0 then throw "lines=-N takes at least 1"
      return .last c
  | [a, ""] =>
      let some f := a.toNat? | throw "lines=A- takes a whole number"
      if f == 0 then throw "lines count from 1"
      return .from_ f
  | [a, b] =>
      let (some f, some l) := (a.toNat?, b.toNat?) | throw "lines=A-B takes whole numbers"
      if f == 0 then throw "lines count from 1"
      if l < f then throw "a range of lines ends after it starts"
      return .span f l
  | _ => throw "a range of lines is written lines=A-B, lines=A- or lines=-N"

/-- The first and last line a range picks from `total` lines, or none when it starts after them. -/
def resolve (r : Range) (total : Nat) : Option (Nat × Nat) :=
  if total == 0 then none else
  match r with
  | .span f l => if f > total then none else some (f, min l total)
  | .from_ f => if f > total then none else some (f, total)
  | .last c => some (total - min c total + 1, total)

end LeanFM.LogIndex
