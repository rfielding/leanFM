import LeanFM.LogScan

/-! Reading a log file by line ranges: the open files, their indexes and the windows read from them.
The index and range arithmetic are pure and in `LeanFM.LogScan`. -/

namespace LeanFM.LogIndex

/-! ## The files -/

structure Entry where
  fingerprint : String
  index : Index
  handle : IO.FS.Handle

initialize table : IO.Ref (List (String × Entry)) ← IO.mkRef []

def readHead (path : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  h.read fingerprintBytes.toUSize

/-- Read the handle to its end, extending the index. -/
partial def drain (h : IO.FS.Handle) (ix : Index) : IO Index := do
  let chunk ← h.read 1048576
  if chunk.isEmpty then return ix
  drain h (ix.scan chunk)

/-- The index of a log as it is now: extended by what was appended, or rebuilt when the log shrank
or its first line changed. -/
def refresh (path : System.FilePath) : IO (String × Index) := do
  let key := path.toString
  let size := (← path.metadata).byteSize.toNat
  let fp := fingerprint (← readHead path)
  let old := (← table.get).lookup key
  let keep := match old with
    | some e => e.fingerprint == fp && size ≥ e.index.size
    | none => false
  let entry : Entry ← match old, keep with
    | some e, true => pure e
    | _, _ => do
        let h ← IO.FS.Handle.mk path .read
        pure { fingerprint := fp, index := {}, handle := h }
  let ix ← drain entry.handle entry.index
  let entry := { entry with index := ix }
  table.modify fun t => (key, entry) :: t.filter (·.1 != key)
  return (fp, ix)

/-- Read and drop `n` bytes (Lean has no seek). -/
partial def skip (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  if n == 0 then return .empty
  let chunk ← h.read (min n 1048576).toUSize
  if chunk.isEmpty then return .empty
  if chunk.size ≥ n then return chunk.extract n chunk.size
  skip h (n - chunk.size)

/-- UTF-8 text of a line; a line that does not decode keeps its ASCII and shows '?' for the rest. -/
def lossy (line : ByteArray) : String :=
  match String.fromUTF8? line with
  | some t => t
  | none => String.ofList (line.toList.map fun b => if b < 128 then Char.ofNat b.toNat else '?')

/-- Lines `first` .. `last` (from 1) of a log whose index is `ix`, at most `windowBytes` of them:
the lines and the number of the line after the last one read. -/
partial def window (path : System.FilePath) (ix : Index) (first last : Nat) : IO (Array String × Nat) := do
  let last := min last ix.lines
  if first > last then return (#[], first)
  let (offset, at_) := ix.markFor first
  let h ← IO.FS.Handle.mk path .read
  let rest ← skip h offset
  let rec go (buf : ByteArray) (pos n : Nat) (acc : Array String) (bytes : Nat) : IO (Array String × Nat) := do
    -- the next complete line from pos, else read more (a cursor, so no line copies the rest)
    let mut nl : Option Nat := none
    for i in [pos:buf.size] do
      if buf[i]! == 10 then nl := some i; break
    match nl with
    | some i =>
        if n < first then go buf (i + 1) (n + 1) acc bytes
        else
          let line := buf.extract pos i
          let bytes := bytes + line.size + 1
          if bytes > windowBytes && !acc.isEmpty then return (acc, n)
          let acc := acc.push (lossy line)
          if n ≥ last then return (acc, n + 1)
          go buf (i + 1) (n + 1) acc bytes
    | none =>
        let more ← h.read 1048576
        if more.isEmpty then return (acc, n)
        go (buf.extract pos buf.size ++ more) 0 n acc bytes
  go rest 0 at_ #[] 0

end LeanFM.LogIndex
