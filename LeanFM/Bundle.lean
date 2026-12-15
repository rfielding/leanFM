/-! LeanFM's own read-only files carried at the end of a single executable (selfhost.build.single-binary).
    scripts/lean/SingleBinary.lean appends them: each entry is an 8-byte little-endian path length, the UTF-8
    path, an 8-byte length and the bytes; a 40-byte trailer ends the file: `LEANFMBUNDLE0001`, the
    offset where the entries start (8 bytes, little-endian) and their 64-bit hash as 16 hex digits. -/

namespace LeanFM.Bundle

def magic : String := "LEANFMBUNDLE0001"
def trailerSize : Nat := 40
def marker : String := ".leanfm-bundle"

structure Entry where
  path : String
  data : ByteArray

structure Bundle where
  hash : String
  entries : Array Entry

/-- An 8-byte little-endian number at byte i. -/
def u64le (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldr (fun k acc => acc * 256 + (b.get! (i + k)).toNat) 0

/-- A path the bundle may name: relative, every component a real name. -/
def safePath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && !p.any (fun c => c == '\\' || c == '\x00') &&
    (p.splitOn "/").all fun c => !(c.isEmpty || c == "." || c == "..")

def isHex16 (s : String) : Bool :=
  s.length == 16 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The bundle at the end of an executable's bytes: none when it carries none, an error naming the
    first thing wrong when it carries a damaged or unsafe one. -/
def decode (b : ByteArray) : Except String (Option Bundle) := do
  let n := b.size
  if n < trailerSize then return none
  let t := n - trailerSize
  if String.fromUTF8? (b.extract t (t + 16)) != some magic then return none
  let start := u64le b (t + 16)
  let some hash := String.fromUTF8? (b.extract (t + 24) n)
    | throw "the bundle's hash is not text"
  unless isHex16 hash do throw s!"the bundle's hash {hash.quote} is not 16 hex digits"
  if start > t then throw s!"the bundle starts at {start}, past its trailer at {t}"
  let mut i := start
  let mut out : Array Entry := #[]
  -- every entry takes at least 16 bytes, so this many steps reach the trailer
  for _ in [0 : (t - start) / 16 + 1] do
    if i == t then return some { hash, entries := out }
    if i + 8 > t then throw s!"entry {out.size} runs past the trailer"
    let pl := u64le b i
    if i + 8 + pl + 8 > t then throw s!"entry {out.size}'s path runs past the trailer"
    let some path := String.fromUTF8? (b.extract (i + 8) (i + 8 + pl))
      | throw s!"entry {out.size}'s path is not UTF-8"
    unless safePath path do throw s!"entry {out.size} names the unsafe path {path.quote}"
    let dl := u64le b (i + 8 + pl)
    let d0 := i + 16 + pl
    if d0 + dl > t then throw s!"entry {path.quote} runs past the trailer"
    out := out.push { path, data := b.extract d0 (d0 + dl) }
    i := d0 + dl
  throw "the bundle's entries do not end at its trailer"

/-- A LeanFM checkout: the current directory holds LeanFM's own requirements. -/
def inCheckout : IO Bool :=
  (System.FilePath.mk "LeanFM/LLMGenerated/SelfHosting.lean").pathExists

/-- Write the entries under a temporary sibling, the marker last, and rename it into place. -/
def extract (bundle : Bundle) (dir : System.FilePath) : IO Unit := do
  if ← (dir / marker).pathExists then return
  let tmp : System.FilePath := s!"{dir}.tmp-{← IO.Process.getPID}"
  if ← tmp.pathExists then IO.FS.removeDirAll tmp
  IO.FS.createDirAll tmp
  for e in bundle.entries do
    let f := tmp / e.path
    if let some parent := f.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile f e.data
  IO.FS.writeFile (tmp / marker) bundle.hash
  try IO.FS.rename tmp dir catch err =>
    -- another server finished first: use its complete directory
    if ← (dir / marker).pathExists then IO.FS.removeDirAll tmp else throw err

/-- The last trailerSize bytes of a file, read in chunks so the whole file is never held. -/
def tail (path : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  let mut last := ByteArray.empty
  repeat
    let chunk ← h.read 1048576
    if chunk.isEmpty then break
    let both := last ++ chunk
    last := both.extract (both.size - min both.size trailerSize) both.size
  return last

/-- The hash a trailer names, when the bytes are one. -/
def trailerHash? (t : ByteArray) : Option String :=
  if t.size == trailerSize && String.fromUTF8? (t.extract 0 16) == some magic then
    String.fromUTF8? (t.extract 24 trailerSize) |>.filter isHex16
  else none

/-- Where to serve from: none in a checkout or when the executable carries no bundle; otherwise
    the extracted bundle under $HOME/.cache/leanfm/<hash>. Read once, at startup: only the trailer
    when that directory is already complete, the whole executable only to extract it. -/
def home? : IO (Option System.FilePath) := do
  if ← inCheckout then return none
  let exe ← IO.appPath
  let t ← tail exe
  if t.size < trailerSize || String.fromUTF8? (t.extract 0 16) != some magic then return none
  let some home := (← IO.getEnv "HOME").filter (!·.isEmpty)
    | throw <| IO.userError "HOME is not set, so the bundle has nowhere to be extracted ($HOME/.cache/leanfm)"
  let base := System.FilePath.mk home / ".cache" / "leanfm"
  if let some h := trailerHash? t then
    if ← (base / h / marker).pathExists then return some (base / h)
  match decode (← IO.FS.readBinFile exe) with
  | .error why => throw <| IO.userError s!"the bundle in this executable is refused: {why}"
  | .ok none => return none
  | .ok (some bundle) =>
    let dir := base / bundle.hash
    extract bundle dir
    return some dir

end LeanFM.Bundle
