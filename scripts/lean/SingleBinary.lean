import LeanFM.Bundle

/-! Builds dist/leanfm-mcp: leanfm-mcp linked statically, with LeanFM's own read-only files appended
as a bundle (clause selfhost.build.single-binary). Run by make single-binary after lake build
leanfm-mcp: lake env lean --run scripts/lean/SingleBinary.lean

The bundle: for each file, an 8-byte little-endian path length, the UTF-8 path, an 8-byte length and
the bytes; then a 40-byte trailer: LEANFMBUNDLE0001, the entries' start offset (8 bytes,
little-endian) and the 64-bit hash of the entries as 16 hex digits. LeanFM/Bundle.lean reads it. -/

/-- The book is built, not all of it tracked, so it is taken from disk. -/
def book : List String := ["book/main.pdf", "book/main-dark.pdf"]
def roots : List String := ["LeanFM/LLMGenerated", "examples", "projects"]
def skip : String := "LeanFM/LLMGenerated/runs/"

def fail (msg : String) : IO α := do
  IO.eprintln s!"single-binary: {msg}"
  IO.Process.exit 2

def le64 (n : Nat) : ByteArray :=
  ⟨(List.range 8).toArray.map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩

def hex16 (n : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 n.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def run (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  unless out.exitCode == 0 do fail s!"{cmd} failed: {(out.stderr.take 2000).toString}"
  return out.stdout

def bundledFiles : IO (List String) := do
  let out ← run "git" (#["ls-files", "-z", "--"] ++ roots.toArray)
  let mut found := #[]
  for p in out.splitOn "\x00" do
    if !p.isEmpty && !p.startsWith skip && (← System.FilePath.isDir p) == false && (← System.FilePath.pathExists p) then
      found := found.push p
  let files := found.qsort (· < ·) |>.toList
  for r in roots do
    unless files.any (fun f => f == r || f.startsWith (r ++ "/")) do fail s!"nothing tracked under {r}; check the checkout"
  for p in book do
    unless ← System.FilePath.pathExists p do fail s!"{p} is missing; run make book"
  return book ++ files

/-- The link Lake ran for leanfm-mcp, made static: Lean's own glibc sysroot holds shared libraries
only, so the system's static one is used instead. -/
def staticLink (out : String) : IO Unit := do
  let prefix_ := (← run "lean" #["--print-prefix"]).trimAscii.toString
  let rsp := ".lake/build/bin/leanfm-mcp.rsp"
  unless ← System.FilePath.pathExists rsp do fail s!"{rsp} is missing; run lake build leanfm-mcp first"
  let words := ((← IO.FS.readFile rsp).splitOn "\n").map (fun w => ((w.trimAscii.toString.dropWhile (· == '"')).dropEndWhile (· == '"')).toString)
    |>.filter (!·.isEmpty) |>.toArray
  let mut keep := #[]
  let mut i := 0
  while i < words.size do
    let w := words[i]!
    if w == "--sysroot" || (w == "-L" && i + 1 < words.size && (words[i+1]!).contains "glibc") then
      i := i + 2
    else if w == "-Wl,-Bdynamic" || w == "-l:ld.so" || w.endsWith "_nonshared" then
      i := i + 1
    else
      keep := keep.push w
      i := i + 1
  let gccRoot : System.FilePath := "/usr/lib/gcc/x86_64-linux-gnu"
  let mut gcc : Option String := none
  if ← gccRoot.isDir then
    let vers := ((← gccRoot.readDir).map (·.fileName)).qsort (· < ·)
    for v in vers do
      if ← (gccRoot / v / "libgcc.a").pathExists then gcc := some (gccRoot / v).toString
  let args := #["-static", "-fuse-ld=lld", s!"-B{prefix_}/bin", "-o", out] ++ keep ++
    #[s!"-L{prefix_}/lib/lean", s!"-L{prefix_}/lib", "-L/usr/lib/x86_64-linux-gnu"] ++
    (match gcc with | some d => #[s!"-L{d}"] | none => #[]) ++ #["-lunwind"]
  let r ← IO.Process.output { cmd := s!"{prefix_}/bin/clang", args }
  unless r.exitCode == 0 do
    let errs := (r.stderr.splitOn "\n").filter (·.contains "error") |>.take 20
    fail ("the static link failed:\n" ++ "\n".intercalate errs)

def main : IO UInt32 := do
  unless System.Platform.isWindows == false && System.Platform.isOSX == false do
    fail "the static build is made on x86_64 Linux"
  unless ← System.FilePath.pathExists "/usr/lib/x86_64-linux-gnu/libc.a" do
    fail "the static C library /usr/lib/x86_64-linux-gnu/libc.a is missing (Debian/Ubuntu: libc6-dev)"
  let files ← bundledFiles
  IO.FS.createDirAll "dist"
  let exe := "dist/leanfm-mcp.static"
  staticLink exe
  let mut body := ByteArray.empty
  for p in files do
    let name := p.toUTF8
    let data ← IO.FS.readBinFile p
    body := body ++ le64 name.size ++ name ++ le64 data.size ++ data
  let code ← IO.FS.readBinFile exe
  let trailer := LeanFM.Bundle.magic.toUTF8 ++ le64 code.size ++ (hex16 (hash body)).toUTF8
  let out := "dist/leanfm-mcp"
  IO.FS.writeBinFile out (code ++ body ++ trailer)
  IO.FS.removeFile exe
  let _ ← run "chmod" #["755", out]
  IO.println s!"dist/leanfm-mcp: {(code.size + body.size) / 1000000} MB, {files.length} bundled files ({body.size / 1000000} MB); point an MCP client at it with --stdio --through"
  return 0
