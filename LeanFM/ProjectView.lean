import Lean
import LeanFM.Artifacts
import LeanFM.Refusal
import LeanFM.CallLimits
import LeanFM.ServerLogs
import LeanFM.RequirementCtl
import LeanFM.Reduce
import LeanFM.LLMGenerated.SelfHosting
import LeanFM.LLMGenerated.McpLogicImplementation
import LeanFM.LLMGenerated.SessionImplementation

/-! The distillation chain of a project, as the session view's navigator shows it: book,
requirements, impl, code (clause selfhost.mcp.session.navigator, decision session-navigator).

Requirements this module is held to:
* positive (AG): every answer names the project, the stage and the file it read, and shows that
  stage of exactly that project.
* negative (never): a write, rename or delete (the book's page cache is in memory); a process other
  than pdfinfo and pdftoppm with fixed arguments on the selected project's PDF, or one that runs
  longer than `renderTimeoutMs` (it is killed).
* negative (never): a project named by anything but a listed name; a read whose real path is outside
  the project's root; a `file` that is not in that project's listing.
* negative (never): a message argument (the conversation happens in the agent, not in the view).
* negative (never): an answer over its bounds (`maxFiles`, `maxFileBytes`,
  `maxImageBytes`, `maxReadBytes`), or longer than `maxAnswerChars`, well under the host's
  100000-character result limit: requirements, code and file text come a page at a time.
* negative (never): served where `enabled` is off.
Tested in LeanFM/MCPTests.lean. -/

namespace LeanFM.ProjectView
open Lean

/-- On exactly where server_logs is: leanfm-mcp --stdio and leanfm-server on 127.0.0.1. One switch,
so they cannot differ. -/
def enabled : IO.Ref Bool := LeanFM.ServerLogs.enabled

def disabledMessage : String :=
  "project_view is off on this host: it is served by leanfm-mcp --stdio and by leanfm-server on 127.0.0.1"

def maxFiles : Nat := 2000
def maxFileBytes : Nat := 256 * 1024
def maxImageBytes : Nat := 48000
def maxReadBytes : Nat := 4 * 1024 * 1024
def maxDepth : Nat := 12
/-- Text and structured content of one answer together, well under the host's 100000. -/
def maxAnswerChars : Nat := 70000
/-- One page of items: at most this many, and at most `pageChars` of JSON (always at least one). -/
def pageItems : Nat := 100
def pageChars : Nat := 40000
/-- A string in an item longer than this is cut, and the item marked cut. -/
def itemChars : Nat := 8000
/-- One page of a file's text, in characters. -/
def textPageChars : Nat := 40000
/-- A page of text is also at most this long once escaped as a JSON string, so a page of quotes and
backslashes cannot push an answer past maxAnswerChars. -/
def textPageJsonChars : Nat := 40000

/-- Where a page starts in what it pages (selfhost.session.dependent): an offset with a proof that it
is within the total, its constructor private, so a page past the end cannot be built and no paging
path can leave the check out. The offset equal to the total is the end, an empty last page. -/
structure Window where
  private mk ::
  offset : Nat
  total : Nat
  within : offset ≤ total

/-- The window at `offset` into `total` items or characters of `what`, or the refusal: an offset past
the end, naming the bound (Refusal overBound, which the server logs as OverBound). -/
def Window.of (what : String) (offset total : Nat) : Except Refusal Window :=
  if h : offset ≤ total then .ok ⟨offset, total, h⟩
  else .error (.overBound s!"offset {offset} is past the end of the {what}: its bound is {total}")

/-- The page of `chars` from the window's offset: at most textPageChars characters and at most
textPageJsonChars once escaped as JSON (cut shorter when escaping grows it), with the offset of the
next page. -/
def pageOfChars (chars : List Char) (w : Window) (budget : Nat := textPageJsonChars) : String × Nat := Id.run do
  let offset := w.offset
  let rest := chars.drop offset
  let mut n := min (min textPageChars budget) rest.length
  let mut text := String.ofList (rest.take n)
  -- each pass cuts the page in proportion to how far over it is; it ends at one character at least
  for _ in [0:20] do
    let esc := (Json.str text).compress.length
    if esc ≤ budget || n ≤ 1 then break
    n := max 1 (n * budget / esc - 1)
    text := String.ofList (rest.take n)
  return (text, offset + n)
def renderTimeoutMs : Nat := 10000
def cacheSize : Nat := 64

def stages : List String := ["book", "requirements", "impl", "code"]

structure Project where
  name : String
  /-- the root as given: "." for LeanFM, projects/<dir> for a child, an absolute path for a project
  outside the checkout (--project) -/
  root : System.FilePath
  /-- the root with symlinks resolved; every read must stay below it -/
  real : System.FilePath
  manifest : Json
  isLeanFM : Bool

/-! ## Projects and the root boundary -/

def projectsDir : System.FilePath := "projects"

/-- LeanFM first, then each immediate child of projects/ with a manifest.json, by display name, then
the projects outside the checkout that --project names. -/
def projects : IO (Array Project) := do
  let leanReal ← IO.FS.realPath "."
  let mut out : Array Project := #[{ name := "LeanFM", root := ".", real := leanReal, manifest := Json.mkObj [], isLeanFM := true }]
  if !(← projectsDir.isDir) then return out
  let entries ← projectsDir.readDir
  let entries := entries.qsort (fun a b => a.fileName < b.fileName)
  for e in entries do
    let root := projectsDir / e.fileName
    if !(← root.isDir) then continue
    let m := root / "manifest.json"
    if !(← m.pathExists) then continue
    let real ← IO.FS.realPath root
    -- a project directory that is a symlink out of projects/ is not a project of this checkout
    unless real.toString.startsWith (leanReal.toString ++ "/") do continue
    let manifest := match Json.parse (← IO.FS.readFile m) with
      | .ok j => j
      | .error _ => Json.mkObj []
    let name := (manifest.getObjValAs? String "display_name").toOption.getD e.fileName
    if out.any (·.name == name) then continue
    out := out.push { name, root, real, manifest, isLeanFM := false }
  -- projects outside the checkout (selfhost.project.external), validated at startup
  for r in ← LeanFM.ProjectRoots.roots.get do
    out := out.push { name := r.name, root := r.root, real := r.real, manifest := r.manifest, isLeanFM := false }
  return out

/-- The real path of `rel` (relative to the project root) when it lies inside the root. -/
def inside (p : Project) (rel : String) : IO (Option System.FilePath) := do
  if rel.isEmpty || rel.startsWith "/" || (rel.splitOn "/").contains ".." || (rel.splitOn "\\").length > 1 then
    return none
  let path := p.root / rel
  if !(← path.pathExists) then return none
  let real ← IO.FS.realPath path
  let r := real.toString
  if r == p.real.toString || r.startsWith (p.real.toString ++ "/") then return some real
  return none

def manifestPath (p : Project) (key fallback : String) : String :=
  (p.manifest.getObjValAs? String key).toOption.getD fallback

/-! ## Implementations (clause selfhost.project.implementations)

A project's manifest may list several implementations of its one specification; the code stage
shows one of them at a time, the default unless the caller names another with impl. -/

structure Impl where
  name : String
  /-- the implementation mapping, e.g. impl/rust/Implementation.lean -/
  mapping : String
  /-- the source directory, e.g. impl/rust/source/ -/
  source : String
deriving Repr

def validImplName (n : String) : Bool :=
  n.length ≥ 1 && n.length ≤ 32 && (n.toList.headD ' ').isLower &&
    n.toList.all (fun c => c.isLower || c.isDigit || c == '_')

/-- The listed implementations with a valid name and source, in manifest order; none for LeanFM
or a project without the list. -/
def implementationsOf (p : Project) : List Impl :=
  if p.isLeanFM then [] else
  match p.manifest.getObjVal? "implementations" with
  | .ok (.arr xs) => xs.toList.filterMap fun x =>
      match (x.getObjValAs? String "name").toOption, (x.getObjValAs? String "source").toOption with
      | some name, some source =>
        if validImplName name then
          some { name, source, mapping := (x.getObjValAs? String "implementation").toOption.getD "" }
        else none
      | _, _ => none
  | _ => []

/-- The manifest's default_implementation when it is listed, else the first listed. -/
def defaultImplementation (p : Project) : Option Impl :=
  let xs := implementationsOf p
  match (p.manifest.getObjValAs? String "default_implementation").toOption.bind (fun d => xs.find? (·.name == d)) with
  | some i => some i
  | none => xs.head?

/-- The implementation an answer shows: the one named by impl, or the default. -/
def chooseImplementation (p : Project) (arg : Option String) : Except String (Option Impl) :=
  let xs := implementationsOf p
  match arg with
  | none => .ok (defaultImplementation p)
  | some n =>
    if xs.isEmpty then .error s!"{p.name} lists no implementations; impl is only for a project whose manifest lists them"
    else match xs.find? (·.name == n) with
      | some i => .ok (some i)
      | none => .error s!"impl must be one of {", ".intercalate (xs.map (·.name))}"

/-! ## Reading -/

def decodeLossy (bytes : ByteArray) : String := LeanFM.ServerLogs.decodeLossy bytes

/-- At most the first `limit` bytes of a file, and whether there was more. -/
def headBytes (path : System.FilePath) (limit : Nat) : IO (ByteArray × Bool) := do
  let h ← IO.FS.Handle.mk path .read
  let mut buf := ByteArray.empty
  repeat
    if buf.size > limit then break
    let chunk ← h.read 1048576
    if chunk.isEmpty then break
    buf := buf ++ chunk
  if buf.size > limit then return (buf.extract 0 limit, true)
  return (buf, false)

private def b64alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def base64Encode (bytes : ByteArray) : String := Id.run do
  let mut out := ""
  let mut i := 0
  while i < bytes.size do
    let a := bytes[i]!.toNat
    let b := if i + 1 < bytes.size then bytes[i + 1]!.toNat else 0
    let c := if i + 2 < bytes.size then bytes[i + 2]!.toNat else 0
    out := out.push b64alphabet[a >>> 2]!
    out := out.push b64alphabet[((a &&& 3) <<< 4) ||| (b >>> 4)]!
    out := out.push (if i + 1 < bytes.size then b64alphabet[((b &&& 15) <<< 2) ||| (c >>> 6)]! else '=')
    out := out.push (if i + 2 < bytes.size then b64alphabet[c &&& 63]! else '=')
    i := i + 3
  return out

def cut (s : String) (n : Nat) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ " …"

/-! ## Walking a project's files -/

def skipDirs : List String := [".git", ".lake", ".cache", "node_modules", "dist", "build", "__pycache__", ".venv"]

def sourceExtensions : List String :=
  ["lean", "ts", "tsx", "js", "py", "go", "sh", "html", "css", "proto", "leanfm", "protocol", "rs", "c", "h", "java", "md", "json", "toml"]

def protocolExtensions : List String := ["leanfm", "protocol"]

/-- Files below `start` (relative to the project root) with one of `exts`, sorted, at most
`maxFiles`; symlinks out of the root are left out. LeanFM's walk leaves out projects/. -/
partial def walk (p : Project) (start : String) (exts : List String) (extraSkip : List String := []) : IO (Array String × Bool) := do
  let found ← IO.mkRef (#[] : Array String)
  let full ← IO.mkRef false
  let rec go (rel : String) (depth : Nat) : IO Unit := do
    if depth > maxDepth || (← full.get) then return
    let dir := if rel.isEmpty then p.root else p.root / rel
    let entries ← try dir.readDir catch _ => pure #[]
    for e in entries.qsort (fun a b => a.fileName < b.fileName) do
      if (← full.get) then return
      let name := e.fileName
      let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
      if (← e.path.isDir) then
        if skipDirs.contains name || name.startsWith "." || extraSkip.contains childRel then continue
        -- a directory reached through a symlink out of the root is not walked
        if (← inside p childRel).isNone then continue
        go childRel (depth + 1)
      else
        let ext := (System.FilePath.mk name).extension.getD ""
        if !exts.contains ext then continue
        if (← inside p childRel).isNone then continue
        let n := (← found.get).size
        if n ≥ maxFiles then full.set true; return
        found.modify (·.push childRel)
  go start 0
  return (← found.get, ← full.get)

/-! ## book -/

/-- A child process with fixed arguments, no shell, killed after `timeoutMs`. -/
def runBounded (cmd : String) (args : Array String) (timeoutMs : Nat := renderTimeoutMs) :
    IO (Except String (UInt32 × ByteArray × String)) := do
  let child ← IO.Process.spawn { cmd, args, stdin := .null, stdout := .piped, stderr := .piped }
  -- drained while it runs, so a full pipe never stalls it
  let out ← IO.asTask child.stdout.readBinToEnd
  let err ← IO.asTask child.stderr.readToEnd
  let start ← IO.monoMsNow
  let mut code : Option UInt32 := none
  repeat
    code ← child.tryWait
    if code.isSome then break
    if (← IO.monoMsNow) - start > timeoutMs then
      child.kill
      let _ ← child.wait
      return .error s!"{cmd} ran longer than {timeoutMs / 1000} s and was stopped"
    IO.sleep 5
  let bytes ← match out.get with | .ok b => pure b | .error e => throw e
  let text ← match err.get with | .ok t => pure t | .error _ => pure ""
  return .ok (code.getD 1, bytes, text)

/-- Rendered pages and page counts, keyed by the PDF's real path, modification time and page;
memory only, at most `cacheSize` entries, the oldest dropped first. -/
initialize pageCache : IO.Ref (Array (String × Json)) ← IO.mkRef #[]

def cacheGet (key : String) : IO (Option Json) := do
  return ((← pageCache.get).find? (·.1 == key)).map (·.2)

def cachePut (key : String) (v : Json) : IO Unit :=
  pageCache.modify fun c =>
    let c := (c.filter (·.1 != key)).push (key, v)
    if c.size > cacheSize then c.extract (c.size - cacheSize) c.size else c

/-- The renders tried for a page, in order, until one fits `maxImageBytes`: as wide as the view
shows a page, then smaller and as JPEG. -/
def ladder : List (String × Array String) :=
  [("image/png", #["-png", "-scale-to", "900"]),
   ("image/jpeg", #["-jpeg", "-jpegopt", "quality=70", "-scale-to", "900"]),
   ("image/jpeg", #["-jpeg", "-jpegopt", "quality=60", "-scale-to", "760"]),
   ("image/jpeg", #["-jpeg", "-jpegopt", "quality=55", "-scale-to", "640"]),
   ("image/jpeg", #["-jpeg", "-jpegopt", "quality=45", "-scale-to", "520"])]

def book (p : Project) (page : Nat) (dark : Bool) : IO (Except String Json) := do
  let rel := if dark then manifestPath p "dark_book" "book/main-dark.pdf" else manifestPath p "book" "book/main.pdf"
  let some path ← inside p rel
    | do
        -- a missing PDF whose source is missing too has not been written, not merely not built
        let src := manifestPath p "book_source" "book/main.tex"
        let written := (← inside p src).isSome
        return .ok <| Json.mkObj [("stage", "book"), ("file", rel), ("found", false), ("source", src), ("written", written),
          ("reason", if written then s!"{p.name} has no {rel} yet: build the book from {src} with make book"
            else s!"{p.name} has no book: neither {rel} nor its source {src} exists, so the book has not been written yet")]
  let md ← path.metadata
  let stamp := s!"{path}|{md.modified.sec}.{md.modified.nsec}"
  let pages ← match ← cacheGet (stamp ++ "|pages") with
    | some (.num n) => pure n.mantissa.toNat
    | _ =>
      let info ← try runBounded "pdfinfo" #[path.toString]
        catch _ => return .error "pdfinfo is not installed (poppler-utils): it is needed to count the book's pages"
      let (code, info, err) ← match info with | .ok r => pure r | .error e => return .error e
      if code != 0 then return .error s!"pdfinfo could not read {rel}: {cut err 400}"
      let pagesLine := ((decodeLossy info).splitOn "\n").find? (·.startsWith "Pages:")
      let n := (pagesLine.map (fun l => ((l.drop 6).toString.trimAscii.toString).toNat?)).join.getD 0
      if n == 0 then return .error s!"pdfinfo found no pages in {rel}"
      cachePut (stamp ++ "|pages") (toJson n)
      pure n
  let page := max 1 (min page pages)
  let key := s!"{stamp}|{page}"
  let base := Json.mkObj [("stage", "book"), ("file", rel), ("found", true), ("dark", dark),
    ("page", page), ("pages", pages)]
  if let some image ← cacheGet key then
    return .ok (base.setObjVal! "image" image |>.setObjVal! "cached" true)
  let mut renders := 0
  for (mime, opts) in ladder do
    renders := renders + 1
    let args := opts ++ #["-singlefile", "-f", toString page, "-l", toString page, path.toString]
    let r ← try runBounded "pdftoppm" args
      catch _ => return .error "pdftoppm is not installed (poppler-utils): it is needed to show the book's pages"
    let (code, img, err) ← match r with
      | .ok r => pure r
      | .error e => return .error s!"page {page} of {rel}: {e}"
    if code != 0 then return .error s!"pdftoppm could not render page {page} of {rel}: {cut err 400}"
    if img.size ≤ maxImageBytes then
      let image := Json.mkObj [("mimeType", Json.str mime), ("data", Json.str (base64Encode img)),
        ("renders", toJson renders)]
      cachePut key image
      return .ok (base.setObjVal! "image" image |>.setObjVal! "cached" false)
  return .error s!"page {page} of {rel} does not fit in {maxImageBytes} bytes even at the smallest of {ladder.length} renders"

/-! ## Pages of items -/

/-- Every string longer than `itemChars` cut to that length; whether any was. -/
partial def cutStrings (j : Json) : Json × Bool :=
  match j with
  | .str t => if t.length > itemChars then (Json.str ((t.take itemChars).toString ++ " …"), true) else (j, false)
  | .arr a =>
    let xs := a.map cutStrings
    (Json.arr (xs.map (·.1)), xs.any (·.2))
  | .obj kvs =>
    let xs := kvs.toArray.map fun (k, v) => (k, cutStrings v)
    (Json.mkObj (xs.toList.map fun (k, (v, _)) => (k, v)), xs.any (·.2.2))
  | _ => (j, false)

def fitItem (j : Json) : Json :=
  if j.compress.length ≤ itemChars then j else
  let (c, any) := cutStrings j
  if any then match c with | .obj _ => c.setObjVal! "cut" true | _ => c else c

/-- One page of `items` from `offset`: at most `pageItems` items and `pageChars` characters of
JSON, at least one item; with the offset of the next page (null on the last). -/
def pageOf (items : Array Json) (w : Window) : Json := Id.run do
  let offset := w.offset
  let mut out : Array Json := #[]
  let mut size := 0
  let mut i := offset
  while i < items.size && out.size < pageItems do
    let it := fitItem items[i]!
    let n := it.compress.length
    if !out.isEmpty && size + n > pageChars then break
    out := out.push it
    size := size + n
    i := i + 1
  return Json.mkObj [("offset", offset), ("total", items.size), ("next", if i < items.size then toJson i else Json.null),
    ("items", Json.arr out)]

/-! ## requirements -/

def proofFormula (mode : RequiredProofMode) (predicate : String) : String × String :=
  match mode with
  | .never => ("never", s!"AG ¬({predicate})")
  | .always => ("always", s!"AG ({predicate})")
  | .eventually => ("eventually", s!"AF ({predicate})")
  | .possibly => ("possibly", s!"EF ({predicate})")

def formula (mode : PropertyMode) (expression : String) : String :=
  match mode with
  | .always => s!"AG ({expression})"
  | .eventually => s!"AF ({expression})"
  | .never => s!"AG ¬({expression})"
  | .preparedFor => s!"EF ({expression})"

/-- LeanFM's own tasks: SelfHosting.spec, its properties and required proofs as CTL. Its tasks carry no
where_ constraints, so each task's list of them is empty. -/
def leanfmTasks : Json :=
  let spec := LeanFM.LLMGenerated.SelfHosting.spec
  Json.arr <| spec.tasks.toArray.map fun task =>
    let transitions := task.transitions.toArray.map fun t =>
      let m := spec.messages.find? (·.name == t.message)
      Json.mkObj [("src", t.src), ("dst", t.dst), ("message", t.message),
        ("source_actor", (m.map (·.src)).getD ""), ("destination_actor", (m.map (·.dst)).getD "")]
    let properties := (spec.properties.filter (·.task == task.id)).toArray.map fun pr =>
      Json.mkObj [("name", pr.name), ("mode", propertyModeName pr.mode), ("expression", pr.expression),
        ("formula", formula pr.mode pr.expression), ("origin", "SelfHosting.spec property")]
    let proofs := (spec.requiredProofs.filter (·.task == task.id)).toArray.map fun pr =>
      let (mode, f) := proofFormula pr.mode pr.predicate
      Json.mkObj [("name", pr.name), ("mode", mode), ("expression", pr.predicate),
        ("formula", f), ("origin", "SelfHosting.spec required proof")]
    Json.mkObj [("id", task.id), ("title", task.title), ("actors", toJson task.actors),
      ("states", task.states.length), ("transitions", Json.arr transitions),
      ("properties", Json.arr (properties ++ proofs)), ("constraints", Json.arr #[])]

def leanfmClauses : Json :=
  Json.arr <| LeanFM.LLMGenerated.SelfHosting.clauses.toArray.map fun c =>
    Json.mkObj [("id", c.id), ("area", c.area), ("status", c.status), ("requirement", c.requirement)]

/-- A project's spec/tasks.json, keeping only the fields the view shows. -/
def projectTasks (j : Json) : Json :=
  let keep (o : Json) (ks : List String) : Json :=
    Json.mkObj (ks.filterMap fun k => match o.getObjVal? k with | .ok v => some (k, v) | .error _ => none)
  let tasks := ((j.getObjValD "tasks").getArr?).toOption.getD #[]
  Json.arr <| tasks.map fun t =>
    let states := ((t.getObjValD "states").getArr?).toOption.getD #[]
    let arr (k : String) := ((t.getObjValD k).getArr?).toOption.getD #[]
    keep t ["id", "title", "actors"] |>.setObjVal! "states" (toJson states.size)
      |>.setObjVal! "transitions" (Json.arr ((arr "transitions").map (keep · ["src", "dst", "message", "source_actor", "destination_actor"])))
      |>.setObjVal! "properties" (Json.arr ((arr "properties").map (keep · ["name", "mode", "expression", "formula", "origin"])))
      |>.setObjVal! "constraints" (Json.arr ((arr "constraints").map (keep · ["id", "predicate", "formula", "origin"])))

def protocolFiles (p : Project) : IO (Array String × Bool) :=
  walk p "" protocolExtensions (if p.isLeanFM then ["projects"] else [])

def readTasks (p : Project) (rel : String) : IO (Except String Json) := do
  match ← inside p rel with
  | none => return .ok (Json.arr #[])
  | some path =>
    let (bytes, over) ← headBytes path maxReadBytes
    if over then return .error s!"{rel} is larger than {maxReadBytes / 1048576} MiB"
    match Json.parse (decodeLossy bytes) with
    | .error e => return .error s!"{rel} is not JSON: {cut e 200}"
    | .ok j => return .ok (projectTasks j)

def sections : List String := ["tasks", "requirements", "implementations", "table", "clauses", "protocols", "transitions", "properties", "constraints"]

def arrOf (j : Json) (k : String) : Array Json := ((j.getObjValD k).getArr?).toOption.getD #[]

/-- A task without its lists: what the tasks section pages. -/
def taskSummary (t : Json) : Json :=
  Json.mkObj [("id", t.getObjValD "id"), ("title", t.getObjValD "title"), ("actors", t.getObjValD "actors"),
    ("states", t.getObjValD "states"), ("transitions", (arrOf t "transitions").size),
    ("properties", (arrOf t "properties").size), ("constraints", (arrOf t "constraints").size)]

/-- The specification's own files, shown as text: LeanFM's self-hosting requirements and their
protobuf; for a project, its manifest's requirements and protobuf files, when they exist. -/
def specFiles (p : Project) : IO (List String) := do
  let candidates := if p.isLeanFM then ["LeanFM/LLMGenerated/SelfHosting.lean", "LeanFM/LLMGenerated/SelfHosting.proto"]
    else [manifestPath p "requirements" "spec/Requirements.lean", manifestPath p "protobuf" "spec/Requirements.proto"]
  let mut out := []
  for f in candidates do
    if (← inside p f).isSome && !out.contains f then out := out ++ [f]
  return out

/-- A page of one file's text from a character offset: text, offset, total, next and cut. -/
def textPage (p : Project) (f : String) (offset : Nat) : IO (Except Refusal Json) := do
  let some path ← inside p f | return .error "file must stay inside the project root"
  let (bytes, over) ← headBytes path maxFileBytes
  let chars := (decodeLossy bytes).toList
  let w ← match Window.of "text" offset chars.length with | .ok w => pure w | .error r => return .error r
  let (text, next) := pageOfChars chars w
  return .ok <| Json.mkObj [("path", f), ("text", text), ("offset", offset), ("total", chars.length),
    ("next", if next < chars.length then toJson next else Json.null), ("cut", over)]

/-- The specification's primary protocol, the one the spec stage opens in the explorer: for LeanFM
its own protocol; for a project the manifest's protocol when listed, else the first listed protocol
file under spec/, else the first listed; none without protocol files. -/
def primaryProtocol (p : Project) (protocols : Array String) : Option String :=
  let listed (f : String) : Option String := if protocols.contains f then some f else none
  if p.isLeanFM then listed "LeanFM/LLMGenerated/LeanFM.leanfm" <|> protocols[0]?
  else
    ((p.manifest.getObjValAs? String "protocol").toOption.bind listed)
      <|> protocols.find? (·.startsWith "spec/") <|> protocols[0]?

/-! ### Requirement and implementation lists
(clauses selfhost.requirements.list, .map and selfhost.implementations.map; decision requirement-maps) -/

/-- At most this many protocol files are read for their maps, and logs of at most this many bytes. -/
def maxMapFiles : Nat := 200
def maxLogBytes : Nat := 1048576

/-- A protocol file with its requirements map and implementation blocks, read once. -/
structure MapFile where
  path : String
  text : String
  defs : List String
  reqMap : List (String × LeanFM.Session.Text.Pointer)
  /-- each short name with its requirement's sentence -/
  reqShort : List (String × String) := []
  impls : List LeanFM.Session.Text.ImplDef

/-- A protocol file an entry names, read whole: only a relative .leanfm or .protocol path the
project lists, through `inside`, at most `maxFileBytes` and `textPageChars` characters. -/
def readProtocolText (p : Project) (protocols : Array String) (f : String) : IO (Except String String) := do
  unless LeanFM.LLMGenerated.SelfHosting.protocolPathOk f && protocols.contains f do
    return .error s!"{f} is not one of the {p.name} protocol files"
  let some path ← inside p f | return .error s!"{f} is not inside the project root"
  let (bytes, over) ← headBytes path maxFileBytes
  let text := decodeLossy bytes
  if over || text.length > textPageChars then return .error s!"{f} is larger than {textPageChars} characters"
  return .ok text

/-- The protocol files a project's lists come from: for LeanFM its specification directory
LeanFM/LLMGenerated/ (an example elsewhere is not one of LeanFM's requirements); for another
project every listed protocol file. -/
def specProtocols (p : Project) (protocols : Array String) : Array String :=
  if p.isLeanFM then protocols.filter (·.startsWith "LeanFM/LLMGenerated/") else protocols

/-- The files among `protocols` that carry a requirements map or an implementation block, and an
error row for each such file that does not read. -/
def readMapFiles (p : Project) (protocols : Array String) : IO (Array MapFile × Array Json) := do
  let mut files := #[]
  let mut errs := #[]
  for f in protocols.toList.take maxMapFiles do
    let .ok text ← readProtocolText p protocols f | continue
    unless (text.splitOn "requirements {").length > 1 || (text.splitOn "implementation ").length > 1 do continue
    match LeanFM.Session.Text.readMaps text with
    | .error e =>
      errs := errs.push (Json.mkObj [("list", "requirements"), ("id", Json.str f), ("file", Json.str f), ("kind", "error"),
        ("viewer", "text"), ("text", Json.str e)])
    | .ok (defs, acc) =>
      if acc.reqMap.isNone && acc.impls.isEmpty then continue
      files := files.push { path := f, text, defs := defs.map (·.name), reqMap := (acc.reqMap.getD #[]).toList, reqShort := acc.reqShort.toList, impls := acc.impls.toList }
  return (files, errs)

open LeanFM.Session.Text in
def pointerFields : Pointer → List (String × Json)
  | .protocol n => [("kind", "protocol"), ("name", Json.str n), ("viewer", "explore")]
  | .formula n φ => [("kind", "formula"), ("name", Json.str n), ("formula", Json.str φ), ("viewer", "ctl")]
  | .allowing n φ ds ψ => [("kind", "allowing"), ("name", Json.str n), ("formula", Json.str φ), ("allowing", toJson ds), ("assuming", Json.str ψ), ("viewer", "ctl")]
  | .allows n ds ψ => [("kind", "allows"), ("name", Json.str n), ("allowing", toJson ds), ("assuming", Json.str ψ), ("viewer", "text")]
  | .sorry_ note => [("kind", "sorry"), ("text", Json.str note), ("viewer", "text")]
  | .signal c start => [("kind", "signal"), ("claim", Json.str c), ("from", Json.str start), ("viewer", "text")]
  | .follows n a rs => [("kind", "follows"), ("name", Json.str n), ("api", Json.str a), ("roles", toJson rs), ("viewer", "text")]

/-- The requirement list, unchecked: every map entry with its file, then (LeanFM) every clause as sorry. -/
def requirementRows (p : Project) (files : Array MapFile) (errs : Array Json) (withClauses : Bool := true) : Array Json :=
  let shortOf (mf : MapFile) (n : String) : Option String := (mf.reqShort.find? (·.2 == n)).map (·.1)
  -- a clause id as an identifier: its hyphens written as underscores
  let asIdent (id : String) : String := id.replace "-" "_"
  let clauseOf (s : String) : Option String := (LeanFM.LLMGenerated.SelfHosting.clauses.find? (asIdent ·.id == s)).map (·.id)
  let fromMaps := files.toList.flatMap fun mf => mf.reqMap.map fun (n, ptr) =>
    let short := shortOf mf n
    -- a short name that is a clause id says which clause the entry formalizes (selfhost.requirements.map)
    let formal : List (String × Json) := match short with
      | some s => [("short", Json.str s)] ++ (match clauseOf s with
          | some c => if p.isLeanFM then [("formalizes", Json.str c)] else []
          | none => [])
      | none => []
    Json.mkObj (([("list", Json.str "requirements"), ("id", Json.str n), ("file", Json.str mf.path)] : List (String × Json)) ++ formal ++ pointerFields ptr)
  let formalized := files.toList.flatMap fun mf => mf.reqShort.map (·.1)
  let clauses := if p.isLeanFM && withClauses then (LeanFM.LLMGenerated.SelfHosting.clauses.filter (fun c => !formalized.contains (asIdent c.id))).map fun c =>
      Json.mkObj [("list", "requirements"), ("id", Json.str c.id), ("kind", "sorry"), ("clause", true), ("area", Json.str c.area),
        ("declared", Json.str c.status), ("text", Json.str c.requirement), ("viewer", "text")]
    else []
  errs ++ (fromMaps ++ clauses).toArray

open LeanFM.Session.Text in
/-- The implementation list, unchecked: per block, its refinements, entries and hints. -/
def implementationRows (files : Array MapFile) : Array Json := Id.run do
  let mut out := #[]
  for mf in files do
    for d in mf.impls do
      let base : List (String × Json) := [("list", "implementations"), ("impl", Json.str d.name), ("file", Json.str mf.path), ("of", Json.str d.of)]
      for (P, Q) in d.refines do
        out := out.push (Json.mkObj (base ++ [("id", Json.str s!"refines {P} by {Q}"), ("kind", "refines"), ("from", Json.str P),
          ("by", Json.str Q), ("viewer", "text")]))
      for (k, ev) in d.entries do
        let fields : List (String × Json) := match ev with
          | .conform log => [("kind", "conform"), ("log", Json.str log), ("viewer", "text")]
          | .test t => [("kind", "test"), ("test", Json.str t), ("viewer", "text")]
          | .proof t => [("kind", "proof"), ("theorem", Json.str t), ("viewer", "text")]
          | .purity t => [("kind", "pure"), ("function", Json.str t), ("viewer", "text")]
          | .readonly t => [("kind", "readonly"), ("function", Json.str t), ("viewer", "text")]
          | .samples f => [("kind", "samples"), ("samples", Json.str f), ("viewer", "text")]
          | .reduced prog log => [("kind", "reduced"), ("program", Json.str prog), ("log", Json.str log), ("viewer", "text")]
          | .conjecture t => [("kind", "conjecture"), ("statement", Json.str t), ("viewer", "text")]
          | .pointer ptr => pointerFields ptr
        out := out.push (Json.mkObj (base ++ [("id", Json.str k)] ++ fields))
      for (h, i) in d.hints.zipIdx do
        out := out.push (Json.mkObj (base ++ [("id", Json.str s!"hint {i + 1}"), ("kind", "hint"), ("text", Json.str h), ("viewer", "text")]))
  return out

/-- The file an implementation's `of` names: Module.Name is Module/Name.leanfm or .protocol, listed,
and not the implementation's own file. -/
def resolveOf (files : Array MapFile) (protocols : Array String) (self ofName : String) : Except String MapFile := do
  let base := "/".intercalate (ofName.splitOn ".")
  let some path := [base ++ ".leanfm", base ++ ".protocol"].find? protocols.contains
    | throw s!"of {ofName}: no protocol file {base}.leanfm is listed"
  if path == self then throw s!"of {ofName}: an implementation does not implement its own file"
  let some mf := files.find? (·.path == path) | throw s!"of {ofName}: {path} has no requirements map"
  return mf

/-- A run's scope from the processes that wrote its events (selfhost.requirements.standing): one
writer is a unit test, two or more an integration test, none says neither. -/
def runScope (log : Except String Json) : List (String × Json) :=
  match log with
  | .error _ => []
  | .ok evs =>
    let actors := (((evs.getArr?).toOption.getD #[]).toList.filterMap fun e =>
      match e.getObjValAs? String "actor" with | .ok a => if a.isEmpty then none else some a | .error _ => none).eraseDups
    let scope := if actors.length ≥ 2 then "integration" else if actors.length == 1 then "unit" else "unstated"
    [("scope", Json.str scope), ("processes", toJson actors.length)]

/-- A log named by `conform`: relative, inside the root, at most `maxLogBytes`; a JSON array of
events or one event per line. -/
def readLog (p : Project) (f : String) : IO (Except String Json) := do
  let parts := f.splitOn "/"
  if f.isEmpty || f.startsWith "/" || parts.contains ".." || parts.contains "" then
    return .error s!"conform {f}: a log is a relative path inside the project root"
  let some path ← inside p f | return .error s!"conform {f}: no such log inside the project root"
  let (bytes, over) ← headBytes path maxLogBytes
  if over then return .error s!"conform {f}: the log is over {maxLogBytes} bytes"
  let text := decodeLossy bytes
  match Json.parse text with
  | .ok (.arr a) => return .ok (Json.arr a)
  | .ok j => match j.getObjVal? "events" with
    | .ok e => return .ok e
    | .error _ => return .error s!"conform {f}: expected a JSON array of events"
  | .error _ =>
    let lines := (text.splitOn "\n").filter (!·.trimAscii.isEmpty)
    match lines.mapM Json.parse with
    | .ok evs => return .ok (Json.arr evs.toArray)
    | .error e => return .error s!"conform {f}: neither a JSON array nor one event per line: {cut e 200}"

/-- The samples a signal requirement's `samples` entry names (selfhost.requirements.signal): read as a
conform log is (relative, inside the root, bounded), answered as the argument check_signal takes:
samples for a JSON array, log for event lines. -/
def readSamples (p : Project) (f : String) : IO (Except String (String × Json)) := do
  let parts := f.splitOn "/"
  if f.isEmpty || f.startsWith "/" || parts.contains ".." || parts.contains "" then
    return .error s!"samples {f}: samples are a relative path inside the project root"
  let some path ← inside p f | return .error s!"samples {f}: no such file inside the project root"
  let (bytes, over) ← headBytes path maxLogBytes
  if over then return .error s!"samples {f}: the file is over {maxLogBytes} bytes"
  let text := decodeLossy bytes
  match Json.parse text with
  | .ok (.arr a) => return .ok ("samples", Json.arr a)
  | .ok _ => return .error s!"samples {f}: expected a JSON array of samples or event lines"
  | .error _ => return .ok ("log", Json.str text)

/-- The samples a `reduced "program" over "log"` entry names (selfhost.requirements.signal-reduced): the
program and the log read as a samples file is (relative, inside the root, bounded), the program run over
the log's events, its last output answered as check_signal's samples, with a reading of where they came from. -/
def readReduced (p : Project) (prog log : String) : IO (Except String (String × Json) × String) := do
  let bad (f : String) := let parts := f.splitOn "/"; f.isEmpty || f.startsWith "/" || parts.contains ".." || parts.contains ""
  let fail (e : String) : IO (Except String (String × Json) × String) := pure (.error s!"reduced {prog} over {log}: {e}", "")
  if bad prog || bad log then return ← fail "the program and the log are relative paths inside the project root"
  let some progPath ← inside p prog | return ← fail s!"no program {prog} inside the project root"
  if ← progPath.isDir then return ← fail s!"{prog} is a directory, not a program"
  let (pb, pover) ← headBytes progPath maxLogBytes
  if pover then return ← fail s!"the program is over {maxLogBytes} bytes"
  let raw ← match ← readLog p log with
    | .ok (.arr a) => pure a
    | .ok _ => return ← fail "the log holds no events"
    -- readLog names a conform entry's log; here the entry is this one
    | .error e => return ← fail ((e.dropPrefix s!"conform {log}: ").toString)
  match Reduce.reducedSamples (decodeLossy pb) raw with
  | .ok (n, s) => return (.ok ("samples", s), s!"{n} sample{if n == 1 then "" else "s"} from {prog} over {log} ({raw.size} events)")
  | .error e => fail e

/-- proofs.json beside an implementation file (selfhost.requirements.proofs): what scripts/lean/ProofCheck.lean
found for each theorem the file's proof entries name. Read only; none when it is not there. -/
def readProofs (p : Project) (implFile : String) : IO (Option Json) := do
  let dir := "/".intercalate ((implFile.splitOn "/").dropLast)
  let f := if dir.isEmpty then "proofs.json" else dir ++ "/proofs.json"
  let some path ← inside p f | return none
  let (bytes, over) ← headBytes path maxLogBytes
  if over then return none
  return (Json.parse (decodeLossy bytes)).toOption

open LeanFM.Session.Text LeanFM.RequirementCtl in
/-- Check one row: a requirement converted to CTL and decided, or an implementation entry against
the requirements its block imports. Evidence rows also carry the computed status. -/
def checkRow (p : Project) (protocols : Array String) (files : Array MapFile) (row : Json) : IO Json := do
  let g (k : String) := (row.getObjValAs? String k).toOption.getD ""
  let kind := g "kind"
  let put (c : Checked) (extra : List (String × Json) := []) : Json :=
    (c.toFields ++ extra).foldl (fun acc (k, v) => acc.setObjVal! k v) row
  let fileOf (path : String) := files.find? (·.path == path)
  let ptr : Option Pointer := match kind with
    | "protocol" => some (.protocol (g "name")) | "formula" => some (.formula (g "name") (g "formula"))
    | "allowing" => some (.allowing (g "name") (g "formula") (((row.getObjValD "allowing").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)) (g "assuming"))
    | "allows" => some (.allows (g "name") (((row.getObjValD "allowing").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)) (g "assuming"))
    | "sorry" => some (.sorry_ (g "text")) | "signal" => some (.signal (g "claim") (g "from"))
    | "follows" => some (.follows (g "name") (g "api") (((row.getObjValD "roles").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)))
    | _ => none
  if kind == "error" then return put (failed (g "text"))
  if g "list" == "requirements" then
    match ptr, fileOf (g "file") with
    | some (.sorry_ t), _ => return put (sorryChecked (if (row.getObjValD "clause") == Json.bool true then "" else t))
    | some x, some mf => return put (← checkPointerKept mf.text x)
    | _, _ => return put (failed "the entry's file is not read")
  -- an implementation row
  let some own := fileOf (g "file") | return put (failed "the implementation's file is not read")
  match resolveOf files protocols own.path (g "of") with
  | .error e => return put (failed e)
  | .ok imp =>
    let textFor (n : String) : Option String :=
      if own.defs.contains n then some own.text else if imp.defs.contains n then some imp.text else none
    -- evidence is keyed by the requirement's sentence or its short name
    let key := ((imp.reqShort.lookup (g "id")).getD (g "id"))
    let req := imp.reqMap.lookup key
    match kind with
    | "hint" => return put hintChecked
    | "refines" =>
      let P := g "from"
      let Q := g "by"
      unless imp.defs.contains P do return put (failed s!"refines {P}: {imp.path} defines no protocol {P}")
      let some qt := textFor Q | return put (failed s!"refines by {Q}: no protocol {Q} here or in {imp.path}")
      -- an allowing entry over P is a formula requirement over P too, re-checked over Q with its drops
      let overPD := imp.reqMap.filterMap fun (n, x) => match x with
        | .formula q φ => if q == P then some (n, φ, ([] : List String), "") else none
        | .allowing q φ ds ψ => if q == P then some (n, φ, ds, ψ) else none
        | _ => none
      let overP := overPD.map fun (n, φ, _, _) => (n, φ)
      let results ← overPD.mapM fun (n, φ, ds, ψ) => do
        pure (n, φ, ← checkPointerKept qt (if ds.isEmpty then .formula Q φ else .allowing Q φ ds ψ))
      let bad := results.filter (·.2.2.failing)
      let compiled : Compiled := { name := Q, ruleCount := overP.length, formulas := (overP.take shownRules) }
      if bad.isEmpty then
        let reading := s!"{Q} keeps all {overP.length} formula requirements over {P}"
        return put { verdict := "refines", met := true, ctl := some compiled, reading }
      else
        let reading := s!"{Q} breaks {bad.length} of {overP.length} formula requirements over {P}: " ++ ", ".intercalate (bad.map (·.1))
        return put { verdict := "broken", failing := true, ctl := some compiled, reading }
    | _ =>
      match req with
      | some rp =>
        -- evidence for an imported requirement, with the computed status
        let rc ← checkPointerKept imp.text rp
        let ev ← match kind with
          | "conform" => do
            let log ← readLog p (g "log")
            pure (checkConform imp.text rp log)
          | "proof" => do pure (proofChecked (g "theorem") (← readProofs p (g "file")))
          | "pure" => do pure (pureChecked (g "function") (← readProofs p (g "file")))
          | "readonly" => do pure (pureChecked (g "function") (← readProofs p (g "file")) (kind := "readonly"))
          | "samples" => do
            match rp with
            | .signal c start => pure (signalChecked c start (← readSamples p (g "samples")))
            | _ => pure (failed s!"samples {g "samples"}: \"{key}\" is not a signal requirement; samples answer only a signal claim")
          | "reduced" => do
            match rp with
            | .signal c start =>
              let (input, origin) ← readReduced p (g "program") (g "log")
              let ch := signalChecked c start input
              pure (if origin.isEmpty then ch else { ch with reading := s!"{origin}: {ch.reading}" })
            | _ => pure (failed s!"reduced {g "program"}: \"{key}\" is not a signal requirement; a reduced curve answers only a signal claim")
          | "test" => pure (testChecked (g "test"))
          | "conjecture" => pure (conjectureChecked (g "statement"))
          | "sorry" => pure (sorryChecked (g "text"))
          | _ => pure (failed s!"\"{key}\" is a requirement of {imp.path}: answer it with evidence (conform or sorry), not with CTL of its own")
        -- what kind of test the run is, from the processes that wrote it (selfhost.requirements.standing)
        let scope ← match kind with
          | "conform" => do pure (runScope (← readLog p (g "log")))
          | "test" => pure [("scope", Json.str "unit")]
          | _ => pure []
        return put ev (([("evidence", Json.bool true), ("status", Json.str (status rc (some ev)))] : List (String × Json)) ++ scope)
      | none =>
        match kind, ptr with
        | "conform", _ | "test", _ | "proof", _ | "pure", _ | "readonly", _ | "samples", _ | "reduced", _ | "conjecture", _ => return put (failed s!"\"{key}\" is not a requirement of {imp.path}")
        | _, some x =>
          match pointerProtocol x with
          | none => return put (sorryChecked (g "text"))
          | some n =>
            let some t := textFor n | return put (failed s!"no protocol {n} in {own.path} or {imp.path}")
            return put (← checkPointerKept t x)
        | _, _ => return put (failed s!"unknown entry kind {kind}")

/-- What Lean proves of this project's requirements (selfhost.requirements.proofs): each requirement key
(its sentence or short name) an implementation answers with proof, pure or readonly evidence that
passes, with the theorem or function that proves it. -/
def leanProved (p : Project) (protocols : Array String) (files : Array MapFile) : IO (List (String × String)) := do
  let g (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
  let rows := (implementationRows files).filter fun r => ["proof", "pure", "readonly"].contains (g r "kind")
  let checked ← rows.mapM (checkRow p protocols files)
  return checked.toList.filterMap fun c =>
    if g c "status" == "proved" then some (g c "id", if (g c "theorem").isEmpty then g c "function" else g c "theorem") else none

/-- A requirement row written sorry (no protocol states it) that Lean proves: listed as proved in Lean,
naming what proves it, and no longer counted as sorry. -/
def asLeanProved (proved : List (String × String)) (row : Json) : Json :=
  let g (k : String) := (row.getObjValAs? String k).toOption.getD ""
  if g "kind" != "sorry" || g "list" != "requirements" then row else
  match (proved.lookup (g "id")).orElse fun _ => if (g "short").isEmpty then none else proved.lookup (g "short") with
  | some t => row |>.setObjVal! "standing" (Json.str "proved") |>.setObjVal! "met" (Json.bool true) |>.setObjVal! "sorry" (Json.bool false)
      |>.setObjVal! "verdict" (Json.str "proof") |>.setObjVal! "provedBy" (Json.str t)
      |>.setObjVal! "reading" (Json.str s!"proved in Lean: {t}, checked by Lean's kernel and free of sorry (no protocol states it, so it has no CTL)")
  | none => row

def countWhere (rows : Array Json) (k : String) : Nat :=
  (rows.filter fun r => r.getObjValD k == Json.bool true).size

/-- Rows by standing, strongest first (selfhost.requirements.standing). -/
def standingCounts (rows : Array Json) : Json :=
  Json.mkObj (LeanFM.RequirementCtl.standings.map fun k =>
    (k, toJson (rows.filter fun r => (r.getObjValAs? String "standing").toOption == some k).size))

/-- The overview's two sections: entries by kind, met, sorry and failing; per implementation, the
computed status of every requirement it imports (one it does not name counts as sorry). -/
def listSummariesOf (p : Project) (protocols : Array String) (withClauses : Bool := true) : IO (Json × Json) := do
  let (files, errs) ← readMapFiles p protocols
  let rows := requirementRows p files errs withClauses
  -- each file's formula entries decided in one batch per protocol first (RequirementCtl.warmFormulas)
  for mf in files do LeanFM.RequirementCtl.warmFormulas mf.text (mf.reqMap.map (·.2))
  let proved ← leanProved p protocols files
  let checked := (← rows.mapM (checkRow p protocols files)).map (asLeanProved proved)
  let kindN (k : String) := (rows.filter fun r => (r.getObjValAs? String "kind").toOption == some k).size
  let reqs := Json.mkObj [("name", "requirements"), ("count", rows.size),
    ("kinds", Json.mkObj [("protocol", kindN "protocol"), ("formula", kindN "formula"), ("follows", kindN "follows"), ("sorry", kindN "sorry")]),
    ("met", countWhere checked "met"), ("sorry", countWhere checked "sorry"), ("failing", countWhere checked "failing"),
    ("provedInLean", toJson proved.length), ("standing", standingCounts checked)]
  let irows := implementationRows files
  let ichecked ← irows.mapM (checkRow p protocols files)
  let impls := files.toList.flatMap fun mf => mf.impls.map fun d =>
    let mine := ichecked.filter fun r => (r.getObjValAs? String "impl").toOption == some d.name && (r.getObjValAs? String "file").toOption == some mf.path
    let named := mine.filterMap fun r => if r.getObjValD "evidence" == Json.bool true then (r.getObjValAs? String "status").toOption else none
    let imported := match resolveOf files protocols mf.path d.of with | .ok imp => imp.reqMap.length | .error _ => 0
    let st (k : String) := (named.filter (· == k)).size
    Json.mkObj [("impl", Json.str d.name), ("file", Json.str mf.path), ("of", Json.str d.of), ("hints", d.hints.length),
      ("failing", countWhere mine "failing"),
      ("status", Json.mkObj [("proved", st "proved"), ("tested", st "tested"), ("conjectured", st "conjectured"),
        ("sorry", st "sorry" + (imported - named.size)), ("failing", st "failing")])]
  let implsJ := Json.mkObj [("name", "implementations"), ("count", irows.size), ("implementations", Json.arr impls.toArray),
    ("failing", countWhere ichecked "failing"), ("sorry", countWhere ichecked "sorry")]
  return (reqs, implsJ)

open LeanFM.RequirementCtl in
/-- The requirements LeanFM demands of every app, for one file's text (selfhost.requirements.tree):
each protocol checks with no issues and can always end; each deployment places every role. -/
def implicitRows (text : String) : IO (Array Json) := do
  let .ok (defs, acc) := LeanFM.Session.Text.readText text | return #[]
  let row (id kind proto : String) (c : Checked) : Json :=
    Json.mkObj ([("list", Json.str "requirements"), ("id", Json.str id), ("kind", Json.str kind), ("implicit", Json.bool true),
      ("protocol", Json.str proto)] ++ c.toFields)
  let mut out : Array Json := #[]
  for d in defs do
    out := out.push (row s!"{d.name} checks with no issues" "protocol" d.name (← checkPointerKept text (.protocol d.name)))
    out := out.push (row s!"{d.name} can always end" "formula" d.name (← checkPointerKept text (.formula d.name "(always (possibly stop))")))
  for dep in acc.deployments do
    let c : Checked := match LeanFM.SessionTools.deployment (Json.mkObj [("lean", Json.str text), ("deployment", Json.str dep.name)]) with
      | .ok a =>
        let v := (a.getObjValAs? String "verdict").toOption.getD ""
        { verdict := v, met := v == "placed", failing := v != "placed", reading := (a.getObjValAs? String "reading").toOption.getD "" }
      | .error e => failed e
    out := out.push (row s!"{dep.name} places every role" "deployment" dep.protocolName c)
  return out

/-- One file's requirements, checked as project_view checks them, each with the evidence the
implementations give for it, then the implicit requirements of every LeanFM app
(selfhost.requirements.tree). -/
def fileRequirements (p : Project) (protocols : Array String) (f : String) : IO (Array Json) := do
  let .ok text ← readProtocolText p protocols f | return #[]
  let (files, _) ← readMapFiles p protocols
  let explicit ← match files.find? (·.path == f) with
    | none => pure #[]
    | some _ => do
      let rows := (requirementRows p files #[] (withClauses := false)).filter fun r => (r.getObjValAs? String "file").toOption == some f
      if let some mf := files.find? (·.path == f) then LeanFM.RequirementCtl.warmFormulas mf.text (mf.reqMap.map (·.2))
      let proved ← leanProved p protocols files
      let checked := (← rows.mapM (checkRow p protocols files)).map (asLeanProved proved)
      -- evidence rows of implementations whose of resolves to this file
      let irows := (implementationRows files).filter fun r =>
        let g (k : String) := (r.getObjValAs? String k).toOption.getD ""
        match resolveOf files protocols (g "file") (g "of") with
        | .ok imp => imp.path == f
        | .error _ => false
      let ichecked ← irows.mapM (checkRow p protocols files)
      let evidence := ichecked.filter fun r => r.getObjValD "evidence" == Json.bool true
      pure <| checked.map fun r =>
        let id := (r.getObjValAs? String "id").toOption.getD ""
        let short := (r.getObjValAs? String "short").toOption
        let mine := evidence.filter fun e => let k := (e.getObjValAs? String "id").toOption; k == some id || (short.isSome && k == short)
        -- the requirement's standing over all its evidence: failing if any fails, else the strongest
        let st := (r.getObjValAs? String "standing").toOption.getD "sorry"
        let evSt := mine.toList.filterMap fun e => (e.getObjValAs? String "status").toOption
        let standing := if st == "failing" || evSt.contains "failing" then "failing"
          else if evSt.contains "proved" || st == "proved" then "proved"
          else if evSt.contains "tested" then "tested"
          else if evSt.contains "conjectured" && st != "tested" then "conjectured" else st
        let proto := (r.getObjValAs? String "name").toOption.getD ""
        ((r.setObjVal! "standing" (Json.str standing)).setObjVal! "evidence" (Json.arr mine)).setObjVal! "protocol" (Json.str proto)
  return explicit ++ (← implicitRows text)

/-- The overview's two sections for the project's specification files (specProtocols). -/
def listSummaries (p : Project) (listed : Array String) : IO (Json × Json) :=
  listSummariesOf p (specProtocols p listed)

/-- Fill the kept verdicts of every listed project (clause selfhost.requirements.tree), so the view's
first look at a specification answers as quickly as its second. Run in a background task once the
server listens; a project that fails is logged and the rest go on. -/
def warmVerdicts : IO Unit := do
  for p in ← projects do
    try
      let (listed, _) ← protocolFiles p
      let _ ← listSummaries p listed
      -- and the primary protocol's tree, which the spec stage opens first
      if let some f := primaryProtocol p listed then
        let _ ← fileRequirements p listed f
    catch e => IO.eprintln s!"project_view: kept verdicts for {p.name} not filled: {e}"

/-- A page of one list, its rows checked. -/
def listPage (p : Project) (listed : Array String) (which : String) (offset : Nat) : IO (Except Refusal Json) := do
  let protocols := specProtocols p listed
  let (files, errs) ← readMapFiles p protocols
  let rows := if which == "requirements" then requirementRows p files errs else implementationRows files
  let w ← match Window.of s!"{which} list" offset rows.size with | .ok w => pure w | .error r => return .error r
  let pg := pageOf rows w
  let proved ← if which == "requirements" then leanProved p protocols files else pure []
  let checked := (← (arrOf pg "items").mapM (checkRow p protocols files)).map (asLeanProved proved)
  return .ok (pg.setObjVal! "items" (Json.arr checked))

/-- One row of the requirements table (selfhost.requirements.table): a checked requirement row and the
checked evidence rows that answer it (by its sentence or its short name), as marks per kind of evidence
and the standing the first evidence gives (failing when the requirement itself fails). -/
def tableRow (r : Json) (evidence : Array Json) : Json :=
  let g (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
  let yes (j : Json) (k : String) := j.getObjValD k == Json.bool true
  let ev := evidence.filter fun e => yes e "evidence" && (g e "id" == g r "id" || (g r "short" != "" && g e "id" == g r "short"))
  let passing (ks : List String) := ev.any fun e => ks.contains (g e "kind") && yes e "met"
  let standing := if yes r "failing" then "failing" else match ev[0]? with | some e => g e "status" | none => "sorry"
  let keep := ["id", "short", "file", "kind", "name", "formula", "claim", "from", "viewer", "ctl", "reading"]
  let base := keep.foldl (fun acc k => match r.getObjVal? k with | .ok v => acc.setObjVal! k v | .error _ => acc) (Json.mkObj [])
  -- a row written sorry has no formula: what Lean proves of it is marked under Lean, not under CTL
  base.setObjVal! "marks" (Json.mkObj [("ctl", Json.bool (yes r "met" && g r "kind" != "sorry")), ("run", Json.bool (passing ["conform", "samples", "reduced"])),
      ("lean", Json.bool (passing ["proof", "pure", "readonly"]))])
    |>.setObjVal! "standing" (Json.str standing)
    |>.setObjVal! "evidence" (Json.arr (ev.map fun e => Json.mkObj [("impl", e.getObjValD "impl"), ("kind", e.getObjValD "kind"),
      ("status", e.getObjValD "status"), ("reading", e.getObjValD "reading")]))

/-- A page of the requirements table: the requirement entries (no prose clauses) from `offset`, each
checked with the evidence rows that answer it. Only this page's entries and their evidence are checked. -/
def tablePage (p : Project) (listed : Array String) (offset : Nat) : IO (Except Refusal Json) := do
  let protocols := specProtocols p listed
  let (files, errs) ← readMapFiles p protocols
  let rows := requirementRows p files errs (withClauses := false)
  let w ← match Window.of "requirements table" offset rows.size with | .ok w => pure w | .error r => return .error r
  let pg := pageOf rows w
  let items := arrOf pg "items"
  let checked ← items.mapM (checkRow p protocols files)
  let g (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
  let keys := items.toList.flatMap fun r => [g r "id", g r "short"] |>.filter (· != "")
  let ev ← ((implementationRows files).filter fun e => keys.contains (g e "id")).mapM (checkRow p protocols files)
  return .ok (pg.setObjVal! "items" (Json.arr (checked.map fun r => tableRow r ev)))

def listsGoal : String :=
  "every entry converts to CTL: a protocol to its faithful rules, a formula to itself, a hint to true; sorry does not convert yet, and a requirements conversation moves each sorry to a protocol or a formula"

/-- Without a section, the sections with their counts; with one, a page of its items from
`offset`. transitions, properties and constraints are one task's, named by `task`. -/
def requirements (p : Project) (sectionArg : Option String) (task : Option String) (offset : Nat) :
    IO (Except Refusal Json) := do
  let (protocols, more) ← protocolFiles p
  let rel := if p.isLeanFM then "LeanFM/LLMGenerated/SelfHosting.lean" else manifestPath p "tasks" "spec/tasks.json"
  let tasks ← if p.isLeanFM then pure (.ok leanfmTasks) else readTasks p rel
  let ts ← match tasks with | .ok ts => pure ts | .error e => return .error e
  let tasks := (ts.getArr?).toOption.getD #[]
  let clauses := ((if p.isLeanFM then leanfmClauses else Json.arr #[]).getArr?).toOption.getD #[]
  let head := Json.mkObj [("stage", "requirements"), ("file", rel)]
  let paged (name : String) (items : Array Json) (extra : List (String × Json) := []) : Except Refusal Json := do
    let pg := pageOf items (← Window.of s!"{name} section" offset items.size)
    return extra.foldl (fun acc (k, v) => acc.setObjVal! k v)
      (head.setObjVal! "section" name |>.setObjVal! "page" pg)
  match sectionArg with
  | none =>
    -- the overview names the specification's files and its first protocols directly, so the
    -- person reaches the text in one click; the long lists stay behind their sections
    let files ← specFiles p
    let (reqs, impls) ← listSummaries p protocols
    return .ok <| head.setObjVal! "sections" (Json.arr #[
      Json.mkObj [("name", "tasks"), ("count", tasks.size)],
      reqs, impls,
      Json.mkObj [("name", "clauses"), ("count", clauses.size)],
      Json.mkObj [("name", "protocols"), ("count", protocols.size), ("cut", more)]])
      |>.setObjVal! "files" (toJson files)
      |>.setObjVal! "protocolFiles" (toJson (protocols.toList.take 20))
      |>.setObjVal! "primary" (match primaryProtocol p protocols with | some f => Json.str f | none => Json.null)
  | some "tasks" => return paged "tasks" (tasks.map taskSummary)
  | some "clauses" => return paged "clauses" clauses
  | some "requirements" | some "implementations" =>
    -- page first, then check only the entries on this page
    let which := sectionArg.getD "requirements"
    let pg ← match ← listPage p protocols which offset with | .ok pg => pure pg | .error r => return .error r
    return .ok (head.setObjVal! "section" (Json.str which) |>.setObjVal! "page" pg |>.setObjVal! "goal" (Json.str listsGoal))
  | some "table" =>
    let pg ← match ← tablePage p protocols offset with | .ok pg => pure pg | .error r => return .error r
    return .ok (head.setObjVal! "section" "table" |>.setObjVal! "page" pg)
  | some "protocols" => return paged "protocols" (protocols.map Json.str) [("protocolsCut", toJson more)]
  | some sec =>
    unless ["transitions", "properties", "constraints"].contains sec do
      return .error s!"section must be one of {", ".intercalate sections}, not {sec}"
    let some id := task | return .error s!"section {sec} needs task, the id of one of the {tasks.size} tasks"
    let some t := tasks.find? (fun t => (t.getObjValAs? String "id").toOption == some id)
      | return .error s!"task must be the id of one of the {p.name} tasks listed by section tasks"
    return paged sec (arrOf t sec) [("task", Json.str id)]

/-! ## code -/

structure Mapping where
  name : String
  requirements : List String
  files : List String
  symbols : List String
  tests : List String

def Mapping.json (m : Mapping) : Json :=
  Json.mkObj [("name", m.name), ("requirements", Lean.toJson m.requirements), ("files", Lean.toJson m.files),
    ("symbols", Lean.toJson m.symbols), ("tests", Lean.toJson m.tests)]

/-- A file a mapping names, or a test file a test names (the text before its first colon). -/
def Mapping.names (m : Mapping) (file : String) : Bool :=
  m.files.contains file || m.tests.any (fun t => (t.splitOn ":").head? == some file)

def leanfmMappings : List Mapping :=
  (LeanFM.LLMGenerated.McpLogicImplementation.decisions ++ LeanFM.LLMGenerated.SessionImplementation.decisions).map fun d =>
    { name := d.id, requirements := d.requirementRefs, files := d.files, symbols := [], tests := d.conformanceTests }

def projectMappings (j : Json) : List Mapping :=
  let strs (o : Json) (k : String) : List String :=
    (((o.getObjValD k).getArr?).toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  let ms := ((j.getObjValD "mappings").getArr?).toOption.getD #[]
  ms.toList.zipIdx.map fun (m, i) =>
    { name := s!"mapping {i + 1}", requirements := strs m "requirements", files := strs m "files",
      symbols := strs m "symbols", tests := strs m "tests" }

def sourceRoot (p : Project) (impl : Option Impl := none) : String :=
  if p.isLeanFM then "" else
    let s := match impl with
      | some i => i.source
      | none => manifestPath p "source" "source/"
    if s.endsWith "/" then (s.dropEnd 1).toString else s

def mappings (p : Project) (impl : Option Impl := none) : IO (String × List Mapping) := do
  if p.isLeanFM then return ("LeanFM/LLMGenerated/McpLogicImplementation.lean, LeanFM/LLMGenerated/SessionImplementation.lean", leanfmMappings)
  let rel := (if (sourceRoot p impl).isEmpty then "" else sourceRoot p impl ++ "/") ++ "traceability.json"
  let some path ← inside p rel | return (rel, [])
  let (bytes, over) ← headBytes path maxReadBytes
  if over then return (rel, [])
  match Json.parse (decodeLossy bytes) with
  | .ok j => return (rel, projectMappings j)
  | .error _ => return (rel, [])

/-- The source files a page at a time, each with the indices of the mappings that name it, and
the mappings by name and requirements; with `file`, a page of that file's text and its full
mappings instead of the listing. -/
def implementationCheckNamed (p : Project) (name : String) (withErrors : Bool := false) : IO Json := do
  let rel := "reports/specification-check/validation.json"
  let some path ← inside p rel | return Json.mkObj [("status", "not checked"), ("file", rel)]
  let (bytes, over) ← headBytes path maxReadBytes
  if over then return Json.mkObj [("status", "not checked"), ("file", rel)]
  match Json.parse (decodeLossy bytes) with
  | .error _ => return Json.mkObj [("status", "not checked"), ("file", rel)]
  | .ok j =>
    match (j.getObjValD "implementations").getObjVal? name with
    | .ok r =>
      let errs := ((r.getObjValD "errors").getArr?).toOption.getD #[]
      let base := Json.mkObj [("status", Json.str ((r.getObjValAs? String "status").toOption.getD "unknown")),
        ("target", match (r.getObjValAs? String "target").toOption with | some t => Json.str t | none => Json.null),
        ("errors", toJson errs.size), ("file", rel)]
      return if withErrors then
        base.setObjVal! "errorList" (Json.arr ((errs.toList.take 200).toArray.map fun e => Json.str (cut ((e.getStr?).toOption.getD "") 400)))
      else base
    | .error _ => return Json.mkObj [("status", "not checked"), ("file", rel)]

def implementationCheck (p : Project) (impl : Impl) : IO Json := implementationCheckNamed p impl.name

/-- The implementation mapping (impl stage): the picked implementation's Implementation.lean a page
at a time, with its check against the specification and every error the check listed. -/
def implStage (p : Project) (impl : Option Impl) (offset : Nat) : IO (Except Refusal Json) := do
  let (rel, name) := match impl with
    | some i => (i.mapping, i.name)
    | none => (if p.isLeanFM then "LeanFM/LLMGenerated/Implementation.lean" else manifestPath p "implementation" "spec/Implementation.lean", "default")
  if rel.isEmpty then return .error s!"{p.name} names no implementation mapping file"
  let some _ ← inside p rel | return .ok (Json.mkObj [("stage", "impl"), ("file", rel), ("found", false)])
  match ← textPage p rel offset with
  | .error e => return .error e
  | .ok pg =>
    let check ← if p.isLeanFM then pure Json.null else implementationCheckNamed p name true
    return .ok <| Json.mkObj [("stage", "impl"), ("file", rel), ("found", true), ("selected", pg), ("check", check)]

def code (p : Project) (file : Option String) (offset : Nat) (impl : Option Impl := none) : IO (Except Refusal Json) := do
  let (files, more) ← walk p (sourceRoot p impl) sourceExtensions (if p.isLeanFM then ["projects", "book", "exports", "reports", "logs"] else [])
  let (traceFile, ms) ← mappings p impl
  let msArr := ms.toArray
  let linksOf (f : String) : Array Nat := (msArr.zipIdx.filter (fun (m, _) => m.names f)).map (·.2)
  let head := Json.mkObj [("stage", "code"), ("file", traceFile), ("root", sourceRoot p impl)]
  let head ← match impl with
    | none => pure head
    | some i => pure <| head.setObjVal! "mapping" (Json.str i.mapping) |>.setObjVal! "check" (← implementationCheck p i)
  match file with
  | none =>
    let rows := files.map fun (f : String) => Json.mkObj [("path", Json.str f), ("links", toJson (linksOf f))]
    let w ← match Window.of "source file list" offset rows.size with | .ok w => pure w | .error r => return .error r
    let pg := pageOf rows w
    return .ok <| head.setObjVal! "page" pg |>.setObjVal! "filesCut" (toJson more)
      |>.setObjVal! "mappings" (Json.arr (msArr.map fun m => fitItem (Json.mkObj [("name", m.name), ("requirements", toJson m.requirements)])))
  | some f =>
    unless files.contains f do return .error (.notListed s!"file must be one of the {p.name} source files listed by project_view stage code")
    let some path ← inside p f | return .error "file must stay inside the project root"
    let (bytes, over) ← headBytes path maxFileBytes
    let chars := (decodeLossy bytes).toList
    let links := linksOf f
    let maps := Json.arr (links.filterMap fun i => msArr[i]?.map (fitItem ·.json))
    -- the page's text gets what the answer's bound leaves after the file's mappings and the rest of
    -- the answer, so a file many mappings name is paged, never refused
    let rest := head.compress.length + maps.compress.length + 4000
    let budget := min textPageJsonChars (max 2000 (maxAnswerChars - min maxAnswerChars rest))
    let w ← match Window.of "text" offset chars.length with | .ok w => pure w | .error r => return .error r
    let (text, next) := pageOfChars chars w budget
    return .ok <| head.setObjVal! "selected" (Json.mkObj [("path", f), ("text", text), ("offset", offset),
      ("total", chars.length), ("next", if next < chars.length then toJson next else Json.null),
      ("cut", over), ("links", toJson links), ("mappings", maps)])

/-! ## The tool -/

def argString (args : Json) (k : String) : Except String (Option String) :=
  match args.getObjVal? k with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok v => match v.getStr? with
    | .ok s => .ok (some s)
    | .error _ => .error s!"{k} must be a string"

def allowedArgs : List String := ["project", "stage", "page", "theme", "file", "section", "task", "offset", "impl", "limits"]

/-- The host refuses a reply over its limit, so no answer longer than `maxAnswerChars` (text and
structured content together) is sent: it is refused, naming the bound and how to narrow it. -/
def bounded (what text : String) (body : Json) (most : Nat := maxAnswerChars) : Except Refusal (String × Json) :=
  let size := text.length + body.compress.length
  if size > most then
    .error <| .overBound s!"project_view {what} would answer {size} characters, over its {most}-character bound (the answerChars limit); ask for a section, a task or an offset, or raise it for this call with limits \{\"answerChars\": {size}} or the header LeanFM-Limits: answerChars={size}"
  else .ok (text, body)

/-- {project?, stage?, page?, theme?, file?, section?, task?, offset?}: without stage, only the projects and the stages.
`query` is the served tool; this is its answer, for tests that run with the switch off. -/
def answer (args : Json) : IO (Except Refusal (String × Json)) := do
  if let .obj kvs := args then
    for (k, _) in kvs.toArray do
      unless allowedArgs.contains k do return .error s!"project_view takes only {", ".intercalate allowedArgs}; {k} is not one of them"
  let ps ← projects
  let names := ps.toList.map (·.name)
  let .ok projectArg := argString args "project" | return .error "project must be a string"
  let name := projectArg.getD "LeanFM"
  let some p := ps.find? (·.name == name)
    | return .error s!"project must be one of {", ".intercalate names}"
  let .ok stage := argString args "stage" | return .error "stage must be a string"
  let .ok fileArg := argString args "file" | return .error "file must be a string"
  let .ok themeArg := argString args "theme" | return .error "theme must be a string"
  let .ok sectionArg := argString args "section" | return .error "section must be a string"
  let .ok taskArg := argString args "task" | return .error "task must be a string"
  let .ok implArg := argString args "impl" | return .error "impl must be a string"
  let impl ← match chooseImplementation p implArg with
    | .ok i => pure i
    | .error e => return .error e
  let page := match args.getObjVal? "page" with
    | .ok v => (v.getNat?).toOption.getD 1
    | .error _ => 1
  let offset := match args.getObjVal? "offset" with
    | .ok v => (v.getNat?).toOption.getD 0
    | .error _ => 0
  let head := Json.mkObj [("tool", "project_view"), ("verdict", "shown"), ("project", p.name),
    ("projects", toJson names), ("stages", toJson stages),
    ("implementations", toJson ((implementationsOf p).map (·.name))),
    ("implementation", match impl with | some i => Json.str i.name | none => Json.null),
    ("defaultImplementation", match defaultImplementation p with | some i => Json.str i.name | none => Json.null)]
  let body : Except Refusal Json ← match stage with
    | none => pure (.ok (Json.mkObj [("stage", Json.null)]))
    | some "book" => Refusal.lift <$> book p page (themeArg != some "light")
    | some "requirements" =>
      match fileArg with
      | none => requirements p sectionArg taskArg offset
      | some f =>
        if (← specFiles p).contains f then
          match ← textPage p f offset with
          | .error e => pure (.error e)
          | .ok pg => pure (.ok (Json.mkObj [("stage", "requirements"), ("file", f), ("selected", pg)]))
        else
        let (protocols, _) ← protocolFiles p
        if !protocols.contains f then pure (.error (.notListed s!"file must be one of the {p.name} protocol files listed by project_view stage requirements"))
        else match ← inside p f with
          | none => pure (.error "file must stay inside the project root")
          | some path =>
            let (bytes, over) ← headBytes path maxFileBytes
            let lean := decodeLossy bytes
            let most := LeanFM.CallLimits.get args "fileChars"
            if over || lean.length > most then
              pure (.error (.overBound s!"{f} is larger than {most} characters, too large to open whole in the view (the fileChars limit); raise it for this call with limits \{\"fileChars\": {lean.length}} or the header LeanFM-Limits: fileChars={lean.length}"))
            else pure (.ok (Json.mkObj [("stage", "requirements"), ("file", f), ("lean", lean)]))
    | some "impl" => implStage p impl offset
    | some "code" => code p fileArg offset impl
    | some s => pure (.error s!"stage must be one of {", ".intercalate stages}, not {s}")
  match body with
  | .error e => return .error e
  | .ok b =>
    let merged := match b with
      | .obj kvs => kvs.foldl (fun acc k v => acc.setObjVal! k v) head
      | _ => head
    let st := (b.getObjValAs? String "stage").toOption.getD "projects"
    let file := (b.getObjValAs? String "file").toOption.getD ""
    let implNote := match st, impl with
      | "impl", some i => s!" [{i.name} implementation; impl switches among {", ".intercalate ((implementationsOf p).map (·.name))}]"
      | "code", some i => s!" [{i.name} implementation{if (defaultImplementation p).map (·.name) == some i.name then ", the default" else ""}; impl switches among {", ".intercalate ((implementationsOf p).map (·.name))}]"
      | _, _ => ""
    let text := s!"project_view {p.name} {st}" ++ implNote ++ (if file.isEmpty then "" else s!" ({file})") ++
      (match st with
       | "book" => s!": page {(b.getObjValAs? Nat "page").toOption.getD 0} of {(b.getObjValAs? Nat "pages").toOption.getD 0}; the view shows it"
       | "requirements" =>
         let pg := b.getObjValD "page"
         match (b.getObjValAs? String "section").toOption with
         | some sec => s!": {sec}{match (b.getObjValAs? String "task").toOption with | some t => s!" of {t}" | none => ""}, items {(pg.getObjValAs? Nat "offset").toOption.getD 0 + 1} to {(pg.getObjValAs? Nat "offset").toOption.getD 0 + (arrOf pg "items").size} of {(pg.getObjValAs? Nat "total").toOption.getD 0}" ++
             (match (pg.getObjValAs? Nat "next").toOption with | some n => s!"; the next page is offset {n}" | none => "")
         | none => if b.getObjValD "lean" != Json.null then ": the protocol's text" else
             if b.getObjValD "selected" != Json.null then
               s!": characters {((b.getObjValD "selected").getObjValAs? Nat "offset").toOption.getD 0} of {((b.getObjValD "selected").getObjValAs? Nat "total").toOption.getD 0} of the specification's text" ++
               (match ((b.getObjValD "selected").getObjValAs? Nat "next").toOption with | some n => s!"; the next page is offset {n}" | none => "") else
             ": sections " ++ ", ".intercalate ((arrOf b "sections").toList.map fun x =>
               s!"{(x.getObjValAs? String "name").toOption.getD ""} ({(x.getObjValAs? Nat "count").toOption.getD 0})") ++
             "; ask for one with section (and task for a task's transitions, properties or constraints)"
       | "impl" =>
         let sel := b.getObjValD "selected"
         if sel == Json.null then ": no implementation mapping file yet" else
         s!": characters {(sel.getObjValAs? Nat "offset").toOption.getD 0} of {(sel.getObjValAs? Nat "total").toOption.getD 0} of the mapping" ++
           (match ((b.getObjValD "check").getObjValAs? String "status").toOption with
            | some st => s!"; checked against the specification: {st}, {((b.getObjValD "check").getObjValAs? Nat "errors").toOption.getD 0} errors"
            | none => "") ++
           (match (sel.getObjValAs? Nat "next").toOption with | some n => s!"; the next page is offset {n}" | none => "")
       | "code" =>
         match b.getObjValD "selected" with
         | .null =>
           let pg := b.getObjValD "page"
           s!": files {(pg.getObjValAs? Nat "offset").toOption.getD 0 + 1} to {(pg.getObjValAs? Nat "offset").toOption.getD 0 + (arrOf pg "items").size} of {(pg.getObjValAs? Nat "total").toOption.getD 0}, {(arrOf b "mappings").size} traceability mappings" ++
             (match (pg.getObjValAs? Nat "next").toOption with | some n => s!"; the next page is offset {n}" | none => "")
         | sel => s!": {(sel.getObjValAs? String "path").toOption.getD ""}, characters {(sel.getObjValAs? Nat "offset").toOption.getD 0} of {(sel.getObjValAs? Nat "total").toOption.getD 0}, {(arrOf sel "mappings").size} mappings" ++
             (match (sel.getObjValAs? Nat "next").toOption with | some n => s!"; the next page is offset {n}" | none => "")
       | _ => s!": projects {", ".intercalate names}")
    return bounded s!"{p.name} {st}" text merged (LeanFM.CallLimits.get args "answerChars")

/-- The project's handler machines (reports/handler-machines.json), written by its own handler check,
or null when it has none or the report is not JSON (selfhost.mcp.protocol-view.handler-machine). -/
def handlerMachines (p : Project) : IO Json := do
  let some path ← inside p "reports/handler-machines.json" | return Json.null
  if !(← path.pathExists) then return Json.null
  let (bytes, over) ← headBytes path maxReadBytes
  if over then return Json.null
  return (Json.parse (decodeLossy bytes)).toOption.getD Json.null

/-- A session tool's `{project, file}` (clause selfhost.mcp.session.project-files): the arguments
with those two replaced by `lean`, the text of that one protocol file, so a client loads a project a
file at a time instead of carrying its text. The file must be one project_view lists among the
project's protocol files, its real path inside the project root, and at most `textPageChars`
characters; the project must be one listed. Read only where project_view is served. Arguments
without `file` (and without `project`) are returned as they are. -/
def protocolArgs (args : Json) (wantsRequirements : Bool := false) (wantsMachines : Bool := false) : IO (Except Refusal Json) := do
  let .obj kvs := args | return .ok args
  -- a standing, or a project's machines, is never taken from a caller (selfhost.requirements.tree,
  -- selfhost.mcp.protocol-view.handler-machine)
  let kvs := (((kvs.erase "_requirements").erase "_file").erase "_project").erase "_handlerMachines"
  let args := Json.obj kvs
  if !kvs.contains "file" && !kvs.contains "project" then return .ok args
  unless ← enabled.get do return .error ("project and file " ++ disabledMessage)
  let .ok (some f) := argString args "file" | return .error "file must be a protocol file listed by project_view stage requirements section protocols"
  if kvs.contains "lean" || kvs.contains "protocol" || kvs.contains "example" then
    return .error "give project and file, or lean (or protocol, or example), not both"
  let ps ← projects
  let .ok projectArg := argString args "project" | return .error "project must be a string"
  let name := projectArg.getD "LeanFM"
  let some p := ps.find? (·.name == name)
    | return .error s!"project must be one of {", ".intercalate (ps.toList.map (·.name))}"
  let (protocols, _) ← protocolFiles p
  if !protocols.contains f then
    return .error (.notListed s!"file must be one of the {p.name} protocol files listed by project_view stage requirements section protocols")
  let some path ← inside p f | return .error "file must stay inside the project root"
  let (bytes, over) ← headBytes path maxFileBytes
  let lean := decodeLossy bytes
  let most := LeanFM.CallLimits.get args "fileChars"
  if over || lean.length > most then
    return .error (.overBound s!"{f} is larger than {most} characters, too large to load whole (the fileChars limit); raise it for this call with limits \{\"fileChars\": {lean.length}} or the header LeanFM-Limits: fileChars={lean.length}")
  let base := Json.obj ((kvs.erase "project").erase "file") |>.setObjVal! "lean" (Json.str lean) |>.setObjVal! "_file" (Json.str f)
  let machines ← if wantsMachines then handlerMachines p else pure Json.null
  let base := if wantsMachines then base.setObjVal! "_handlerMachines" machines else base
  -- session_explore's tree shows the file's requirements, checked here (selfhost.requirements.tree)
  if wantsRequirements then
    -- with the project's name, so the outline's answer can say how to ask for the rows
    return .ok ((base.setObjVal! "_requirements" (Json.arr (← fileRequirements p protocols f))).setObjVal! "_project" (Json.str p.name))
  return .ok base

def query (args : Json) : IO (Except Refusal (String × Json)) := do
  unless ← enabled.get do return .error disabledMessage
  answer args

end LeanFM.ProjectView
