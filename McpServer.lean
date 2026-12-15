import LeanFM.Bundle
import LeanFM.MCPHost
import LeanFM.CallLimitsHost

/-! leanfm-mcp: MCP on standard input and output, for a client that starts it as a child process
(clause selfhost.mcp.stdio). It opens no network socket.

  leanfm-mcp --stdio [--root DIR] [--project DIR]...
      MCP on standard input and output; DIR is the LeanFM checkout whose book and specifications
      the resources read
  leanfm-mcp --stdio --through [--root DIR] [--project DIR]...
      the same, answered by a child copy of this executable, started again when the executable on
      disk changes, so a rebuild takes effect at the next request (clause selfhost.mcp.through) -/

open LeanFM.MCPHost

namespace LeanFM.McpServer

/-- One message per line until standard input ends. Standard output carries only replies. -/
partial def stdioLoop (stdin stdout stderr : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    -- Claude Desktop copies standard error into mcp-server-leanfm.log, so the reason is on record
    stderr.putStrLn "leanfm-mcp: standard input ended, exiting"
    stderr.flush
    return
  let reply ← try stdioReply line
    catch err =>
      stderr.putStrLn s!"internal error: {err}"
      pure (some (LeanFM.MCP.rpcError Lean.Json.null (-32603) "internal error").body)
  if let some out := reply then
    stdout.putStr (out ++ "\n")
    stdout.flush
  stdioLoop stdin stdout stderr

def usage : String :=
  "usage: leanfm-mcp --stdio [--through] [--root DIR] [--project DIR]...\n" ++
  "  --through answers through a child copy of this executable, started again when it is rebuilt\n" ++
  "  --project DIR serves a LeanFM project outside the checkout (a relative DIR is taken from where it starts)"

structure Args where
  stdio : Bool := false
  through : Bool := false
  root : Option String := none

/-- The command line: --stdio, --through and --root DIR, each at most once; anything else is refused. -/
def parseArgs : List String → Except String Args
  | [] => .ok {}
  | "--stdio" :: rest => do
      let a ← parseArgs rest
      if a.stdio then throw "--stdio given twice" else pure { a with stdio := true }
  | "--through" :: rest => do
      let a ← parseArgs rest
      if a.through then throw "--through given twice" else pure { a with through := true }
  | "--root" :: dir :: rest => do
      let a ← parseArgs rest
      if a.root.isSome then throw "--root given twice" else pure { a with root := some dir }
  | other :: _ => .error s!"unknown argument {other}"

/-! ## Through a child copy (clause selfhost.mcp.through)

`leanfm-mcp --stdio --through` computes nothing itself: it starts its own executable again with the
other arguments, passes each line to it over a pipe and the answer back, and starts a fresh child
when the executable on disk has changed. -/

/-- The executable as it is on disk: modification time and size. -/
structure Stamp where
  sec : Int
  nsec : UInt32
  size : UInt64
  deriving BEq

def stampOf (exe : System.FilePath) : IO (Option Stamp) := do
  try
    let m ← exe.metadata
    return some { sec := m.modified.sec, nsec := m.modified.nsec, size := m.byteSize }
  catch _ => return none

/-- A running child and the stamp of the executable it was started from. -/
structure Child where
  proc : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit }
  input : IO.FS.Handle
  stamp : Stamp

/-- How long the file must stay unchanged before a new child starts from it after a rebuild, so a
link still writing it costs latency, not a crash. -/
def settleMs : Nat := 1000

/-- End a child. It keeps nothing a later request needs (each line is answered on its own), so it is
killed rather than asked. -/
def stopChild (c : Child) : IO Unit := do
  try c.proc.kill catch _ => pure ()
  let _ ← c.proc.wait

/-- Start a child from `exe` with `args`. After a rebuild (`settle`), only once its stamp has stayed
the same for `settleMs`. `none` when it is missing, still changing, or cannot start. -/
def startChild (exe : System.FilePath) (args : Array String) (settle : Bool) : IO (Option Child) := do
  let some s1 ← stampOf exe | return none
  if settle then
    IO.sleep settleMs.toUInt32
    unless (← stampOf exe) == some s1 do return none
  try
    let child ← IO.Process.spawn { cmd := exe.toString, args, stdin := .piped, stdout := .piped, stderr := .inherit }
    let (input, proc) ← child.takeStdin
    return some { proc, input, stamp := s1 }
  catch _ => return none

/-- The child to send the next request to: the running one while the executable is unchanged,
otherwise a fresh one, waiting (a pause doubling from 50 ms to 1 s, up to `waitMs`) while none can
start. Waits are written as the event lines Stalled and Resumed on standard error. -/
partial def ensureChild (exe : System.FilePath) (args : Array String) (waitMs : Nat)
    (cur : IO.Ref (Option Child)) (started : IO.Ref Bool) (stderr : IO.FS.Stream) : IO (Option Child) := do
  if let some c := ← cur.get then
    if (← stampOf exe) == some c.stamp then
      if (← c.proc.tryWait).isNone then return some c
    cur.set none
    stopChild c
    stderr.putStrLn "leanfm-mcp --through: the executable changed or its child ended; starting it again"
    stderr.flush
  let settle := (← started.get)
  let start ← IO.monoMsNow
  let me ← LeanFM.Launch.actor "leanfm-mcp"
  let rec go (pause : Nat) (stalled : Option String) : IO (Option Child) := do
    match ← startChild exe args settle with
    | some c =>
      if let some s := stalled then
        let _ ← LeanFM.EventLog.emit stderr me me "Relay" "Resumed" (.inr "Relay") (cause := some s)
      cur.set (some c)
      started.set true
      return some c
    | none =>
      if (← IO.monoMsNow) - start ≥ waitMs then return none
      let stalled ← match stalled with
        | some s => pure (some s)
        | none => some <$> LeanFM.EventLog.emit stderr me me "Relay" "Stalled" (.inr "Relay")
      IO.sleep pause.toUInt32
      go (min 1000 (pause * 2)) stalled
  go 50 none

/-- Pass one line to the child, and read its answer when `stdioAnswers` says it has one. `none`
when the child ended before answering. -/
def exchange (c : Child) (line : String) (answered : Bool) : IO (Option String) := do
  try
    c.input.putStr (line.trimAsciiEnd.toString ++ "\n")
    c.input.flush
    if !answered then return some ""
    let out ← c.proc.stdout.getLine
    return if out.isEmpty then none else some out.trimAsciiEnd.toString
  catch _ => return none

partial def throughLoop (exe : System.FilePath) (args : Array String) (waitMs : Nat)
    (cur : IO.Ref (Option Child)) (started : IO.Ref Bool) (stdin stdout stderr : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    stderr.putStrLn "leanfm-mcp: standard input ended, exiting"; stderr.flush
    if let some c := ← cur.get then
      cur.set none
      stopChild c
    return
  let answered := stdioAnswers line
  let id : Option Lean.Json := (Lean.Json.parse line.trimAscii.toString).toOption.bind fun j => (j.getObjVal? "id").toOption
  let fail (msg : String) : IO Unit := do
    if answered then
      stdout.putStr ((LeanFM.MCP.rpcError (id.getD Lean.Json.null) (-32000) msg).body ++ "\n"); stdout.flush
    stderr.putStrLn s!"leanfm-mcp --through: {msg}"; stderr.flush
  if !line.trimAscii.isEmpty then
    -- a child that ended without answering gets the request once more, from a fresh start
    let rec attempt (tries : Nat) : IO Unit := do
      match ← ensureChild exe args waitMs cur started stderr with
      | none => fail s!"{exe} could not be started within {waitMs / 1000} s; build it with lake build leanfm-mcp"
      | some c =>
        match ← exchange c line answered with
        | some out =>
          if answered then stdout.putStr (out ++ "\n"); stdout.flush
        | none =>
          cur.set none
          stopChild c
          if tries == 0 then fail s!"{exe} ended without answering, twice"
          else attempt (tries - 1)
    attempt 1
  throughLoop exe args waitMs cur started stdin stdout stderr

/-- LEANFM_THROUGH_WAIT_SECONDS, read and checked once at startup (selfhost.env.startup). -/
def throughWaitMs : IO (Except String Nat) := do
  match ← IO.getEnv "LEANFM_THROUGH_WAIT_SECONDS" with
  | none => return .ok 30000
  | some v => match v.trimAscii.toString.toNat? with
    | some n => if n ≤ 600 then return .ok (n * 1000) else
        return .error s!"LEANFM_THROUGH_WAIT_SECONDS must be a whole number of seconds from 0 to 600, not {v}"
    | none => return .error s!"LEANFM_THROUGH_WAIT_SECONDS must be a whole number of seconds from 0 to 600, not {v}"

/-- The child runs this executable with the arguments given, less --through. -/
def serveThrough (childArgs : List String) : IO UInt32 := do
  let waitMs ← match ← throughWaitMs with
    | .ok n => pure n
    | .error e => IO.eprintln e; return 2
  let exe ← IO.appPath
  let stderr ← IO.getStderr
  stderr.putStrLn s!"leanfm-mcp passing standard input and output through {exe}, started again when it changes"
  stderr.flush
  let cur ← IO.mkRef (none : Option Child)
  let started ← IO.mkRef false
  throughLoop exe childArgs.toArray waitMs cur started (← IO.getStdin) (← IO.getStdout) stderr
  return 0

def serveStdio (root : Option String) (projects : List String) : IO UInt32 := do
  let stderr ← IO.getStderr
  if let some dir := root then
    unless ← System.FilePath.isDir dir do
      stderr.putStrLn s!"--root {dir} is not a directory"
      return 2
    IO.Process.setCurrentDir dir
  else
    -- outside a checkout, the single binary serves the bundle it carries (selfhost.build.single-binary)
    match ← (LeanFM.Bundle.home?).toBaseIO with
    | .ok (some d) => IO.Process.setCurrentDir d
    | .ok none => pure ()
    | .error e =>
      stderr.putStrLn s!"leanfm-mcp: {e}"
      return 2
  -- projects outside the checkout, checked from it (selfhost.project.external)
  try LeanFM.ProjectRoots.configure projects catch e =>
    stderr.putStrLn s!"leanfm-mcp: {e}"
    return 2
  -- a child process of the user's own client may read the user's own logs (LeanFM/ServerLogs.lean)
  LeanFM.ServerLogs.enable
  LeanFM.ServerInfo.capture
  -- standard output carries the protocol here, so event lines go to standard error
  LeanFM.EventLog.sink.set (some stderr)
  stderr.putStrLn s!"leanfm-mcp on standard input and output; resources read from {← IO.currentDir}"
  stderr.flush
  -- the view's first look as quick as its second (selfhost.requirements.tree); never delays a request
  let _ ← IO.asTask (do LeanFM.ProjectView.warmVerdicts; LeanFM.MCP.warmSuggestions) Task.Priority.dedicated
  stdioLoop (← IO.getStdin) (← IO.getStdout) stderr
  -- standard input ended: end now, not after the warming task, whose verdicts nobody is left to read
  (← IO.getStdout).flush
  IO.Process.exit 0

def main (args : List String) : IO UInt32 := do
  -- every environment variable is checked before serving, so a bad one stops the process now
  -- (selfhost.env.startup); first: how long launch took to reach main (selfhost.env.launch)
  try LeanFM.Launch.read; LeanFM.CallLimits.configureFromEnv; LeanFM.Reduce.configureFromEnv; LeanFM.ModelCache.configureFromEnv catch e =>
    IO.eprintln s!"leanfm-mcp: {e}"
    return 2
  -- projects outside the checkout: a relative DIR is taken from where the server started
  let startDir ← IO.currentDir
  let (projects, rest) ← match LeanFM.ProjectRoots.split args with
    | .ok r => pure (r.1.map (LeanFM.ProjectRoots.absolute startDir), r.2)
    | .error why => IO.eprintln s!"{why}\n{usage}"; return 2
  match parseArgs rest with
  | .error why =>
      IO.eprintln s!"{why}\n{usage}"
      return 2
  | .ok a =>
    if !a.stdio then
      IO.eprintln s!"leanfm-mcp serves MCP only on standard input and output: give --stdio\n{usage}"
      return 2
    if a.through then
      -- the child is given the same arguments, less --through, and starts where this one started
      serveThrough (args.filter (· != "--through"))
    else serveStdio a.root projects

end LeanFM.McpServer

def main (args : List String) : IO UInt32 :=
  LeanFM.McpServer.main args
