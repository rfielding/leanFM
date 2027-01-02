import LeanFM.MCP
import LeanFM.CallLimitsHost
import LeanFM.MCPHost
import LeanFM.SessionCtl.FaithfulTests
import LeanFM.Session.TypestateViewTests
import LeanFM.Session.IdentityTests

open Lean
open LeanFM.MCP
open LeanFM.MCPHost

def assertContains (label haystack needle : String) : IO Unit :=
  if haystack.contains needle then IO.println s!"ok: {label}"
  else throw <| IO.userError s!"{label}: expected {needle}"

/-- The navigator's stages for the view's smoke test (clause selfhost.mcp.session.navigator),
answered as project_view would, with the switch still off. -/
def projectViewResults : IO Json := do
  let pv (args : List (String × Json)) : IO Json := do
    match ← LeanFM.ProjectView.answer (Json.mkObj args) with
    | .ok (text, body) => pure (Json.mkObj [("content", Json.arr #[Json.mkObj [("type", "text"), ("text", text)]]), ("structuredContent", body)])
    | .error e => throw <| IO.userError s!"project_view {Json.mkObj args |>.compress}: {e.text}"
  let protocols ← pv [("stage", "requirements"), ("section", "protocols")]
  let firstProtocol := (((((protocols.getObjValD "structuredContent").getObjValD "page").getObjValD "items").getArr?).toOption.getD #[])[0]?.getD (Json.str "")
  -- every page of the code listing, as the view asks for them in turn
  let mut codePages : Array Json := #[]
  let mut offset : Option Nat := some 0
  while offset.isSome && codePages.size < 30 do
    let pg ← pv [("stage", "code"), ("offset", toJson offset.get!)]
    codePages := codePages.push pg
    offset := (((pg.getObjValD "structuredContent").getObjValD "page").getObjValAs? Nat "next").toOption
  return Json.mkObj [
    ("list", ← pv []), ("book", ← pv [("stage", "book"), ("page", (2 : Nat))]),
    ("requirements", ← pv [("stage", "requirements")]),
    ("sections", Json.mkObj [("tasks", ← pv [("stage", "requirements"), ("section", "tasks")]), ("protocols", protocols),
      ("clauses", ← pv [("stage", "requirements"), ("section", "clauses")]),
      ("requirements", ← pv [("stage", "requirements"), ("section", "requirements")]),
      ("implementations", ← pv [("stage", "requirements"), ("section", "implementations")]),
      ("table", ← pv [("stage", "requirements"), ("section", "table")]),
      ("properties", ← pv [("stage", "requirements"), ("section", "properties"), ("task", "selfhost_workflow")]),
      ("transitions", ← pv [("stage", "requirements"), ("section", "transitions"), ("task", "selfhost_workflow")])]),
    ("protocol", ← pv [("stage", "requirements"), ("file", firstProtocol)]),
    ("specFile", ← pv [("stage", "requirements"), ("file", "LeanFM/LLMGenerated/SelfHosting.lean")]),
    ("impl", ← pv [("stage", "impl")]),
    ("code", Json.arr codePages), ("codeFile", ← pv [("stage", "code"), ("file", "LeanFM/ProjectView.lean")]),
    ("maqam", Json.mkObj [("zig", ← pv [("project", "Maqam"), ("stage", "code")]),
      ("rust", ← pv [("project", "Maqam"), ("stage", "code"), ("impl", "rust")])])]

-- a requirement written sorry has no formula: a Lean proof marks it under Lean, not under CTL
-- (selfhost.requirements.table); one with a formula keeps its CTL mark
#guard
  let marks (kind : String) :=
    let ev := Json.mkObj [("evidence", true), ("id", "x"), ("kind", "proof"), ("met", true), ("status", "proved")]
    (LeanFM.ProjectView.tableRow (Json.mkObj [("id", "x"), ("kind", kind), ("met", true)]) #[ev]).getObjValD "marks"
  (marks "sorry").getObjValD "ctl" == Json.bool false && (marks "sorry").getObjValD "lean" == Json.bool true &&
    (marks "formula").getObjValD "ctl" == Json.bool true

/-- project_view is unlisted and refused while the switch is off, as server_logs is. -/
def projectViewOffTests (offList : String) : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  expect "MCP does not list project_view on a host that has not enabled it" (!offList.contains "\"project_view\"")
  let pvOff ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":77,\"method\":\"tools/call\",\"params\":{\"name\":\"project_view\",\"arguments\":{\"stage\":\"book\"}}}"
  expect "MCP refuses project_view where it is off" (pvOff.body.contains "project_view is off on this host")

/-- server_info (clause selfhost.mcp.server-info, LeanFM/ServerInfo.lean): off, unlisted and refused, and
serverInfo.version without a commit, until the executable turns the switch on. -/
def serverInfoOffTests (offList : String) : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  expect "MCP does not list server_info on a host that has not enabled it" (!offList.contains "\"server_info\"")
  let off ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":78,\"method\":\"tools/call\",\"params\":{\"name\":\"server_info\",\"arguments\":{}}}"
  expect "MCP refuses server_info where it is off" (off.body.contains "server_info is off on this host" && !off.body.contains "\"commit\"")
  LeanFM.ServerInfo.capture
  let init ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":79,\"method\":\"initialize\",\"params\":{}}"
  expect "MCP serverInfo.version names no commit where server_info is off" (init.body.contains "\"version\":\"0.1.0\"")

/-- server_info once enabled and captured in the checkout: its commit is git's HEAD. -/
def serverInfoTests : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  let list ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":80,\"method\":\"tools/list\"}"
  expect "MCP lists server_info once enabled" (list.body.contains "\"name\":\"server_info\"")
  let r ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":81,\"method\":\"tools/call\",\"params\":{\"name\":\"server_info\",\"arguments\":{}}}"
  let sc := ((Json.parse r.body).toOption.getD Json.null).getObjValD "result" |>.getObjValD "structuredContent"
  let head := ((← IO.Process.output { cmd := "git", args := #["rev-parse", "HEAD"] }).stdout.splitOn "\n").headD ""
  let commit := (sc.getObjValAs? String "commit").toOption.getD ""
  expect "server_info's commit is git rev-parse HEAD" (LeanFM.ServerInfo.isCommit head && commit == head)
  expect "server_info counts changed files and is not stale" ((sc.getObjValAs? Nat "changedFiles").isOk && (sc.getObjValAs? Bool "stale").toOption == some false)
  let init ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"initialize\",\"params\":{}}"
  expect "MCP serverInfo.version names the short commit where server_info is on" (init.body.contains s!"\"version\":\"0.1.0+{(head.take 12).toString}")
  let arg ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"tools/call\",\"params\":{\"name\":\"server_info\",\"arguments\":{\"cmd\":\"ls\"}}}"
  expect "server_info refuses an argument" (arg.body.contains "server_info takes no arguments" && !arg.body.contains "\"commit\"")
  expect "isCommit accepts 40 and 64 lowercase hex digits only"
    (LeanFM.ServerInfo.isCommit (String.ofList (List.replicate 40 'a')) && LeanFM.ServerInfo.isCommit (String.ofList (List.replicate 64 '0')) &&
     !LeanFM.ServerInfo.isCommit (String.ofList (List.replicate 39 'a')) && !LeanFM.ServerInfo.isCommit (String.ofList (List.replicate 40 'A')) &&
     !LeanFM.ServerInfo.isCommit "main" && !LeanFM.ServerInfo.isCommit "fatal: not a git repository: /home/x/.git")
  expect "server_info is stale only when the executable is newer than at start"
    (LeanFM.ServerInfo.isStale 100 101 && !LeanFM.ServerInfo.isStale 100 100)

/-- Session tools load a project's protocol a file at a time (clause selfhost.mcp.session.project-files).
LeanFM and GoServer are committed, so every protocol file either lists must load through
`{project, file}` and check cleanly (session_check answers, not rejected); LeanFM's own protocol has
no review findings. Refusals: a file not listed, a path out of the root, a project not listed,
file together with lean, and project and file while project_view is off. -/
def projectFilesOffTests : IO Unit := do
  let r ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":90,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"project\":\"LeanFM\",\"file\":\"LeanFM/LLMGenerated/LeanFM.leanfm\"}}}"
  if r.body.contains "is off on this host" && r.body.contains "\"isError\":true" then IO.println "ok: a session tool reads no project file while project_view is off"
  else throw <| IO.userError s!"failed: project file read while off: {r.body.take 300}"

def projectFilesTests : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  let call (tool : String) (args : Json) : IO Json := do
    let req := Json.mkObj [("jsonrpc", "2.0"), ("id", (91 : Nat)), ("method", "tools/call"),
      ("params", Json.mkObj [("name", Json.str tool), ("arguments", args)])]
    let r ← dispatch req.compress
    match Json.parse r.body with
    | .ok j => pure (j.getObjValD "result")
    | .error e => throw <| IO.userError s!"{tool}: unparsable answer {e}"
  let rejected (j : Json) : Bool := (j.getObjValAs? Bool "isError").toOption.getD false
  let reason (j : Json) : String := ((j.getObjValD "structuredContent").getObjValAs? String "reason").toOption.getD ""
  for project in ["LeanFM", "GoServer"] do
    let mut files : Array String := #[]
    let mut offset : Option Nat := some 0
    while offset.isSome && files.size < 2000 do
      let .ok (_, body) ← LeanFM.ProjectView.answer (Json.mkObj [("project", Json.str project), ("stage", "requirements"),
        ("section", "protocols"), ("offset", toJson offset.get!)]) | throw <| IO.userError s!"{project}: protocols not listed"
      let pg := body.getObjValD "page"
      files := files ++ (((pg.getObjValD "items").getArr?).toOption.getD #[]).filterMap (·.getStr?.toOption)
      offset := (pg.getObjValAs? Nat "next").toOption
    expect s!"{project} lists protocol files" (!files.isEmpty)
    for f in files do
      let r ← call "session_check" (Json.mkObj [("project", Json.str project), ("file", Json.str f)])
      -- a file of a mistakes/ directory is an example written to fail (video/lean-tutorial/mistakes)
      if (f.splitOn "/").contains "mistakes" then
        if !rejected r then throw <| IO.userError s!"failed: {project} {f} was written to fail and loaded"
      -- a file holding only implementation blocks has no protocol to load, and says so
      else if rejected r && !(reason r).contains "holds only implementation blocks" then
        throw <| IO.userError s!"failed: {project} {f} does not load cleanly: {reason r}"
      -- and opens in the explorer as the view opens it, with its requirements attached
      -- (GoServer's was once refused there, its attached requirements counted as sent)
      else if !rejected r then
        let x ← call "session_explore" (Json.mkObj [("project", Json.str project), ("file", Json.str f)])
        if rejected x then throw <| IO.userError s!"failed: {project} {f} checks but session_explore refuses it: {reason x}"
    IO.println s!"ok: every one of the {files.size} {project} protocol files loads through project and file, checks and opens in the explorer"
  let ps ← LeanFM.ProjectView.projects
  let some lean := ps[0]? | throw <| IO.userError "no LeanFM project"
  let files ← LeanFM.ProjectView.protocolFiles lean
  expect "LeanFM lists its own protocol first" (files.1[0]? == some "LeanFM/LLMGenerated/LeanFM.leanfm")
  let own ← call "session_review" (Json.mkObj [("project", "LeanFM"), ("file", "LeanFM/LLMGenerated/LeanFM.leanfm")])
  expect "LeanFM's own protocol reviews with no findings"
    (!rejected own && (((own.getObjValD "structuredContent").getObjValAs? String "reading").toOption.getD "").contains "no findings")
  let ex ← call "session_explore" (Json.mkObj [("project", "LeanFM"), ("file", "LeanFM/LLMGenerated/LeanFM.leanfm")])
  expect "session_explore opens LeanFM's own protocol by project and file" (!rejected ex && ex.compress.contains "LeanFMMcp")
  -- argumentBytes counts only what the client sent (selfhost.mcp.limits): GoServer's requirements,
  -- attached by the server for the tree, once pushed its explore over 64 KiB
  let gx ← call "session_explore" (Json.mkObj [("project", "GoServer"), ("file", "spec/GoServer.leanfm")])
  expect "session_explore opens GoServer's protocol by project and file, its attached requirements not counted as sent"
    (!rejected gx && (((gx.getObjValD "structuredContent").getObjValAs? String "verdict").toOption.getD "") == "outlined")
  -- the tree in two answers, each within what an MCP host takes (selfhost.requirements.tree): GoServer's
  -- whole tree, 131,535 characters in one answer, was replaced by an error and its view said "refused"
  let raw (args : Json) : IO String := do
    let req := Json.mkObj [("jsonrpc", "2.0"), ("id", (92 : Nat)), ("method", "tools/call"),
      ("params", Json.mkObj [("name", "session_explore"), ("arguments", args)])]
    return (← dispatch req.compress).body
  let goArgs := Json.mkObj [("project", "GoServer"), ("file", "spec/GoServer.leanfm")]
  let gOutline ← raw goArgs
  let gsc := gx.getObjValD "structuredContent"
  let rowsCall := gsc.getObjValD "requirementsCall"
  expect "GoServer's outline answer is within the host's limit, names the rows left out and the call that answers them"
    (LeanFM.MCPHost.compactReply gOutline == gOutline && (gsc.getObjValAs? Nat "requirementsLeft").toOption.any (· > 0) &&
     rowsCall == Json.mkObj [("project", "GoServer"), ("file", "spec/GoServer.leanfm"), ("requirementRows", Json.bool true)])
  let gRows ← raw rowsCall
  let rowsOf (body : String) : Array Json := match Json.parse body with
    | .ok j => (((j.getObjValD "result").getObjValD "structuredContent").getObjValD "tree").getArr?.toOption.getD #[]
    | .error _ => #[]
  let idOf (n : Json) : Option Nat := (n.getObjValAs? Nat "id").toOption
  let gr := rowsOf gRows
  let go := rowsOf gOutline
  let shared := go.filter fun n => gr.any (idOf · == idOf n)
  expect "GoServer's rows answer is within the host's limit and holds requirement nodes alone"
    (LeanFM.MCPHost.compactReply gRows == gRows && !gr.isEmpty &&
     gr.all fun n => !["protocol", "message", "branch", "choice"].contains ((n.getObjValAs? String "kind").toOption.getD ""))
  expect "the two answers share only the nodes the outline hangs from, each the same node in both"
    (!shared.isEmpty && shared.size < 4 && shared.all fun n => gr.any (· == n))
  let refusedRows ← call "session_explore" (Json.mkObj [("lean", "protocol P (A, B) { M from A to B; }"), ("requirementRows", Json.bool true)])
  expect "requirementRows over lean text is refused, naming project and file" (rejected refusedRows && (reason refusedRows).contains "project and file")
  -- kept suggestions (selfhost.mcp.model-token): the same suggesting call again is answered kept
  let ask := "protocol Ask (C, S) {\n  q: Q from C to S;\n  A from S to C cause q;\n}\n"
  let s1 ← call "session_ctl" (Json.mkObj [("lean", Json.str ask)])
  let s2 ← call "session_ctl" (Json.mkObj [("lean", Json.str ask)])
  let s3 ← call "session_ctl" (Json.mkObj [("lean", Json.str (ask.replace "A from" "B from"))])
  let sc (j : Json) (k : String) := ((j.getObjValD "structuredContent").getObjValD k)
  expect "a suggesting session_ctl asked again with the same arguments is answered kept, the same"
    (sc s2 "cache" == Json.str "kept" && sc s1 "cache" != Json.str "kept" && sc s1 "suggestions" == sc s2 "suggestions")
  expect "a kept suggestion is never answered for other arguments" (sc s3 "cache" != Json.str "kept")
  -- a protocol view with no run is kept by its arguments (selfhost.session.load)
  let v1 ← call "protocol_view" (Json.mkObj [("lean", Json.str ask)])
  let v2 ← call "protocol_view" (Json.mkObj [("lean", Json.str ask)])
  let v3 ← call "protocol_view" (Json.mkObj [("lean", Json.str (ask.replace "A from" "B from"))])
  expect "a protocol view asked again with the same arguments is answered kept, the same drawing"
    (sc v2 "cache" == Json.str "kept" && sc v1 "cache" != Json.str "kept" && sc v1 "drawing" == sc v2 "drawing")
  expect "a kept protocol view is never answered for other text" (sc v3 "cache" != Json.str "kept")
  -- every CTL answer states its assumptions (selfhost.mcp.logic.assumptions-stated)
  let sf ← call "session_ctl" (Json.mkObj [("lean", Json.str ask), ("formula", Json.str "(stronglyImplies (on Q) (inevitably (on A)))")])
  expect "session_ctl over a formula begins its reading with the assumptions it was checked under"
    (!rejected sf && ((sc sf "reading").getStr?.toOption.getD "").startsWith "Assuming no message is lost and no role crashes: " &&
      sc sf "verdict" == Json.str "proved")
  let big := "-- " ++ "".pushn 'x' 70000 ++ "\nprotocol P (A, B) {\n  M from A to B;\n}\n"
  let forged ← call "session_check" (Json.mkObj [("lean", Json.str big), ("_file", "x.leanfm")])
  expect "a client's own _file does not exempt the protocol it sends" (rejected forged && forged.compress.contains "arguments exceed")
  -- where a client starts (selfhost.mcp.introduction)
  let intro ← call "introduction" (Json.mkObj [])
  let ib := intro.getObjValD "structuredContent"
  expect "introduction answers the rule, LeanFM's requirement files, standings and next calls"
    (!rejected intro && ((ib.getObjValAs? String "rule").toOption.getD "").contains "strong implication" &&
     ib.compress.contains "LeanFM/LLMGenerated/LeanFM.leanfm" && (ib.getObjValD "standing").getObjValD "proved" != Json.null &&
     ((ib.getObjValD "next").getArr?.toOption.getD #[]).any fun c => (c.getObjValAs? String "tool").toOption == some "session_explore")
  let badIntro ← call "introduction" (Json.mkObj [("project", "NoSuchProject")])
  expect "introduction refuses an unknown project, naming the projects" (rejected badIntro && (reason badIntro).contains "LeanFM")
  -- the setup script, computed and never run (selfhost.setup)
  let setup ← call "setup_script" (Json.mkObj [("target", "book")])
  let sb := setup.getObjValD "structuredContent"
  let depNames := ((sb.getObjValD "dependencies").getArr?.toOption.getD #[]).filterMap (·.getObjValAs? String "name" |>.toOption)
  expect "setup_script answers ./setup.sh's text and the book target's list, build's programs included"
    (!rejected setup && (sb.getObjValAs? String "script").toOption == some LeanFM.Deps.script &&
     depNames.contains "TeX Live" && depNames.any (·.startsWith "elan") && !depNames.contains "FFmpeg")
  let badSetup ← call "setup_script" (Json.mkObj [("target", "everything")])
  expect "setup_script refuses an unknown target, naming the targets" (rejected badSetup && (reason badSetup).contains "videos")
  expect "the instructions begin by telling the client to call introduction" (LeanFM.MCP.instructions.startsWith "Call introduction first")
  -- the tree carries the file's requirements with their standings (selfhost.requirements.tree)
  let treeOf (r : Json) : Array Json := ((r.getObjValD "structuredContent").getObjValD "tree").getArr?.toOption.getD #[]
  let label (n : Json) : String := (n.getObjValAs? String "label").toOption.getD ""
  let kind (n : Json) : String := (n.getObjValAs? String "kind").toOption.getD ""
  -- the tree as the view puts it together: the rows' answer, then the outline's nodes it lacks
  let exRows ← call "session_explore" ((ex.getObjValD "structuredContent").getObjValD "requirementsCall")
  let rowIds := (treeOf exRows).filterMap fun n => (n.getObjValAs? Nat "id").toOption
  let t := treeOf exRows ++ (treeOf ex).filter fun n => !((n.getObjValAs? Nat "id").toOption.any rowIds.contains)
  expect "the outline's answer of LeanFM's protocol leaves rows out and the rows' answer gives them"
    (((ex.getObjValD "structuredContent").getObjValAs? Nat "requirementsLeft").toOption.any (· > 0) && !rejected exRows &&
     (treeOf ex).size < t.size)
  expect "session_explore by file has a requirements node"
    (t.any fun n => kind n == "requirements" && (label n).startsWith "requirements: ")
  expect "the McpCall requirement stands proved, with its conform evidence under it"
    (t.any (fun n => kind n == "requirement" && label n == "proved · selfhost.session.event_log: Every MCP request a server takes is answered") &&
     t.any (fun n => kind n == "evidence" && (label n).contains "conform LeanFM/LLMGenerated/runs/mcp-call.jsonl"))
  -- a run says what kind of test it is, from the processes that wrote it (selfhost.requirements.standing):
  -- the viewer's log is written by the server and the browser's host, so it is an integration test; the
  -- McpCall log names no writer, so it says neither
  expect "a log two processes wrote is shown as an integration test, and one naming no writer as neither"
    (t.any (fun n => kind n == "evidence" && (label n).contains "conform LeanFM/LLMGenerated/runs/leanfm-mcp.jsonl (integration test: 2 processes)") &&
     t.all (fun n => !(kind n == "evidence" && (label n).contains "mcp-call.jsonl (")))
  let ev1 (a : String) : Json := Json.mkObj [("id", Json.str a), ("actor", "svc@1"), ("label", "X")]
  expect "one writing process is a unit test, none is unstated"
    (LeanFM.ProjectView.runScope (.ok (Json.arr #[ev1 "a", ev1 "b"])) == [("scope", Json.str "unit"), ("processes", toJson (1 : Nat))] &&
     LeanFM.ProjectView.runScope (.ok (Json.arr #[Json.mkObj [("id", "a")]])) == [("scope", Json.str "unstated"), ("processes", toJson (0 : Nat))])
  let forged ← call "session_explore" (Json.mkObj [("project", "LeanFM"), ("file", "LeanFM/LLMGenerated/LeanFM.leanfm"),
    ("_requirements", Json.arr #[Json.mkObj [("id", "forged"), ("standing", "proved")]])])
  let parentOf (n : Json) : Option Nat := (n.getObjValAs? Nat "parent").toOption
  let ids := t.filterMap fun n => (n.getObjValAs? Nat "id").toOption
  let roots := t.filter fun n => match parentOf n with | some q => !ids.contains q | none => true
  expect "the tree is the list: one root, the requirements node"
    (roots.size == 1 && roots.all fun n => kind n == "requirements")
  expect "the implicit requirements of every LeanFM app are rows"
    (t.any (fun n => label n == "proved · protocol: LeanFMMcp checks with no issues") && t.any (fun n => label n == "proved · LeanFMMcp can always end"))
  expect "the first requirement row is the root protocol, labelled protocol:"
    ((t.filter (kind · == "requirement"))[0]?.map label == some "proved · protocol: selfhost.session.real_events: The MCP conversation follows LeanFMMcp")
  expect "the protocol's structure sits under a requirement row"
    (t.any fun n => kind n == "protocol" && (parentOf n).any fun q => t.any fun m => (m.getObjValAs? Nat "id").toOption == some q && kind m == "requirement")
  expect "every protocol of the file has its interaction diagram under a requirement row"
    (["LeanFMMcp", "McpCall", "ServerStart"].all fun q => t.any fun n => kind n == "definition" && label n == s!"interaction diagram of {q}" &&
      (parentOf n).any fun r => t.any fun m => (m.getObjValAs? Nat "id").toOption == some r && kind m == "requirement")
  expect "the root's first child is all CTL, holding every formula"
    (match t.toList with
     | _ :: first :: _ => kind first == "ctl" && (label first).startsWith "all CTL: " &&
         t.any (fun n => kind n == "formula" && label n == "(stronglyImplies (on Call) (inevitably (on Answer)))" && parentOf n == (first.getObjValAs? Nat "id").toOption)
     | _ => false)
  expect "a caller's _requirements is ignored" (!((treeOf forged).any fun n => (label n).contains "forged"))
  let plain ← call "session_explore" (Json.mkObj [("lean", "protocol P (A, B) { M from A to B; }"),
    ("_requirements", Json.arr #[Json.mkObj [("id", "forged"), ("standing", "proved")]])])
  expect "session_explore of lean text has no requirements node" (!((treeOf plain).any fun n => kind n == "requirements"))
  -- a caller's machines are never drawn (selfhost.mcp.protocol-view.handler-machine): text with a bound message
  let forgedMachine := Json.mkObj [("machines", Json.arr #[Json.mkObj [("handler", "H.onM"), ("rows", Json.arr #[Json.str "(final forged)"]),
    ("nodes", Json.arr #[Json.mkObj [("name", "forged"), ("expanded", Json.bool true)]]), ("edges", Json.arr #[])]])]
  let bound ← call "protocol_view" (Json.mkObj [("lean", "protocol P (A, B) { m: M from A to B handled by H.onM; }"), ("node", toJson (1 : Nat)),
    ("_handlerMachines", forgedMachine)])
  expect "a caller's _handlerMachines is ignored" (!(rejected bound) && !(toString bound).contains "forged")
  for (label, args, needle) in [
      ("a file that is not a listed protocol", Json.mkObj [("file", "LeanFM.lean")], "protocol files listed"),
      ("a path out of the root", Json.mkObj [("project", "GoServer"), ("file", "../../LeanFM/LLMGenerated/LeanFM.leanfm")], "protocol files listed"),
      ("an absolute path", Json.mkObj [("file", "/etc/passwd")], "protocol files listed"),
      ("a project not listed", Json.mkObj [("project", "projects/GoServer"), ("file", "x.leanfm")], "project must be one of"),
      ("file together with lean", Json.mkObj [("file", "LeanFM/LLMGenerated/LeanFM.leanfm"), ("lean", "protocol P (A, B) { M from A to B; }")], "not both"),
      ("project without file", Json.mkObj [("project", "GoServer")], "file must be")] do
    let r ← call "session_check" args
    expect s!"a session tool refuses {label}" (rejected r && (reason r).contains needle)

/-- The crash view's numbers and the text's requirement marks over a project file (selfhost.mcp.protocol-view.crash,
selfhost.mcp.protocol-view.requirement-marks), with the project tools on and a registry of the test's own. -/
def crashViewProjectTests : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  let was ← LeanFM.DiagramRegistry.registryPath.get
  let reg := System.FilePath.mk ".cache" / "tests" / "crash-diagrams.jsonl"
  LeanFM.DiagramRegistry.registryPath.set reg
  if ← reg.pathExists then IO.FS.removeFile reg
  try
    -- a crash drawing's number remembers its roles down, and diagram N draws it again so (selfhost.mcp.protocol-view.crash)
    let supAt (down : List String) : IO String := do
      let r ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 101), ("method", "tools/call"), ("params", Json.mkObj [("name", "protocol_view"),
        ("arguments", Json.mkObj [("project", "LeanFM"), ("file", "examples/sessions/Supervised.leanfm"), ("outline", Json.bool false), ("node", toJson (0 : Nat)),
          ("down", Json.arr (down.map Json.str).toArray)])])]).compress
      pure r.body
    let up ← supAt []
    let aDown ← supAt ["SupA"]
    let aDownAgain ← supAt ["SupA"]
    let numOf (body : String) : Option Nat := match Json.parse body with
      | .ok j => ((((j.getObjValD "result").getObjValD "structuredContent").getObjValD "drawing").getObjValAs? Nat "diagram").toOption
      | .error _ => none
    expect s!"a drawing with SupA down has its own number, kept when drawn again ({numOf up}, {numOf aDown}, {numOf aDownAgain})"
      (numOf up != none && numOf aDown != none && numOf up != numOf aDown && numOf aDown == numOf aDownAgain)
    let redrawn ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 102), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [("n", toJson ((numOf aDown).getD 0))])])]).compress
    let plain ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 104), ("method", "tools/call"), ("params", Json.mkObj [("name", "protocol_view"),
      ("arguments", Json.mkObj [("project", "LeanFM"), ("file", "examples/sessions/Supervised.leanfm"), ("outline", Json.bool false), ("node", toJson (0 : Nat))])])]).compress
    expect "no roles down is the same drawing as down left out, one number" (numOf plain.body == numOf up)
    expect "diagram N of a crash drawing draws it again with its roles down" (redrawn.body.contains "drawn with SupA down" && redrawn.body.contains "lost StopA")
    -- the text marks each requirement entry's standing, and what it was checked under (selfhost.mcp.protocol-view.requirement-marks)
    let marked ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 103), ("method", "tools/call"), ("params", Json.mkObj [("name", "protocol_view"),
        ("arguments", Json.mkObj [("project", "LeanFM"), ("file", "examples/sessions/Supervised.leanfm")])])]).compress
    let marksOf : List Json := match Json.parse marked.body with
      | .ok j => (((((j.getObjValD "result").getObjValD "structuredContent").getObjValD "requirements").getObjValD "marks").getArr?.toOption.getD #[]).toList
      | .error _ => []
    let mk (id : String) := marksOf.find? fun m => (m.getObjValAs? String "id").toOption == some id
    expect "protocol_view marks the assumption assumed, and the entry checked under it proved, naming it"
      (match mk "One supervisor is always up", mk "SupB restarts SupA" with
       | some a, some b => a.getObjValD "standing" == Json.str "assumed" && a.getObjValD "line" == toJson (61 + 1 : Nat) &&
           b.getObjValD "standing" == Json.str "proved" && b.getObjValD "under" == Json.arr #[Json.str "One supervisor is always up"]
       | _, _ => false)
    expect "the requirement rows stay out of the protocol view's tree" (!marked.body.contains "\"kind\":\"requirements\"")
  finally
    LeanFM.DiagramRegistry.registryPath.set was

/-- project_view (LeanFM/ProjectView.lean, clause selfhost.mcp.session.navigator): the navigator's
stages, read-only, inside each project root. Runs with the switch on. -/
def projectViewTests : IO Unit := do
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  let pvList ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":78,\"method\":\"tools/list\"}"
  expect "MCP lists project_view once enabled, drawn by the session view"
    (pvList.body.contains "\"name\":\"project_view\"" && LeanFM.MCP.projectViewTool.compress.contains "ui://leanfm/session-view")
  let pvCall (args : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":79,\"method\":\"tools/call\",\"params\":{\"name\":\"project_view\",\"arguments\":" ++ args ++ "}}")
    pure r.body
  let names ← pvCall "{}"
  -- project_view's size is a limit like any other (selfhost.mcp.limits): too small is refused, naming
  -- answerChars and how to raise it; raised, by argument or by the LeanFM-Limits header, it answers
  let small ← pvCall "{\"limits\":{\"answerChars\":50}}"
  let header ← LeanFM.MCP.dispatchWith "{\"jsonrpc\":\"2.0\",\"id\":80,\"method\":\"tools/call\",\"params\":{\"name\":\"project_view\",\"arguments\":{}}}" (some "answerChars=200000, fileChars=100000")
  let unknown ← pvCall "{\"limits\":{\"pages\":5}}"
  expect "project_view's answer size is the answerChars limit: refused when too small, naming how to raise it; the LeanFM-Limits header is taken, not refused"
    (small.contains "the answerChars limit" && small.contains "LeanFM-Limits: answerChars=" &&
     header.body.contains "\"result\"" && !header.body.contains "is not one of them" && unknown.contains "pages")
  expect "project_view lists LeanFM first and the projects with a manifest"
    (names.contains "\"projects\":[\"LeanFM\",\"GoServer\"" && names.contains "PaxosKV")
  for bad in ["projects/GoServer", "../GoServer", "/etc", "GoServer/.."] do
    let r ← pvCall ("{\"project\":\"" ++ bad ++ "\",\"stage\":\"book\"}")
    expect s!"project_view refuses the project {bad}" (r.contains "project must be one of LeanFM")
  let extra ← pvCall "{\"stage\":\"book\",\"message\":\"hello\"}"
  expect "project_view takes no message argument" (extra.contains "message is not one of them")
  -- no chat stage: the conversation happens in the agent (selfhost.mcp.session.navigator)
  let lchat ← pvCall "{\"stage\":\"chat\"}"
  expect "project_view has no chat stage" (lchat.contains "stage must be one of book, requirements, impl, code")
  let lbook ← pvCall "{\"stage\":\"book\",\"page\":3}"
  expect "project_view book returns a page image of at most 48000 bytes and the page count"
    ((lbook.contains "\"mimeType\":\"image/png\"" || lbook.contains "\"mimeType\":\"image/jpeg\"") && lbook.contains "\"data\":\"" &&
      lbook.contains "\"page\":3" && lbook.contains "\"pages\":" && lbook.length < LeanFM.ProjectView.maxAnswerChars)
  let lbook2 ← pvCall "{\"stage\":\"book\",\"page\":3}"
  expect "project_view book answers a page again from its cache, without a render" (lbook2.contains "\"cached\":true")
  let slow ← LeanFM.ProjectView.runBounded "sleep" #["5"] 300
  expect "a render that outlives its limit is killed and refused" (match slow with | .error e => e.contains "ran longer" | .ok _ => false)
  -- kept verdicts (selfhost.requirements.tree): the second look at GoServer's rows checks nothing again
  -- (first here: nothing in this process has looked at GoServer's requirements yet)
  let t0 ← IO.monoMsNow
  let g1 ← pvCall "{\"project\":\"GoServer\",\"stage\":\"requirements\"}"
  let t1 ← IO.monoMsNow
  let g2 ← pvCall "{\"project\":\"GoServer\",\"stage\":\"requirements\"}"
  let t2 ← IO.monoMsNow
  expect s!"a second project_view of GoServer's requirements answers the same from kept verdicts, at least five times faster ({t1 - t0} ms, then {t2 - t1} ms)"
    (g1 == g2 && (t2 - t1) * 5 ≤ t1 - t0)
  -- every stage and section answers under the bound, for LeanFM and for GoServer
  for proj in ["LeanFM", "GoServer"] do
    for args in ["\"stage\":\"requirements\"", "\"stage\":\"code\"", "\"stage\":\"book\"",
        "\"stage\":\"requirements\",\"section\":\"tasks\"", "\"stage\":\"requirements\",\"section\":\"clauses\"",
        "\"stage\":\"requirements\",\"section\":\"protocols\""] do
      let r ← pvCall ("{\"project\":\"" ++ proj ++ "\"," ++ args ++ "}")
      expect s!"project_view {proj} \{{args}} answers under {LeanFM.ProjectView.maxAnswerChars} characters"
        (r.length < LeanFM.ProjectView.maxAnswerChars + 200 && !r.contains "\"error\"")
  let ping := "protocol P (A, B) {\n  M from A to B;\n}\n"
  let pong := "protocol P (A, B) {\n  M from A to B;\n  N from B to A;\n}\n"
  let φ : LeanFM.Session.Text.Pointer := .formula "P" "(possibly (on N))"
  let _ ← LeanFM.RequirementCtl.checkPointerKept ping φ
  let changed ← LeanFM.RequirementCtl.checkPointerKept pong φ
  expect "a kept verdict is never given for another text"
    (changed.verdict == (LeanFM.RequirementCtl.checkPointer pong φ).verdict &&
     changed.verdict != (LeanFM.RequirementCtl.checkPointer ping φ).verdict)
  let big := Json.mkObj [("text", Json.str ("".pushn 'x' 80000))]
  expect "an answer built over the bound is refused, naming it"
    (match LeanFM.ProjectView.bounded "t" "" big with | .error e => e.text.contains "70000-character bound" && e.kind == .overBound | .ok _ => false)
  expect "an item over 8000 characters is cut and marked"
    (let c := LeanFM.ProjectView.fitItem big; c.compress.length < 8100 && c.getObjValD "cut" == Json.bool true)
  let lreq ← pvCall "{\"stage\":\"requirements\"}"
  expect "project_view requirements for LeanFM lists its sections with counts"
    (lreq.contains "\"sections\"" && lreq.contains "\"name\":\"tasks\"" && lreq.contains "\"name\":\"clauses\"" && lreq.contains "\"name\":\"protocols\"" && !lreq.contains "selfhost_workflow")
  let ltasks ← pvCall "{\"stage\":\"requirements\",\"section\":\"tasks\"}"
  expect "project_view's tasks page carries the workflow task" (ltasks.contains "selfhost_workflow" && ltasks.contains "\"transitions\":")
  let lprops ← pvCall "{\"stage\":\"requirements\",\"section\":\"properties\",\"task\":\"selfhost_workflow\"}"
  expect "the workflow's properties page has its CTL formulas and a never proof" (lprops.contains "AF (" && lprops.contains "AG ¬(" && lprops.contains "\"mode\":\"never\"")
  -- LeanFM's tasks carry no where_ constraints: the constraints page answers, empty
  let lwhere ← pvCall "{\"stage\":\"requirements\",\"section\":\"constraints\",\"task\":\"selfhost_workflow\"}"
  expect "the constraints page of selfhost_workflow answers, with no where_ constraints"
    (lwhere.contains "\"total\":0" && !lwhere.contains "\"error\"")
  -- the clauses, page by page through next, reach the navigator clause
  let mut found := false
  let mut off : Option Nat := some 0
  let mut pages := 0
  while off.isSome && pages < 10 && !found do
    let r ← pvCall ("{\"stage\":\"requirements\",\"section\":\"clauses\",\"offset\":" ++ toString off.get! ++ "}")
    found := r.contains "selfhost.mcp.session.navigator"
    off := (((((← IO.ofExcept (Json.parse r)).getObjValD "result").getObjValD "structuredContent").getObjValD "page").getObjValAs? Nat "next").toOption
    pages := pages + 1
  expect s!"the clauses pages reach the navigator clause through next ({pages} pages)" (found && pages > 1)
  -- the requirement and implementation lists (selfhost.requirements.list, .map, selfhost.implementations.map)
  let overview := (((← IO.ofExcept (Json.parse lreq)).getObjValD "result").getObjValD "structuredContent").getObjValD "sections"
  let sec (n : String) := ((overview.getArr?).toOption.getD #[]).find? fun x => (x.getObjValAs? String "name").toOption == some n
  -- a clause an entry of LeanFM's map formalizes (its short name is the clause id) is not a sorry row
  let formalized := 10
  let nClauses := LeanFM.LLMGenerated.SelfHosting.clauses.length - formalized
  let num (j : Option Json) (k : String) : Nat := ((j.map (·.getObjValAs? Nat k |>.toOption)).join).getD 999999
  let rq := sec "requirements"
  let kinds := (rq.map (·.getObjValD "kinds"))
  -- the formulas are counted from LeanFM.leanfm's requirements block, so adding one needs no new number here
  let block := ((← IO.FS.readFile "LeanFM/LLMGenerated/LeanFM.leanfm").splitOn "requirements {").getLast!
  let nFormulas := (block.splitOn " satisfies (").length - 1
  -- a follows entry's pointer, after its =>, not the word in a requirement's English
  let nFollows := ((block.splitOn "\n").filter fun l => ((l.splitOn "\" => ").getLast!.splitOn " follows ").length > 1).length
  expect s!"the overview counts LeanFM's requirements: 1 protocol, {nFormulas} formulas and {nFollows} grammar followed (its requirements block), the clauses and twenty-one entries written sorry, the twenty-one Lean proves met as proved in Lean (22 theorems and walks), all {nFormulas + nFollows + 1 + 21} met, none failing"
    (num kinds "protocol" == 1 && num kinds "formula" == nFormulas && num kinds "follows" == nFollows && num kinds "sorry" == nClauses + 21 &&
     num rq "met" == nFormulas + nFollows + 1 + 21 && num rq "provedInLean" == 22 && num rq "failing" == 0)
  let im := sec "implementations"
  let leanImpl := (((im.map (·.getObjValD "implementations")).map (·.getArr?.toOption.getD #[])).getD #[]).find? fun x =>
    (x.getObjValAs? String "impl").toOption == some "Lean"
  let st := leanImpl.map (·.getObjValD "status")
  expect "the overview lists implementation Lean: 35 proved, thirteen by real runs and twenty-two by Lean (theorems and walks of the built code), and its fitted-throughput SLA tested by a reduce program over its load run (never proved), none sorry, none failing, 3 hints"
    (num st "proved" == 35 && num st "tested" == 1 && num st "sorry" == 0 && num st "failing" == 0 && num leanImpl "hints" == 3)
  let itemsOf (r : String) : IO (Array Json) := do
    pure ((((((← IO.ofExcept (Json.parse r)).getObjValD "result").getObjValD "structuredContent").getObjValD "page").getObjValD "items").getArr?.toOption.getD #[])
  let ritems ← itemsOf (← pvCall "{\"stage\":\"requirements\",\"section\":\"requirements\"}")
  let field (it : Json) (k : String) := (it.getObjValAs? String k).toOption.getD ""
  let isTrue (it : Json) (k : String) := it.getObjValD k == Json.bool true
  expect "section requirements opens the protocol in the explorer, met, with its faithful rules"
    (ritems.any fun it => field it "kind" == "protocol" && field it "viewer" == "explore" && isTrue it "met" &&
      field it "file" == "LeanFM/LLMGenerated/LeanFM.leanfm" && ((it.getObjValD "ctl").getObjValAs? Nat "ruleCount").toOption.getD 0 > 1)
  expect "every formula opens in the CTL view, proved and met, its CTL the formula"
    ((ritems.filter (field · "kind" == "formula")).size == nFormulas && (ritems.filter (field · "kind" == "formula")).all fun it =>
      field it "viewer" == "ctl" && field it "verdict" == "proved" && isTrue it "met" && (it.getObjValD "ctl").compress.contains (field it "formula"))
  expect "a formalized clause is listed by its entry, not as a sorry row"
    (!(ritems.any fun it => field it "id" == "selfhost.session.event-log" && field it "kind" == "sorry") &&
     ritems.any fun it => field it "formalizes" == "selfhost.session.event-log" && field it "short" == "selfhost.session.event_log")
  expect "the clauses are sorry: never met, never failing, shown as text"
    (ritems.any fun it => field it "id" == "selfhost.revision" && field it "kind" == "sorry" && isTrue it "sorry" &&
      !isTrue it "met" && !isTrue it "failing" && field it "viewer" == "text")
  let iitems ← itemsOf (← pvCall "{\"stage\":\"requirements\",\"section\":\"implementations\"}")
  expect "section implementations: a conforming run that meets the McpCall formula stands proved; no bare test or sorry remains"
    (iitems.any (fun it => field it "kind" == "conform" && field it "status" == "proved" && field it "verdict" == "tested") &&
     iitems.all (fun it => field it "kind" != "test") &&
     iitems.all (fun it => field it "kind" != "sorry"))
  expect "the implementation's own CTL is proved, and its hints convert to true"
    (iitems.any (fun it => field it "id" == "Every read of the project root is answered" && field it "verdict" == "proved" && isTrue it "met") &&
     (iitems.filter (field · "kind" == "hint")).size == 3 && (iitems.filter (field · "kind" == "hint")).all (field · "verdict" == "true"))
  -- failing entries, through checkRow on rows the files do not carry
  let lean ← LeanFM.ProjectView.projects
  match lean.find? (·.isLeanFM) with
  | some p =>
    let (protos, _) ← LeanFM.ProjectView.protocolFiles p
    let (files, _) ← LeanFM.ProjectView.readMapFiles p protos
    let implRow (extra : List (String × Json)) : Json := Json.mkObj ([("list", Json.str "implementations"), ("impl", Json.str "Lean"),
      ("file", Json.str "LeanFM/LLMGenerated/LeanFMImplementation.leanfm"), ("of", Json.str "LeanFM.LLMGenerated.LeanFM")] ++ extra)
    let chk (r : Json) := LeanFM.ProjectView.checkRow p protos files r
    let failing (r : Json) : IO Bool := do pure ((← chk r).getObjValD "failing" == Json.bool true)
    expect "a disproved formula of the implementation's own is failing"
      (← failing (implRow [("id", Json.str "x"), ("kind", Json.str "formula"), ("name", Json.str "LeanFMMcp"), ("formula", Json.str "(always (not (on Page)))")]))
    expect "a refinement that breaks a requirement is failing"
      (← failing (implRow [("id", Json.str "refines"), ("kind", Json.str "refines"), ("from", Json.str "LeanFMMcp"), ("by", Json.str "Nope")]))
    expect "evidence for a key the imported map does not have is failing"
      (← failing (implRow [("id", Json.str "not a requirement"), ("kind", Json.str "test"), ("test", Json.str "t")]))
    expect "own CTL for an imported requirement is failing (it needs evidence)"
      (← failing (implRow [("id", Json.str "The session can always end"), ("kind", Json.str "formula"), ("name", Json.str "LeanFMMcp"), ("formula", Json.str "(always (possibly stop))")]))
    expect "an implementation of its own file is failing"
      (← failing ((implRow [("id", Json.str "h"), ("kind", Json.str "hint"), ("text", Json.str "x")]).setObjVal! "of" (Json.str "LeanFM.LLMGenerated.LeanFMImplementation")))
    expect "an implementation of an unlisted file is failing"
      (← failing ((implRow [("id", Json.str "h"), ("kind", Json.str "hint"), ("text", Json.str "x")]).setObjVal! "of" (Json.str "Etc.Passwd")))
    for log in ["/etc/passwd", "../x.json", "no/such/log.json"] do
      expect s!"a conform log {log} outside the root or missing is failing"
        (← failing (implRow [("id", Json.str "The MCP conversation follows LeanFMMcp"), ("kind", Json.str "conform"), ("log", Json.str log)]))
    -- LeanFM's lists come from its specification directory; the orders example is checked on its own
    expect "an example outside LeanFM/LLMGenerated is not one of LeanFM's requirements"
      (!(ritems.any fun it => (field it "file").startsWith "examples/") && (LeanFM.ProjectView.specProtocols p protos).all (·.startsWith "LeanFM/LLMGenerated/"))
    let ex := protos.filter (["examples/orders/Requirements.leanfm", "examples/orders/Implementation.leanfm"].contains ·)
    let (_, exImpls) ← LeanFM.ProjectView.listSummariesOf p ex (withClauses := false)
    let go := ((exImpls.getObjValD "implementations").getArr?.toOption.getD #[])[0]?.getD Json.null
    let gst := go.getObjValD "status"
    let gn (k : String) := (gst.getObjValAs? Nat k).toOption.getD 99
    expect "the orders example: implementation Go has 2 proved (by conforming runs), 4 sorry (a bare test among them), none failing, its refinement kept"
      (ex.size == 2 && gn "proved" == 2 && gn "tested" == 0 && gn "sorry" == 4 && gn "failing" == 0 && (exImpls.getObjValAs? Nat "failing").toOption == some 0)
    for f in ["/etc/passwd.leanfm", "LeanFM/../../x.leanfm", "LeanFM/LLMGenerated/SelfHosting.lean", "not/listed.leanfm"] do
      let r ← LeanFM.ProjectView.readProtocolText p protos f
      expect s!"an entry's file {f} outside the listing is never read" (match r with | .error _ => true | .ok _ => false)
  | none => throw <| IO.userError "no LeanFM project"
  let noTask ← pvCall "{\"stage\":\"requirements\",\"section\":\"transitions\"}"
  expect "a task's section without task is refused" (noTask.contains "needs task")
  let badTask ← pvCall "{\"stage\":\"requirements\",\"section\":\"transitions\",\"task\":\"nope\"}"
  expect "an unknown task is refused" (badTask.contains "task must be the id of one of")
  let greq ← pvCall "{\"project\":\"GoServer\",\"stage\":\"requirements\",\"section\":\"protocols\"}"
  expect "project_view requirements for GoServer reads spec/tasks.json and lists its protocol" (greq.contains "spec/tasks.json" && greq.contains "goserver.leanfm")
  let lcode ← pvCall "{\"stage\":\"code\"}"
  expect "project_view code for LeanFM pages its files and names the navigator mapping"
    (lcode.contains "\"next\":100" && lcode.contains "\"name\":\"session-navigator\"" && lcode.contains "clause:selfhost.mcp.session.navigator")
  expect "project_view code for LeanFM leaves the other projects out" (!lcode.contains "\"path\":\"projects/")
  let lfile ← pvCall "{\"stage\":\"code\",\"file\":\"LeanFM/SessionView.html\"}"
  -- openspec_check (selfhost.requirements.openspec): the example's planted problems, each found, and nothing else
  let osCall (args : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":81,\"method\":\"tools/call\",\"params\":{\"name\":\"openspec_check\",\"arguments\":" ++ args ++ "}}")
    pure r.body
  let os ← osCall "{\"dir\":\"examples/openspec-shop/openspec\"}"
  expect "openspec_check finds the example's six planted problems and names each"
    (os.contains "2 requirements, 2 open changes (1 archived); 6 findings" &&
     os.contains "requirement Refund window says none of SHALL, MUST, SHOULD or MAY" && os.contains "requirement Refund window has no scenario" &&
     os.contains "modifies orders requirement Ship orders, which orders does not have" &&
     os.contains "adds orders requirement Place an order, which orders already has" &&
     os.contains "changes add-refunds and tidy-orders both touch orders requirement Place an order" &&
     os.contains "no LeanFM requirement named Place an order backs it")
  expect "openspec_check does not flag a ticked task whose LeanFM requirement stands proved, nor an archived change"
    (!os.contains "requirement The session can always end stands" && !os.contains "named The session can always end backs" &&
     !os.contains "removes orders requirement Old checkout")
  for bad in ["../etc", "/etc", "examples/../../etc", "examples//openspec"] do
    let r ← osCall ("{\"dir\":\"" ++ bad ++ "\"}")
    expect s!"openspec_check refuses dir {bad}" (r.contains "a relative path inside the project root")
  let none_ ← osCall "{\"dir\":\"no/such/dir\"}"
  expect "openspec_check refuses a directory that is not there" (none_.contains "no such directory")
  -- a Spectra project (selfhost.requirements.openspec.spectra): its spec_dir followed, and a contradiction in words found
  let spx ← osCall "{\"dir\":\"examples/spxa-sync\"}"
  expect "openspec_check follows a Spectra project's .spectra.yaml and finds the change contradicting Reconnection in words"
    (spx.contains "examples/spxa-sync/docs/spectra (from examples/spxa-sync/.spectra.yaml)" &&
     spx.contains "change no-reconnect: scenarios Reconnection / Dropped connection and No Reconnection / Dropped connection contradict" &&
     !spx.contains "Presence / Editor leaves and")
  -- terms (selfhost.requirements.openspec.terms): bound phrases decide a prose scenario; the rest become questions
  let spxP ← osCall "{\"dir\":\"examples/spxa-sync\",\"file\":\"examples/spxa-sync/Sync.leanfm\"}"
  expect "openspec_check binds the Spectra example's phrases: Reconnection proved, No Reconnection disproved over Sync, Presence asked about"
    (spxP.contains "sync 1.1 (Reconnection; WHEN/THEN): proved (leadsTo (on Dropped) (on Reconnect))" &&
     spxP.contains "change no-reconnect: scenario 1.1 (No Reconnection / Dropped connection) is disproved" &&
     spxP.contains "which message of Sync does THEN \\\"the system SHALL NOT show the editor as present\\\" mean?" &&
     spxP.contains "1. IF `Dropped` is sent THEN THE SYSTEM SHALL NOT send `Reconnect`")
  let spxBad ← osCall "{\"dir\":\"examples/spxa-sync\",\"file\":\"examples/spxa-sync/Sync.leanfm\",\"terms\":{\"attempt to reconnect\":\"Redial\"}}"
  expect "a term naming no message of the protocol is a finding, and the terms argument wins over the file"
    (spxBad.contains "term \\\"attempt to reconnect\\\" names Redial, which is no message of Sync")
  -- the projects go through OpenSpec too: each area over the protocol it is named for.
  -- GoServer says that nothing is asked after sign-out: its accept blocks end there
  -- (selfhost.session.accept-until), so that scenario is proved
  for (proj, file, counts, disproved) in [("PaxosKV", "spec/PaxosKV.leanfm", "12 scenarios, 8 proved; 0 findings", ([] : List String)),
                               ("IslandUploads", "spec/IslandUploads.leanfm", "43 scenarios, 42 proved; 0 findings", []),
                               ("GoServer", "spec/GoServer.leanfm", "63 scenarios, 62 proved; 0 findings", []),
                               ("Maqam", "spec/Maqam.leanfm", "34 scenarios, 23 proved; 0 findings", [])] do
    let r ← osCall ("{\"project\":\"" ++ proj ++ "\",\"file\":\"" ++ file ++ "\"}")
    let named := if disproved.isEmpty then !r.contains "disproved" else r.contains "disproved" && disproved.all (r.contains ·)
    expect s!"openspec_check over {proj}'s openspec: {counts}, disproved: {if disproved.isEmpty then "nothing" else ", ".intercalate disproved}" (r.contains counts && named)
    if proj == "IslandUploads" then
      -- a requirement the file restates as a signal claim is measured (selfhost.requirements.openspec.measured)
      expect "openspec_check measures service-level by its signal claim: verdict measured, no question asked of it, its EARS says measured; Process's scenarios are decided as before"
        (r.contains "measured: (always (above total 15000)), decided by check_signal over measured values" &&
         !r.contains "service-level: scenario 1.1" &&
         r.contains "The scenario \\\"Busy service\\\" is measured: (always (above total 15000)) holds over measured values (check_signal)" &&
         r.contains "Every celebrity request is answered")
    if proj == "GoServer" then
      expect "openspec_check holds GoServer's rule file to its OpenSpec: every declaration of spec/Board.lean names a requirement of play-move-p"
        (r.contains "spec/Board.lean: 24 declarations, each checked against the OpenSpec of play-move-p" && !r.contains "named by no declaration")
  -- openspec_check with file (selfhost.requirements.openspec.scenarios): scenarios decided over a protocol
  let ownSpec ← osCall "{\"file\":\"LeanFM/LLMGenerated/LeanFM.leanfm\",\"protocolName\":\"McpCall\"}"
  expect "openspec_check decides LeanFM's own scenarios over McpCall and reports its one honest finding"
    (ownSpec.contains "over McpCall: 17 scenarios, 16 proved; 1 finding" && ownSpec.contains "openspec-check 1.1 (Answer every check; WHEN/THEN): proved (leadsTo (on Call) (on Answer))" &&
     ownSpec.contains "decide-scenarios 1.1 (Draw the decided scenarios; WHEN/THEN): proved" &&
     ownSpec.contains "is ticked, but scenario openspec-check 2.1 of requirement Translate scenarios by their words is sorry" && !ownSpec.contains "no LeanFM requirement named")
  let orders ← osCall "{\"dir\":\"examples/openspec-orders/openspec\",\"file\":\"examples/sessions/PlaceOrder.leanfm\"}"
  expect "openspec_check names the orders' messages no scenario names, a warning that leaves the findings as they are"
    (orders.contains "possible, named by no scenario: " && orders.contains "\"unhandled\":[" && orders.contains "Declined")
  expect "openspec_check over the planted orders: disproved scenarios with paths, a proved guarantee, a change's unknown message and the ticked task over it"
    (orders.contains "over PlaceOrder: 6 scenarios, 3 proved; 4 findings" &&
     orders.contains "checkout: scenario 4.1 (Receipts / Paid) is disproved: counterexample: CreateOrder -> Quote -> Pay" &&
     orders.contains "checkout 3.1 (No charge when sold out; WHEN/THEN NOT): proved (weaklyImplies (on SoldOut) (never (on Charge)))" &&
     orders.contains "add-refunds 2.1 (Receipts; WHEN/THEN): proved (leadsTo (on Charged) (on Receipt))" &&
     orders.contains "change add-refunds: scenario 1.1 (Refund on decline / Declined) names `Refund`, which is no message of PlaceOrder" &&
     orders.contains "is ticked, but scenario 1.1 of requirement Refund on decline is sorry")
  -- the step from OpenSpec to EARS (selfhost.requirements.openspec.ears): one requirements.md per area and change
  expect "openspec_check writes the orders' scenarios as EARS: a feature with WHEN, a guarantee with IF, numbered as the scenarios"
    (orders.contains "\"ears\":[" && orders.contains "### Requirement 3: No charge when sold out" &&
     orders.contains "1. IF `SoldOut` is sent THEN THE SYSTEM SHALL NOT send `Charge`" &&
     orders.contains "1. WHEN `Charged` is sent THE SYSTEM SHALL send `Receipt`")
  let osd (extra : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":86,\"method\":\"tools/call\",\"params\":{\"name\":\"openspec_diagram\",\"arguments\":{\"dir\":\"examples/openspec-orders/openspec\",\"theme\":\"light\"" ++ extra ++ "}}}")
    pure r.body
  let file := ",\"file\":\"examples/sessions/PlaceOrder.leanfm\""
  let oCrit ← osd (file ++ ",\"criterion\":\"4.1\"")
  expect "openspec_diagram tags the scenarios on the protocol and boxes 4.1's counterexample"
    (oCrit.contains "4.1 when" && oCrit.contains "3.1 then" && oCrit.contains "the 6 rows of 4.1's counterexample are boxed in order" && oCrit.contains "\"tool\":\"openspec_diagram\"")
  let oTrace ← osd (file ++ ",\"change\":\"add-refunds\",\"view\":\"trace\"")
  expect "openspec_diagram draws an open change's trace with the finding edge"
    (oTrace.contains "add-refunds over PlaceOrder: trace drawing of 2 criteria, 1 proved" && oTrace.contains "class=\\\"finding\\\"")
  let oNoFile ← osd ""
  expect "openspec_diagram needs file" (oNoFile.contains "openspec_diagram needs file")
  let oArea ← osd (file ++ ",\"area\":\"payments\"")
  expect "openspec_diagram refuses an unknown area, naming the areas" (oArea.contains "area payments is not one of checkout")
  let oProved ← osd (file ++ ",\"criterion\":\"2.1\"")
  expect "openspec_diagram refuses a counterexample for a proved scenario" (oProved.contains "2.1 is proved, so it has no counterexample to draw")
  -- kiro_check (selfhost.requirements.kiro): LeanFM's own Kiro spec over McpCall (dogfooding), and the planted example
  let kiroCall (args : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"tools/call\",\"params\":{\"name\":\"kiro_check\",\"arguments\":" ++ args ++ "}}")
    pure r.body
  let own ← kiroCall "{\"file\":\"LeanFM/LLMGenerated/LeanFM.leanfm\",\"protocolName\":\"McpCall\"}"
  expect "kiro_check proves LeanFM's own EARS criteria over McpCall and reports its one honest finding"
    (own.contains "5 specs, 19 criteria, 17 proved; 1 finding" && own.contains "kiro-check 1.1 (event-driven): proved (leadsTo (on Call) (on Answer))" &&
     own.contains "kiro-check 2.1 (unwanted behavior): proved (weaklyImplies (on Call) (inevitably (on Answer)))" &&
     own.contains "task \\\"3. Translate criteria by pattern alone\\\" is ticked, but criterion 3.1 is sorry")
  -- no file: the project's own protocol (spec/<Name>.leanfm), said in fileChosen
  let noFile ← osCall "{\"project\":\"PaxosKV\"}"
  expect "openspec_check with no file decides over the project's own protocol and says it chose it"
    (noFile.contains "\"fileChosen\":\"spec/PaxosKV.leanfm\"" && noFile.contains "12 scenarios, 8 proved; 0 findings")
  -- an area or feature is drawn on the protocol it is named for, even from another file
  let qwDiagram ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":87,\"method\":\"tools/call\",\"params\":{\"name\":\"openspec_diagram\",\"arguments\":{\"project\":\"PaxosKV\",\"file\":\"spec/PaxosKV.leanfm\",\"area\":\"quorum-write\"}}}"
  let apDiagram ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":88,\"method\":\"tools/call\",\"params\":{\"name\":\"kiro_diagram\",\"arguments\":{\"project\":\"Maqam\",\"file\":\"spec/Maqam.leanfm\",\"feature\":\"audio-period\"}}}"
  expect "openspec_diagram draws quorum-write on QuorumWrite, and kiro_diagram Maqam's audio-period on AudioPeriod from its own file"
    (qwDiagram.body.contains "quorum-write over QuorumWrite: criteria drawing" && apDiagram.body.contains "audio-period over AudioPeriod: criteria drawing")
  -- the kept EARS (selfhost.requirements.openspec.ears): kiro_check over each project's finds what openspec_check found
  for (proj, file, counts) in [("PaxosKV", "spec/PaxosKV.leanfm", "12 criteria, 8 proved; 0 findings"),
                               ("IslandUploads", "spec/IslandUploads.leanfm", "43 criteria, 42 proved; 0 findings"),
                               ("GoServer", "spec/GoServer.leanfm", "63 criteria, 62 proved; 0 findings"),
                               ("Maqam", "spec/Maqam.leanfm", "34 criteria, 23 proved; 0 findings")] do
    let r ← kiroCall ("{\"project\":\"" ++ proj ++ "\",\"file\":\"" ++ file ++ "\"}")
    expect s!"kiro_check over {proj}'s kept EARS: {counts}, as openspec_check over its OpenSpec" (r.contains counts && (counts.endsWith "0 findings" == !r.contains "disproved"))
  let kiroSync ← kiroCall "{\"dir\":\"examples/spxa-sync/.kiro/specs\",\"file\":\"examples/spxa-sync/Sync.leanfm\"}"
  expect "kiro_check finds two EARS criteria that contradict in words, a WHEN feature and an IF guarantee with one trigger"
    (kiroSync.contains "sync: criterion 1.1 and criterion 2.1 contradict: when the connection drops unexpectedly")
  -- deadlines (selfhost.requirements.ears.deadlines): the response decided by CTL, the time left to runs
  expect "a deadline whose response is proved stays sorry, pointing at an obligation; one whose response may never come is disproved"
    (kiroSync.contains "its deadline, within 2 seconds, is checked over runs" &&
     kiroSync.contains "deadlines: criterion 2.1 is disproved")
  let shop ← kiroCall "{\"dir\":\"examples/kiro-shop/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\"}"
  expect "kiro_check over the planted example: disproved criteria are findings with their paths, an unknown message, and three ticked tasks with nothing to show"
    (shop.contains "1 spec, 5 criteria, 1 proved; 7 findings" && shop.contains "checkout: criterion 1.1 is disproved: counterexample: CreateOrder" && shop.contains "checkout 1.2 (event-driven): proved (leadsTo (on Pay) (on Charge))" &&
     shop.contains "checkout 2.1 (event-driven): disproved (leadsTo (on Pay) (on Receipt)); counterexample: CreateOrder -> Quote -> Pay" &&
     shop.contains "criterion 3.2 names `Refund`, which is no message of PlaceOrder" &&
     shop.contains "names criterion 3.3, which does not exist")
  expect "kiro_check names the shop's messages no criterion names, a warning that leaves the findings as they are"
    (shop.contains "7 findings; possible, named by no criterion: " && shop.contains "\"unhandled\":[" && shop.contains "named by no criterion: Charged, Declined, PaymentDeclined")
  -- the game (selfhost.requirements.game): the Shop as the system
  let shopGame ← kiroCall "{\"dir\":\"examples/kiro-shop/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Shop\"]}"
  expect "the game says which failures the Shop could fix alone and which the environment defeats"
    (shopGame.contains "checkout game: not realizable by Shop: 1 core, minimal" &&
     shopGame.contains "1.1: the system could make it hold alone by never sending SoldOut at s1" &&
     shopGame.contains "3.1: the system could make it hold alone by never sending SoldOut at s1" &&
     shopGame.contains "checkout: criterion 2.1 cannot be made to hold by Shop: the environment's choices defeat it whatever Shop keeps")
  let conflict ← kiroCall "{\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Shop\"]}"
  expect "the game finds a conflict core: always sold out makes payment impossible, so the payment feature cannot hold"
    (conflict.contains "2 cores, each minimal and disjoint" && conflict.contains "stock: criteria 1.2, 2.2 conflict: no choice Shop can make satisfies them together" &&
     conflict.contains "stock: criterion 2.1 cannot be made to hold by Shop")
  let osGame ← osCall "{\"dir\":\"examples/openspec-orders/openspec\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Shop\"]}"
  expect "openspec_check plays the game per area and per open change"
    (osGame.contains "checkout game: not realizable by Shop" && osGame.contains "add-refunds game: realizable by Shop: its one criterion holds by dropping nothing" &&
     osGame.contains "checkout: criterion 4.1 cannot be made to hold by Shop")
  let badRole ← kiroCall "{\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Store\"]}"
  expect "the game refuses a system role the protocol does not have, naming its roles" (badRole.contains "system role Store is no role of PlaceOrder; its roles are Client, Shop, Bank")
  let cut ← kiroCall "{\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Shop\"],\"maxStrategies\":2}"
  expect "past maxStrategies the game is cut and concludes nothing" (cut.contains "3 strategies for Shop, over the limit of 2: nothing is concluded" && !cut.contains "conflict:")
  let noGame ← kiroCall "{\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\"}"
  expect "without system there is no game" (!noGame.contains "game:" && !noGame.contains "conflict")
  -- the game drawn (selfhost.requirements.game.diagram)
  let gd (extra : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":87,\"method\":\"tools/call\",\"params\":{\"name\":\"kiro_diagram\",\"arguments\":{\"theme\":\"light\"" ++ extra ++ "}}}")
    pure r.body
  let stock := ",\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"system\":[\"Shop\"]"
  let gCrit ← gd (stock ++ ",\"criterion\":\"1.1\"")
  expect "the game drawn: 1.1's own fix struck beside its counterexample, and said in the legend"
    (gCrit.contains "1 message struck as dropped by Shop" && gCrit.contains "dropped by Shop" && gCrit.contains "class=\\\"struck\\\"" &&
     gCrit.contains "Struck through: what Shop drops so that 1.1 holds alone: never sending SoldOut at s1.")
  let gTrace ← gd (stock ++ ",\"view\":\"trace\"")
  expect "the game drawn: the conflict's criteria badged core 1, the defeated one environment, each in words"
    (gTrace.contains ">core 1<" && gTrace.contains ">environment<" &&
     gTrace.contains "core 1: 1.2, 2.2 conflict; no choice Shop can make satisfies them together" &&
     gTrace.contains "environment: 2.1 cannot be made to hold by Shop alone")
  let gOwn ← gd ",\"file\":\"LeanFM/LLMGenerated/LeanFM.leanfm\",\"protocolName\":\"McpCall\",\"system\":[\"Server\"]"
  expect "LeanFM's own Kiro spec, judged with Server as the system, is realizable by dropping nothing; nothing is struck"
    (gOwn.contains "realizable by Server: all 2 criteria hold by dropping nothing" && !gOwn.contains "class=\\\"struck\\\"")
  let gNone ← gd (",\"dir\":\"examples/kiro-game/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"view\":\"trace\"")
  expect "without system the drawings carry no game" (!gNone.contains ">core 1<" && !gNone.contains ">environment<" && !gNone.contains "game:")
  let noFile ← kiroCall "{}"
  expect "kiro_check needs the protocol file" (noFile.contains "kiro_check needs file")
  for bad in ["../x.leanfm", "/etc/passwd", "a//b.leanfm"] do
    let r ← kiroCall ("{\"file\":\"" ++ bad ++ "\"}")
    expect s!"kiro_check refuses file {bad}" (r.contains "a relative path inside the project root")
  -- project_init (selfhost.project.init): the script, run twice in a fresh root, then the fresh project checked
  let initCall (args : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"tools/call\",\"params\":{\"name\":\"project_init\",\"arguments\":" ++ args ++ "}}")
    pure r.body
  expect "LeanFM's own Kiro steering is exactly what project_init writes"
    ((← IO.FS.readFile ".kiro/steering/leanfm.md") == LeanFM.ProjectInit.steering)
  let checkout := (← IO.FS.realPath ".").toString
  let initScript := match LeanFM.ProjectInit.answer checkout (Json.mkObj [("name", "Fresh")]) with
    | .ok (_, b) => (b.getObjValAs? String "script").toOption.getD "" | .error e => e
  let initAns ← initCall "{\"name\":\"Fresh\"}"
  expect "project_init answers the script and its files, every agent configured"
    (initAns.contains "wrote .mcp.json" && initAns.contains ".kiro/settings/mcp.json" && initAns.contains "AGENTS.md" && initAns.contains "--project")
  let tmpInit : System.FilePath := s!"/tmp/leanfm-init-{← IO.monoNanosNow}"
  let scriptPath := tmpInit.toString ++ ".sh"
  IO.FS.writeFile scriptPath initScript
  let first ← IO.Process.output { cmd := "bash", args := #[scriptPath, tmpInit.toString] }
  let second ← IO.Process.output { cmd := "bash", args := #[scriptPath, tmpInit.toString] }
  expect "project_init's script writes every file the first time"
    (first.exitCode == 0 && first.stdout.contains "wrote manifest.json" && first.stdout.contains "wrote .kiro/steering/leanfm.md" && !first.stdout.contains "kept ")
  -- the pipeline's order (selfhost.build.pipeline): the specifications are written before the protocol
  let wroteAt (f : String) : Nat := ((first.stdout.splitOn ("wrote " ++ f)).headD "").length
  expect "project_init writes the Kiro and OpenSpec specifications before the protocol, and the project's pipeline.json"
    (wroteAt ".kiro/specs/Fresh/requirements.md" < wroteAt "spec/Fresh.leanfm" && wroteAt "openspec/specs/Fresh/spec.md" < wroteAt "spec/Fresh.leanfm" &&
     first.stdout.contains "wrote pipeline.json")
  let pipe ← IO.Process.output { cmd := "python3", args := #["-I", "scripts/pipeline_order_check.py", "--root", tmpInit.toString] }
  expect "a fresh project's pipeline is in order" (pipe.exitCode == 0 && pipe.stdout.contains "2 pipeline stages in order")
  expect "project_init's script run again changes nothing: every file kept"
    (second.exitCode == 0 && !second.stdout.contains "wrote " && second.stdout.contains "kept manifest.json" && second.stdout.contains "kept AGENTS.md")
  let claudeCfg ← IO.FS.readFile (tmpInit / ".mcp.json")
  expect "the written MCP configuration starts this checkout's leanfm-mcp over stdio for the project, with no automatic approval"
    (claudeCfg.contains "leanfm-mcp" && claudeCfg.contains "--stdio" && claudeCfg.contains "\"--project\"" && !claudeCfg.contains "autoApprove")
  let real ← IO.FS.realPath tmpInit
  let hasManifest ← (tmpInit / "manifest.json").pathExists
  let freshName := LeanFM.ProjectRoots.nameOf real (← LeanFM.ProjectRoots.manifestOf real)
  let facts : LeanFM.ProjectRoots.Facts := { given := real.toString, isDir := true, hasManifest, real := real.toString, name := freshName }
  expect "a fresh project is a root --project accepts" (LeanFM.ProjectRoots.validate checkout ["LeanFM"] [facts] == none)
  let fresh ← LeanFM.KiroView.check { name := "Fresh", root := real, real := real, manifest := Json.mkObj [], isLeanFM := false }
    (Json.mkObj [("file", "spec/Fresh.leanfm")])
  let freshText := match fresh with | .ok (t, _) => t | .error e => e
  expect "a fresh project's Kiro spec is proved over its starter protocol by kiro_check"
    (freshText.contains "1 spec, 1 criterion, 1 proved; 0 findings" && freshText.contains "proved (leadsTo (on Request) (on Reply))")
  IO.FS.removeDirAll tmpInit
  IO.FS.removeFile scriptPath
  IO.FS.writeFile scriptPath initScript
  let refused ← IO.Process.output { cmd := "bash", args := #[scriptPath, checkout ++ "/.cache/leanfm-init-refused"] }
  IO.FS.removeFile scriptPath
  expect "project_init's script refuses to run inside the LeanFM checkout"
    (refused.exitCode != 0 && refused.stderr.contains "inside the LeanFM checkout")
  let _ ← (IO.FS.removeDirAll (checkout ++ "/.cache/leanfm-init-refused") |>.toBaseIO)
  let kiroOnly := match LeanFM.ProjectInit.answer checkout (Json.mkObj [("name", "K"), ("agents", toJson ["kiro"])]) with
    | .ok (_, b) => (b.getObjValD "files").compress | .error e => e
  expect "project_init writes only the named agents' files" (kiroOnly.contains ".kiro/settings/mcp.json" && !kiroOnly.contains ".mcp.json\"" && !kiroOnly.contains "\"AGENTS.md\"" && kiroOnly.contains "openspec/AGENTS.md")
  let badName ← initCall "{\"name\":\"../x\"}"
  expect "project_init refuses a name other than letters, digits, _ and -" (badName.contains "letters, digits, _ and - only")
  let badAgent ← initCall "{\"name\":\"X\",\"agents\":[\"cursor\"]}"
  expect "project_init refuses an agent it does not know, naming the allowed ones" (badAgent.contains "is not one of claude, kiro, codex")
  let noName ← initCall "{}"
  expect "project_init needs a name" (noName.contains "project_init needs name")
  -- kiro_diagram (selfhost.requirements.kiro.diagram)
  let kd (extra : String) : IO String := do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":85,\"method\":\"tools/call\",\"params\":{\"name\":\"kiro_diagram\",\"arguments\":{\"dir\":\"examples/kiro-shop/.kiro/specs\",\"file\":\"examples/sessions/PlaceOrder.leanfm\",\"theme\":\"light\"" ++ extra ++ "}}}")
    pure r.body
  let kCrit ← kd ""
  expect "kiro_diagram tags each named message with its criterion and writes every verdict in words in the legend"
    (kCrit.contains "1.2 when" && kCrit.contains "1.2 then" && kCrit.contains "2.1 then" && kCrit.contains "1.2 proved: (leadsTo (on Pay) (on Charge))" &&
     kCrit.contains "3.2 sorry: no formula" && !kCrit.contains "Refund when" && kCrit.contains "<svg")
  let kCx ← kd ",\"criterion\":\"2.1\""
  expect "kiro_diagram boxes a disproved criterion's counterexample rows in order and says which response never follows"
    (kCx.contains "the 6 rows of 2.1's counterexample are boxed in order" && kCx.contains "on this run, Receipt never follows" && kCx.contains "cx-step")
  let kProved ← kd ",\"criterion\":\"1.2\""
  expect "kiro_diagram refuses a counterexample for a proved criterion" (kProved.contains "1.2 is proved, so it has no counterexample to draw")
  let kTrace ← kd ",\"view\":\"trace\""
  expect "kiro_diagram's trace draws verdicts in words, the missing criterion dashed, and the finding edges"
    (kTrace.contains "2.1 disproved" && kTrace.contains "3.3 missing" && kTrace.contains "class=\\\"finding\\\"" && kTrace.contains "class=\\\"missing\\\"" &&
     kTrace.contains "a ticked task over a criterion that is not proved (3)")
  let kBadView ← kd ",\"view\":\"pie\""
  expect "kiro_diagram refuses an unknown view" (kBadView.contains "view pie is not criteria or trace")
  let rows : List LeanFM.Session.Diagram.Row := [
    { id := none, label := "A", status := none, src := "x", dst := "y", top := 0, y := 10, bottom := 20, scope := 0, answers := none, isAct := false },
    { id := none, label := "B", status := none, src := "x", dst := "y", top := 20, y := 30, bottom := 40, scope := 0, answers := none, isAct := false }]
  expect "a counterexample's rows are matched in order, and a message with no row is named, never passed over"
    ((LeanFM.KiroDiagram.matchPath rows ["A", "B"]).1.length == 2 && (LeanFM.KiroDiagram.matchPath rows ["B", "A"]).2 == some "A" &&
     (LeanFM.KiroDiagram.matchPath rows ["A", "Z"]).2 == some "Z")
  let evil := LeanFM.KiroDiagram.traceModel (Json.mkObj [("feature", "f"), ("criteria", Json.arr #[Json.mkObj [("id", "1.1"), ("requirement", "1"), ("title", "<script>"), ("verdict", "sorry"), ("report", "x")]]), ("tasks", Json.arr #[])]) []
  expect "spec text reaches the SVG escaped" (!(evil.svg .light).contains "<script>" && (evil.svg .light).contains "&lt;script&gt;")
  expect "a large file's text comes a page at a time with its mappings"
    (lfile.contains "\"next\":" && !lfile.contains "\"next\":null" && lfile.contains "\"selected\"" && lfile.contains "\"tests\":" && lfile.length < LeanFM.ProjectView.maxAnswerChars)
  for bad in ["../../etc/passwd", "/etc/passwd", "projects/GoServer/source/server.go", "LeanFM/../../etc/passwd"] do
    let r ← pvCall ("{\"stage\":\"code\",\"file\":\"" ++ bad ++ "\"}")
    expect s!"project_view code refuses the file {bad}" (r.contains "file must be one of" && !r.contains "root:")
  let badProto ← pvCall "{\"stage\":\"requirements\",\"file\":\"Makefile\"}"
  expect "project_view requirements refuses a file that is not a listed protocol" (badProto.contains "file must be one of")
  let gfile ← pvCall "{\"project\":\"GoServer\",\"stage\":\"code\",\"file\":\"source/server.go\"}"
  expect "project_view code for GoServer shows a file with its traceability" (gfile.contains "\"selected\"" && gfile.contains "grammar:create_room")
  -- several implementations of one specification (clause selfhost.project.implementations)
  let mlist ← pvCall "{\"project\":\"Maqam\"}"
  expect "project_view lists Maqam's implementations and its default in every answer"
    (mlist.contains "\"implementations\":[\"rust\",\"zig\"]" && mlist.contains "\"defaultImplementation\":\"zig\"")
  let mzig ← pvCall "{\"project\":\"Maqam\",\"stage\":\"code\"}"
  expect "project_view code for Maqam shows the default implementation's source, its mapping and its check"
    (mzig.contains "\"implementation\":\"zig\"" && mzig.contains "impl/zig/source/README.md" && !mzig.contains "impl/rust/" &&
      mzig.contains "\"mapping\":\"impl/zig/Implementation.lean\"" && mzig.contains "\"check\":{")
  let mrust ← pvCall "{\"project\":\"Maqam\",\"stage\":\"code\",\"impl\":\"rust\"}"
  expect "project_view code with impl rust shows only the Rust source"
    (mrust.contains "\"implementation\":\"rust\"" && mrust.contains "\"root\":\"impl/rust/source\"" && mrust.contains "impl/rust/source/src/audio.rs" && !mrust.contains "impl/zig/")
  let crossed ← pvCall "{\"project\":\"Maqam\",\"stage\":\"code\",\"impl\":\"zig\",\"file\":\"impl/rust/source/src/audio.rs\"}"
  expect "project_view code refuses another implementation's file" (crossed.contains "file must be one of")
  let mspec ← pvCall "{\"project\":\"Maqam\",\"stage\":\"requirements\"}"
  expect "the spec overview names Maqam's specification files and protocols directly"
    (mspec.contains "\"files\":[\"spec/Requirements.lean\",\"spec/Requirements.proto\"]" && mspec.contains "spec/Maqam.leanfm")
  expect "the spec overview names Maqam's primary protocol, which the spec stage opens in the explorer"
    (mspec.contains "\"primary\":\"spec/Maqam.leanfm\"")
  let lspec ← pvCall "{\"stage\":\"requirements\"}"
  expect "LeanFM's spec overview names LeanFM.leanfm as its primary protocol"
    (lspec.contains "\"primary\":\"LeanFM/LLMGenerated/LeanFM.leanfm\"")
  let pspec ← pvCall "{\"project\":\"PaxosKV\",\"stage\":\"requirements\"}"
  expect "PaxosKV's spec overview names its protocol file under spec/ as its primary protocol"
    (pspec.contains "\"primary\":\"spec/PaxosKV.leanfm\"")
  -- every project has protocol files, so the rule for none is checked on the function itself
  let some paxos := (← LeanFM.ProjectView.projects).find? (·.name == "PaxosKV")
    | throw (IO.userError "PaxosKV is not listed")
  expect "a project without protocol files names no primary protocol, so its spec stage opens on the index"
    (LeanFM.ProjectView.primaryProtocol paxos #[] == none)
  let mbook ← pvCall "{\"project\":\"Maqam\",\"stage\":\"book\"}"
  expect "a project's written book is found" (mbook.contains "\"found\":true" && mbook.contains "\"file\":\"book/main-dark.pdf\"")
  -- every project in the checkout has a book now, so the unwritten case is a temporary empty root
  let tmp : System.FilePath := s!"/tmp/leanfm-unwritten-book-{← IO.monoNanosNow}"
  IO.FS.createDirAll tmp
  let unwritten ← LeanFM.ProjectView.book { name := "Unwritten", root := tmp, real := tmp, manifest := Json.mkObj [], isLeanFM := false } 1 true
  IO.FS.removeDirAll tmp
  let ub := match unwritten with | .ok j => j.compress | .error e => e
  expect "a book whose PDF and source are both missing says it has not been written, not that it needs building"
    (ub.contains "\"found\":false" && ub.contains "\"written\":false" && ub.contains "has not been written" && !ub.contains "make book")
  let mreq ← pvCall "{\"project\":\"Maqam\",\"stage\":\"requirements\",\"file\":\"spec/Requirements.lean\"}"
  expect "the spec stage shows Requirements.lean's text a page at a time" (mreq.contains "\"selected\"" && mreq.contains "Observable hooks every implementation provides")
  let mimpl ← pvCall "{\"project\":\"Maqam\",\"stage\":\"impl\",\"impl\":\"zig\"}"
  expect "the impl stage shows the picked implementation's mapping and its check, with every error it found"
    (mimpl.contains "\"file\":\"impl/zig/Implementation.lean\"" && mimpl.contains "\"errorList\":[]" && mimpl.contains "\"status\":\"validated\"")
  let mimplR ← pvCall "{\"project\":\"Maqam\",\"stage\":\"impl\",\"impl\":\"rust\"}"
  expect "the impl stage switches to another implementation" (mimplR.contains "\"file\":\"impl/rust/Implementation.lean\"" && mimplR.contains "\"status\":\"validated\"")
  let mimplD ← pvCall "{\"project\":\"Maqam\",\"stage\":\"impl\"}"
  expect "the impl stage defaults to the default implementation" (mimplD.contains "\"file\":\"impl/zig/Implementation.lean\"")
  let badSpec ← pvCall "{\"project\":\"Maqam\",\"stage\":\"requirements\",\"file\":\"impl/rust/source/src/audio.rs\"}"
  expect "the spec stage refuses a file that is neither a spec file nor a protocol" (badSpec.contains "file must be one of")
  let unknownImpl ← pvCall "{\"project\":\"Maqam\",\"stage\":\"code\",\"impl\":\"cobol\"}"
  expect "project_view refuses an implementation the manifest does not list" (unknownImpl.contains "impl must be one of rust, zig")
  let noImpls ← pvCall "{\"project\":\"GoServer\",\"stage\":\"code\",\"impl\":\"rust\"}"
  expect "project_view refuses impl for a project that lists no implementations" (noImpls.contains "lists no implementations")
  -- a symlink out of a project root is never read
  IO.FS.createDirAll ".cache/tests/pvroot"
  let link : System.FilePath := ".cache/tests/pvroot/escape"
  if ← link.pathExists then IO.FS.removeFile link
  discard <| IO.Process.output { cmd := "ln", args := #["-s", "/etc", link.toString] }
  let tp : LeanFM.ProjectView.Project := { name := "t", root := ".cache/tests/pvroot", real := ← IO.FS.realPath ".cache/tests/pvroot", manifest := Json.mkObj [], isLeanFM := false }
  expect "project_view refuses a symlink out of the project root" ((← LeanFM.ProjectView.inside tp "escape/hostname").isNone && (← LeanFM.ProjectView.inside tp "escape").isNone)
  let (walked, _) ← LeanFM.ProjectView.walk tp "" ["conf", ""]
  expect "project_view never lists files through a symlink out of the root" walked.isEmpty

/-- GoServer's simulated logs of three people conform, each seed simulated and checked once
(a refused sign-in retried and a loop entered again run the rest once); compiled here, as a #guard
in SessionToolsTests took 23 s. -/
def goServerLogsTests : IO Unit := do
  let goEvents := fun (seed : Nat) => ((LeanFM.SessionTools.simulate (Json.mkObj [("example", "goserver"),
    ("instances", toJson (3 : Nat)), ("seed", toJson seed)])).toOption.map (·.getObjValD "events")).getD Json.null
  -- three people's logs outgrow the default argument limit, raised for this call (a limit is a warning)
  let check := fun (events : Json) => match LeanFM.SessionTools.conform (Json.mkObj [("example", "goserver"),
      ("events", events), ("limits", Json.mkObj [("argumentBytes", toJson (1048576 : Nat))])]) with
    | .ok j => ((j.getObjValAs? String "verdict").toOption.getD "?", (j.getObjValD "issues").compress)
    | .error e => (e, "")
  let runs := ((List.range 6).map (· + 1)).map goEvents
  let answers := runs.map fun r => (check r).1
  let withFields := runs.filter fun r => r.compress.contains "\"fields\":{"
  unless answers.all (· == "conforms") && withFields.length ≥ 3 do
    throw (IO.userError s!"GoServer's simulated logs conform: expected all 6 to conform, at least 3 with contents; got {answers}, {withFields.length} with contents")
  IO.println s!"ok: GoServer's simulated logs of three people conform (6 seeds, {withFields.length} with example contents)"
  -- negative: JoinGame names an existing game (a Link), so a log joining a game no one made is refused
  let joins := fun (r : Json) => r.compress.contains "\"fields\":{" && r.compress.contains "\"label\":\"JoinGame\""
  -- the first seed past the six whose run joins a game, when none of the six does
  let joined := (withFields.find? joins).orElse fun _ =>
    ((List.range 400).map (· + 7)).findSome? fun s => let r := goEvents s; if joins r then some r else none
  let some run := joined | throw (IO.userError "no simulated GoServer run with contents joins a game (seeds 1 to 406)")
  let evs := (run.getArr?.toOption.getD #[]).map fun e =>
    if (e.getObjValAs? String "label").toOption == some "JoinGame" then
      e.setObjVal! "fields" ((e.getObjValD "fields").setObjVal! "gameId" (Json.str "no-such-game"))
    else e
  let (v, issues) := check (Json.arr evs)
  unless v == "violates" && issues.contains "JoinGame" && issues.contains "gameId=no-such-game" do
    throw (IO.userError s!"a GoServer log joining a game no one made: expected it refused naming JoinGame, got {v} {issues.take 300}")
  IO.println "ok: a GoServer log whose JoinGame names a game no one made is refused"

open LeanFM.SessionCtl.FaithfulTests in
/-- The faithful checks of LeanFM's own protocol that are too slow as #guards (selfhost.session.faithful),
over FaithfulTests' draft, rules and broken copies, compiled here: every rule is proved by
session_ctl's checker over the draft, and on every broken copy the walk says faithful exactly
when the CTL checker proves every rule (as #guards, 18 s). -/
def faithfulTests : IO Unit := do
  let rs := LeanFM.SessionCtl.Faithful.rules ts
  unless rs.length == 36 do throw (IO.userError s!"faithful rules of LeanFM's draft: expected 36, got {rs.length}")
  unless rulesHold draft do throw (IO.userError "a faithful rule of LeanFM's draft is not proved over that draft")
  IO.println s!"ok: every one of the {rs.length} faithful rules of LeanFM's draft is proved by session_ctl's checker"
  let differ := mutants.filter fun d => walkSays d != rulesHold d
  unless differ.isEmpty do
    throw (IO.userError s!"the walk and the CTL checker disagree on {differ.length} of {mutants.length} broken copies")
  IO.println s!"ok: the walk and the CTL checker agree on all {mutants.length} broken copies of LeanFM's draft"

set_option maxRecDepth 4096 in
def main : IO Unit := do
  goServerLogsTests
  faithfulTests
  unless LeanFM.Session.TypestateViewTests.goPersonDrawn do
    throw (IO.userError "GoServer as Person: expected 35 states and 72 transitions, more than ten end boxes, names anchored at their end and named steps at five or more heights")
  IO.println "ok: GoServer as Person draws 35 states and 72 transitions, its end boxes, and its named steps apart"
  for (ok, what) in [(LeanFM.Session.IdentityTests.goTwoJoins, "GoServer's two-person log conforms, each seat and game-state request joining its person and the game"),
      (LeanFM.Session.IdentityTests.goUnknownSession, "GoServer refuses a request carrying a sessionId no sign-in issued"),
      (LeanFM.Session.IdentityTests.goUnknownGame, "GoServer refuses a request naming a game no live session created")] do
    unless ok do throw (IO.userError s!"failed: {what}")
    IO.println s!"ok: {what}"
  let initialized ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}"
  assertContains "MCP initialization supplies durable book instructions" initialized.body "durable agent context"
  assertContains "MCP negotiates a protocol version" initialized.body "2025-06-18"
  let listed ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"resources/list\",\"params\":{}}"
  assertContains "MCP lists the central book" listed.body "leanfm://project/book/main.pdf"
  assertContains "MCP lists canonical requirements" listed.body "Requirements.lean"
  let book ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"resources/read\",\"params\":{\"uri\":\"leanfm://project/book/main.pdf\"}}"
  let .ok json := Json.parse book.body | throw (IO.userError "MCP PDF reply is not JSON")
  let .ok result := json.getObjVal? "result" | throw (IO.userError "MCP PDF resource failed")
  let .ok contents := (result.getObjVal? "contents").bind Json.getArr? | throw (IO.userError "MCP PDF contents missing")
  let some item := contents[0]? | throw (IO.userError "MCP PDF contents empty")
  let .ok blob := (item.getObjVal? "blob").bind Json.getStr? | throw (IO.userError "MCP PDF blob missing")
  let bytes ← IO.FS.readBinFile "book/main.pdf"
  if blob.length != ((bytes.size + 2) / 3) * 4 || !blob.startsWith "JVBER" then
    throw (IO.userError "MCP PDF encoding is incomplete")
  IO.println "ok: MCP reads the complete central PDF without overflowing the stack"
  let called ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/call\",\"params\":{\"name\":\"validate_generated_artifacts\",\"arguments\":{}}}"
  assertContains "MCP validation tool returns checked reports" called.body "generated implementation plan"
  let unknown ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"no/such/method\"}"
  assertContains "MCP rejects unknown methods" unknown.body "-32601"
  let toolsListed ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"tools/list\"}"
  assertContains "MCP lists check_ctl with an input schema" toolsListed.body "\"name\":\"check_ctl\""
  assertContains "MCP logic tools require their arguments" toolsListed.body "\"required\":[\"task\",\"formula\"]"
  let reference ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"resources/read\",\"params\":{\"uri\":\"leanfm://language/logic-reference\"}}"
  assertContains "MCP serves the logic reference" reference.body "Terminal convention"
  let ctl ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"tools/call\",\"params\":{\"name\":\"check_ctl\",\"arguments\":{\"task\":\"mcp_logic_consult\",\"formula\":{\"never\":{\"on\":\"LogicInputRejected\"}}}}}"
  assertContains "MCP check_ctl passes arguments and returns a verdict" ctl.body "\"verdict\":\"disproved\""
  assertContains "MCP check_ctl returns a counterexample" ctl.body "\"kind\":\"counterexample\""
  let bad ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"tools/call\",\"params\":{\"name\":\"check_ctl\",\"arguments\":{\"task\":\"mcp_logic_consult\",\"formula\":{\"G\":\"stop\"}}}}"
  assertContains "MCP rejects malformed logic as a tool error" bad.body "\"isError\":true"
  assertContains "MCP rejection names the typing error" bad.body "always (AG, on every path)"
  let known ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"tools/call\",\"params\":{\"name\":\"knows\",\"arguments\":{\"actor\":\"Ivo\",\"at\":\"e1\",\"initial\":[{\"sk\":\"I\"}],\"query\":{\"atom\":\"nb\"},\"events\":[{\"id\":\"e1\",\"src\":\"Alice\",\"dst\":\"Ivo\",\"term\":{\"enc\":{\"key\":{\"pk\":\"I\"},\"body\":{\"atom\":\"nb\"}}}}]}}}"
  assertContains "MCP knows decides a query" known.body "\"verdict\":\"proved\""
  assertContains "MCP knows returns the derivation" known.body "\"kind\":\"derivation\""
  assertContains "MCP lists check_protocol" toolsListed.body "\"name\":\"check_protocol\""
  assertContains "MCP lists check_reassembly" toolsListed.body "\"name\":\"check_reassembly\""
  assertContains "MCP lists check_signal" toolsListed.body "\"name\":\"check_signal\""
  let sig ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"tools/call\",\"params\":{\"name\":\"check_signal\",\"arguments\":{\"claim\":\"(always (below temp 26))\",\"samples\":[{\"t\":0,\"temp\":20},{\"t\":600,\"temp\":27.1}]}}}"
  assertContains "MCP check_signal answers a verdict" sig.body "\"verdict\":\"fails\""
  assertContains "MCP check_signal answers the margin" sig.body "\"margin\":-1.1"
  let sigLog ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"tools/call\",\"params\":{\"name\":\"check_signal\",\"arguments\":{\"claim\":\"(always (below temp 26))\",\"serverLog\":\"devices\"}}}"
  assertContains "MCP check_signal refuses serverLog where server_logs is not served" sigLog.body "\"isError\":true"
  -- protocol_view still draws the protocol when its log cannot be read, and says why in place of the run
  let pvNoLog ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"tools/call\",\"params\":{\"name\":\"protocol_view\",\"arguments\":{\"lean\":\"protocol P (A, B) { M from A to B; }\",\"source\":\"actual\",\"serverLog\":\"serve\",\"outline\":false}}}"
  assertContains "MCP protocol_view with an unreadable log still answers the drawing" pvNoLog.body "<svg"
  assertContains "MCP protocol_view with an unreadable log says so in place of the run" pvNoLog.body "no recorded run to show"
  let bye ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":16,\"method\":\"leanfm/bye\",\"params\":{}}"
  assertContains "MCP answers leanfm/bye, the end of a host's conversation, with an empty result" bye.body "\"result\":{}"
  assertContains "MCP lists reduce_run" toolsListed.body "\"name\":\"reduce_run\""
  let red ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"tools/call\",\"params\":{\"name\":\"reduce_run\",\"arguments\":{\"program\":\"(/ (count (events \\\"Refund\\\")) (count (events)))\",\"events\":[{\"label\":\"Order\"},{\"label\":\"Order\"},{\"label\":\"Refund\"}]}}}"
  assertContains "MCP reduce_run answers an exact value" red.body "\"exact\":\"1/3\""
  assertContains "MCP reduce_run reports its ticks" red.body "\"tickBudget\":1000000"
  let reasm ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"tools/call\",\"params\":{\"name\":\"check_reassembly\",\"arguments\":{\"signature\":\"AB\"}}}"
  assertContains "MCP check_reassembly finds an evasion with defaults" reasm.body "\"verdict\":\"disproved\""
  assertContains "MCP check_reassembly lists the segments" reasm.body "{\"data\":\"AB\",\"offset\":\"0\"}"
  let proto ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"tools/call\",\"params\":{\"name\":\"check_protocol\",\"arguments\":{\"roles\":[{\"name\":\"Alice\",\"steps\":[{\"send\":{\"to\":{\"atom\":\"Bob\"},\"message\":{\"atom\":\"pin_secr\"}}}]}],\"attacker\":{\"name\":\"Ivo\"},\"formula\":{\"never\":{\"derives\":{\"actor\":\"Ivo\",\"term\":{\"atom\":\"pin_secr\"}}}}}}}"
  assertContains "MCP check_protocol finds a plaintext leak" proto.body "\"verdict\":\"disproved\""
  -- a knows atom asks about a marked secret only: the same question about an unmarked atom is refused
  let unmarked ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"tools/call\",\"params\":{\"name\":\"check_protocol\",\"arguments\":{\"roles\":[{\"name\":\"Alice\",\"steps\":[{\"send\":{\"to\":{\"atom\":\"Bob\"},\"message\":{\"atom\":\"pin\"}}}]}],\"attacker\":{\"name\":\"Ivo\"},\"formula\":{\"never\":{\"derives\":{\"actor\":\"Ivo\",\"term\":{\"atom\":\"pin\"}}}}}}}"
  assertContains "MCP check_protocol refuses a knows question about an unmarked term" unmarked.body "pin, which is not marked secret"
  assertContains "MCP check_protocol shows the send to its addressee, via the attacker" proto.body "{\"event\":\"send\",\"from\":\"Alice\",\"term\":\"pin_secr\",\"to\":\"Bob\",\"via\":\"Ivo\"}"
  -- The answer appears once, as structuredContent; the text block is a one-line summary, not a copy.
  let summaryOf (label body : String) : IO String := do
    let json ← IO.ofExcept (Json.parse body)
    let block ← IO.ofExcept ((json.getObjValD "result").getObjValD "content" |>.getArrVal? 0)
    let text ← IO.ofExcept (block.getObjValAs? String "text")
    let structured := json.getObjValD "result" |>.getObjValD "structuredContent"
    if structured.isNull then throw <| IO.userError s!"{label}: no structuredContent"
    if text.contains '\n' || text.contains '{' || text.length > LeanFM.MCP.logicSummaryLimit then
      throw <| IO.userError s!"{label}: text block is not a one-line summary: {text}"
    IO.println s!"ok: {label}"
    return text
  let protoText ← summaryOf "MCP check_protocol text is a summary, not a second copy" proto.body
  assertContains "MCP check_protocol summary gives verdict and reading" protoText "check_protocol disproved: Assuming no message is lost and no role crashes: on every path, never Ivo can derive pin_secr"
  let badText ← summaryOf "MCP rejection text is a summary" bad.body
  assertContains "MCP rejection summary gives the reason" badText "rejected: "
  let ctlText ← summaryOf "MCP check_ctl text is a summary" ctl.body
  assertContains "MCP check_ctl summary gives the verdict" ctlText "check_ctl disproved"
  -- The MCP Apps view (clause selfhost.mcp.logic.view).
  let toolsJson ← IO.ofExcept (Json.parse toolsListed.body)
  let listedTools ← IO.ofExcept ((toolsJson.getObjValD "result").getObjValD "tools" |>.getArr?)
  for t in listedTools do
    let name ← IO.ofExcept (t.getObjValAs? String "name")
    let uri := ((t.getObjValD "_meta").getObjValD "ui").getObjValAs? String "resourceUri" |>.toOption
    let expected := if logicViewTools.contains name then some logicViewUri
      else if sessionViewTools.contains name then some sessionViewUri
      else if protocolViewTools.contains name then some protocolViewUri
      else if LeanFM.ProofView.proofViewTools.contains name then some LeanFM.ProofView.proofViewUri else none
    if uri != expected then throw <| IO.userError s!"MCP view: {name} declares {uri}, not {expected}"
  IO.println "ok: MCP views are declared on exactly the tools they draw"
  assertContains "MCP lists the view resource" listed.body logicViewUri
  assertContains "MCP lists the view with the MCP Apps MIME type" listed.body "\"mimeType\":\"text/html;profile=mcp-app\""
  let view ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":20,\"method\":\"resources/read\",\"params\":{\"uri\":\"ui://leanfm/logic-view\"}}"
  let viewJson ← IO.ofExcept (Json.parse view.body)
  let viewItem ← IO.ofExcept ((viewJson.getObjValD "result").getObjValD "contents" |>.getArrVal? 0)
  let html ← IO.ofExcept (viewItem.getObjValAs? String "text")
  if html != logicViewHtml then throw <| IO.userError "MCP view: resources/read does not return the compiled view"
  let mime ← IO.ofExcept (viewItem.getObjValAs? String "mimeType")
  if mime != logicViewMimeType then throw <| IO.userError s!"MCP view: wrong MIME type {mime}"
  let csp := ((viewItem.getObjValD "_meta").getObjValD "ui").getObjValD "csp"
  for key in ["connectDomains", "resourceDomains", "frameDomains", "baseUriDomains"] do
    if csp.getObjValD key != Json.arr #[] then throw <| IO.userError s!"MCP view: {key} is not empty"
  IO.println "ok: MCP reads the view with its MIME type and no CSP domains"
  -- Negative requirements: no network, no data as HTML or code, no paths.
  let withoutNamespace := html.replace "http://www.w3.org/2000/svg" ""
  for needle in ["http://", "https://", "src=", "href=", "fetch(", "XMLHttpRequest", "WebSocket", "EventSource",
      "import(", "innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function",
      "/home/", "/Users/", "leanfm://"] do
    if withoutNamespace.contains needle then throw <| IO.userError s!"MCP view: forbidden text {needle}"
  IO.println "ok: MCP view has no network access, no HTML or code from data, and no paths"
  assertContains "MCP view speaks the MCP Apps handshake" html "\"ui/initialize\""
  assertContains "MCP view announces it is ready" html "\"ui/notifications/initialized\""
  assertContains "MCP view renders tool results" html "\"ui/notifications/tool-result\""
  assertContains "MCP view reports its size" html "\"ui/notifications/size-changed\""
  assertContains "MCP view bounds the drawing" html "MAX_STEPS = 64, MAX_ITEMS = 256"
  let unknownUi ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":21,\"method\":\"resources/read\",\"params\":{\"uri\":\"ui://leanfm/other\"}}"
  assertContains "MCP rejects an undeclared ui:// URI" unknownUi.body "unknown resource URI"
  -- Hosts without the extension still get one summary line and the structured answer.
  let protoAgain ← summaryOf "MCP check_protocol result is unchanged by the view" proto.body
  assertContains "MCP check_protocol summary is unchanged" protoAgain "check_protocol disproved"
  -- The session tools and their view (clauses selfhost.mcp.session.tools and .view).
  for t in ["session_check", "session_diagram", "session_mdp", "session_sla", "session_simulate", "session_conform", "session_spans", "session_skeleton", "session_next", "session_compat", "session_ctl", "session_instances", "session_openapi", "session_types", "session_review", "session_actor", "session_dataset", "session_explore", "session_deployment"] do
    assertContains s!"MCP lists {t}" toolsListed.body s!"\"name\":\"{t}\""
  assertContains "MCP instructions point to the session tools" initialized.body "session_check"
  assertContains "MCP instructions require features with strong implication" initialized.body "Require features with strong implication"
  assertContains "MCP instructions require security guarantees with weak implication" initialized.body "security guarantees with weak implication, (weaklyImplies a b)"
  assertContains "MCP lists the session reference" listed.body "leanfm://language/session-reference"
  let sref ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"resources/read\",\"params\":{\"uri\":\"leanfm://language/session-reference\"}}"
  assertContains "MCP serves the session reference" sref.body "# LeanFM session types"
  let sess ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":31,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"lean\":\"protocol PingPong (A, B) { p: Ping from A to B; Pong from B to A cause p status 200; }\"}}}"
  assertContains "MCP session_check reads Lean protocol text through the dispatch" sess.body "\"verdict\":\"ok\""
  assertContains "MCP session_check echoes the Lean text" sess.body "protocol PingPong (A, B)"
  let sessText ← summaryOf "MCP session_check text is a one-line summary" sess.body
  assertContains "MCP session_check summary gives the reading" sessText "session_check ok: PingPong: no issues"
  -- instances interleaved (clause selfhost.session.instances): two paths taking two serial instances in opposite orders
  let inst ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"tools/call\",\"params\":{\"name\":\"session_instances\",\"arguments\":{\"instances\":1,\"lean\":\"protocol P (C, X, Y) { a: A from C to X; b: B from C to Y cause a; Z from C to X cause a; } protocol Q (C, X, Y) { b: B2 from C to Y; a: A2 from C to X cause b; Z2 from C to Y cause b; } system S { instance x : X serial; instance y : Y serial; accept P (fresh C, x, y); accept Q (fresh C, x, y); }\"}}}"
  assertContains "MCP session_instances finds the deadlock through the dispatch" inst.body "\"verdict\":\"deadlock\""
  let instText ← summaryOf "MCP session_instances text is a one-line summary" inst.body
  assertContains "MCP session_instances summary names the path" instText "deadlock after A@s1 from C/s1 to X/x -> B2@s2 from C/s2 to Y/y"
  let sessBad ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":32,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"protocol\":{\"roles\":[\"A\"],\"steps\":[{\"exec\":\"x\"}]}}}}"
  assertContains "MCP session_check rejects an unknown step as a tool error" sessBad.body "\"isError\":true"
  let skel ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":37,\"method\":\"tools/call\",\"params\":{\"name\":\"session_skeleton\",\"arguments\":{\"lean\":\"protocol PingPong (A, B) { p: Ping from A to B; Pong from B to A cause p; }\"}}}"
  -- unlike the other tools, the text is not a one-line summary: the generated code is the answer
  let skelJson ← IO.ofExcept (Json.parse skel.body)
  let skelText ← IO.ofExcept (((skelJson.getObjValD "result").getObjValD "content" |>.getArrVal? 0) >>= (·.getObjValAs? String "text"))
  assertContains "MCP session_skeleton puts the code in the text a model reads" skelText "```python"
  assertContains "MCP session_skeleton writes each state as a class" skelText "class BS1(State):"
  let compatCall ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"tools/call\",\"params\":{\"name\":\"session_compat\",\"arguments\":{\"lean\":\"protocol P (A, B) { x: Ping from A to B; }\",\"old\":\"protocol P (A, B) { x: Ping from A to B; Pong from B to A cause x; }\"}}}"
  assertContains "MCP session_compat answers per role" compatCall.body "\"verdict\":\"incompatible\""
  assertContains "MCP session_compat says who waits" compatCall.body "A waits to receive Pong from B"
  let reviewCall ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"tools/call\",\"params\":{\"name\":\"session_review\",\"arguments\":{\"lean\":\"protocol P (A, B) { Ask from A to B route \\\"GET /x\\\"; }\"}}}"
  assertContains "MCP session_review puts its findings in the text" reviewCall.body "1. [http] Ask from A to B never gets a response"
  let slaCall ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"tools/call\",\"params\":{\"name\":\"session_sla\",\"arguments\":{\"lean\":\"protocol P (A, B) { q: Ask from A to B; Answer from B to A cause q after 100 ms; }\\nrequire per q { every q reaches Answer within 1 second; }\"}}}"
  assertContains "MCP session_sla answers the design verdict" slaCall.body "session_sla met"
  assertContains "MCP session_sla puts the report in the text" slaCall.body "Requirements against the stated assumptions"
  let checks ← LeanFM.CheckMetrics.checkStats.get
  assertContains "MCP counts session_sla in the check metrics" checks.render "leanfm_check_calls_total{tool=\"session_sla\",verdict=\"met\"} 1"
  assertContains "MCP check metrics time every call" checks.render "leanfm_check_duration_seconds_count{tool=\"session_sla\",verdict=\"met\"} 1"
  let skelTs ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":39,\"method\":\"tools/call\",\"params\":{\"name\":\"session_skeleton\",\"arguments\":{\"lean\":\"protocol PingPong (A, B) { p: Ping from A to B; Pong from B to A cause p; }\",\"language\":\"typescript\"}}}"
  assertContains "MCP session_skeleton writes TypeScript in a typescript fence" skelTs.body "```typescript"
  assertContains "MCP session_skeleton TypeScript states extend State" skelTs.body "export class BS1 extends State"
  let skelBad ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":38,\"method\":\"tools/call\",\"params\":{\"name\":\"session_skeleton\",\"arguments\":{\"lean\":\"protocol PingPong (A, B) { }\",\"language\":\"rust\"}}}"
  assertContains "MCP session_skeleton rejects an unknown language" skelBad.body "language rust is not supported"
  let sim ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":33,\"method\":\"tools/call\",\"params\":{\"name\":\"session_simulate\",\"arguments\":{\"seed\":5,\"instances\":3,\"protocol\":{\"roles\":[\"A\",\"B\"],\"steps\":[{\"msg\":\"Ping\",\"id\":\"p\",\"from\":\"A\",\"to\":\"B\"},{\"msg\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"p\"}]}}}}"
  assertContains "MCP session_simulate runs concurrent copies" sim.body "6 events from 3 sessions"
  assertContains "MCP lists the session view" listed.body sessionViewUri
  assertContains "the session view's address carries its version" sessionViewUri "ui://leanfm/session-view/"
  let versioned ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":35,\"method\":\"resources/read\",\"params\":{\"uri\":\"" ++ sessionViewUri ++ "\"}}")
  assertContains "MCP reads the session view at its versioned address" versioned.body "text/html;profile=mcp-app"
  let sview ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":34,\"method\":\"resources/read\",\"params\":{\"uri\":\"ui://leanfm/session-view\"}}"
  let sviewJson ← IO.ofExcept (Json.parse sview.body)
  let sviewItem ← IO.ofExcept ((sviewJson.getObjValD "result").getObjValD "contents" |>.getArrVal? 0)
  let shtml ← IO.ofExcept (sviewItem.getObjValAs? String "text")
  if shtml != sessionViewHtml then throw <| IO.userError "MCP session view: resources/read does not return the compiled view"
  -- the view is larger than the tool-result limit; reading it must still return the whole view
  if compactReply sview.body != sview.body then throw <| IO.userError "MCP session view: resources/read was compacted (the host would get no view)"
  if compactReply sview.body 1000 != sview.body then throw <| IO.userError "MCP session view: a resource read is compacted under a small limit"
  if (sviewItem.getObjValAs? String "mimeType").toOption != some logicViewMimeType then
    throw <| IO.userError "MCP session view: wrong MIME type"
  let scsp := ((sviewItem.getObjValD "_meta").getObjValD "ui").getObjValD "csp"
  for key in ["connectDomains", "resourceDomains", "frameDomains", "baseUriDomains"] do
    if scsp.getObjValD key != Json.arr #[] then throw <| IO.userError s!"MCP session view: {key} is not empty"
  -- Each view's script must parse: a syntax error leaves the view blank in the host, and the
  -- substring checks here cannot see one. Node checks the syntax without running anything.
  let checkScript (label page : String) : IO Unit := do
    let script := match page.splitOn "<script>" with
      | [_, rest] => (rest.splitOn "</script>").headD ""
      | _ => ""
    if script.isEmpty then throw <| IO.userError s!"{label}: no single script element"
    IO.FS.createDirAll ".cache/tests"
    let path := s!".cache/tests/{label.replace " " "-"}.js"
    IO.FS.writeFile path script
    let out ← try IO.Process.output { cmd := "node", args := #["--check", path] }
      catch _ => throw <| IO.userError s!"{label}: node is needed to check the view's script (install Node.js)"
    if out.exitCode != 0 then throw <| IO.userError s!"{label}: the script does not parse:\n{out.stderr}"
    IO.println s!"ok: {label} script parses"
  checkScript "logic view" html
  checkScript "session view" shtml
  -- ...and must run: the view is driven in Node (scripts/session_view_smoke.js, a stub DOM and host)
  -- with real results for the lending example, through the editor, the walk-through, the
  -- animation and every session tool's result. Any exception fails.
  assertContains "MCP exposes external probability layers" toolsListed.body "\"overlay\""
  assertContains "MCP exposes observation horizons" toolsListed.body "\"horizonMs\""
  let lendingLean ← IO.FS.readFile "examples/vibecode/lending/Lending.protocol"
  let bugLog ← IO.ofExcept (Json.parse (← IO.FS.readFile "examples/vibecode/lending/bug-log.json"))
  let callTool (name : String) (args : List (String × Json)) : IO Json := do
    let req := Json.mkObj [("jsonrpc", "2.0"), ("id", 90), ("method", "tools/call"),
      ("params", Json.mkObj [("name", Json.str name), ("arguments", Json.mkObj (("lean", Json.str lendingLean) :: args))])]
    let r ← dispatch req.compress
    let j ← IO.ofExcept (Json.parse r.body)
    pure (j.getObjValD "result")
  let borrow := Json.arr #[Json.mkObj [("id", "w1"), ("from", "Member"), ("to", "Desk"), ("label", "Borrow")]]
  let timedLean ← IO.FS.readFile "examples/sessions/DepositSettlement.leanfm"
  let timedOverlay := Json.mkObj [("name", "test-layer"), ("choices", toJson [
    Json.mkObj [("choice", "illustrative-settlement-v1"), ("weights", toJson ["0", "1"])]] )]
  let timedRequest := Json.mkObj [("jsonrpc", "2.0"), ("id", 91), ("method", "tools/call"),
    ("params", Json.mkObj [("name", "session_simulate"), ("arguments", Json.mkObj [
      ("lean", timedLean), ("overlay", timedOverlay), ("instances", 2), ("seed", 11)])])]
  let timedResponse ← dispatch timedRequest.compress
  assertContains "MCP generates timed traces with an external overlay" timedResponse.body "deadlineReports"
  let timedJson ← IO.ofExcept (Json.parse timedResponse.body)
  let mdpRequest := timedRequest.setObjVal! "params" (Json.mkObj [
    ("name", "session_mdp"), ("arguments", Json.mkObj [("lean", timedLean), ("overlay", timedOverlay)])])
  let mdpResponse ← dispatch mdpRequest.compress
  assertContains "MCP renders the native decision view" mdpResponse.body "terminalProbability"
  let mdpJson ← IO.ofExcept (Json.parse mdpResponse.body)
  let mdpResult := mdpJson.getObjValD "result"
  if (mdpResult.getObjValD "structuredContent").getObjValD "terminalProbability" != Json.str "1" then
    throw (IO.userError "MCP terminal probability is not one")
  let mdpDefinition := (LeanFM.MCP.tools.find? (fun t => (t.getObjValAs? String "name").toOption == some "session_mdp")).getD Json.null
  assertContains "MCP attaches decision diagram to the session app" mdpDefinition.compress "ui://leanfm/session-view"
  let results := Json.mkObj [
    ("mdp", mdpResult),
    ("timed", timedJson.getObjValD "result"),
    ("check", ← callTool "session_check" []),
    ("simulate", ← callTool "session_simulate" [("instances", (5 : Nat)), ("seed", (3 : Nat))]),
    ("conform", ← callTool "session_conform" [("events", bugLog)]),
    ("diagram", ← callTool "session_diagram" []),
    -- groups (selfhost.session.group): one foldable between two roles, one beside a parallel branch
    ("groupDiagram", ← callTool "session_diagram" [("lean", Json.str "protocol Upload (Client, Server, Log) {\n  group Request {\n    Headers from Client to Server;\n    Data from Client to Server;\n    End from Client to Server;\n  }\n  Saved from Server to Client;\n  parallel {\n    group Audit {\n      Note from Server to Log;\n      Ack from Log to Server;\n    }\n  } and {\n    Done from Server to Client;\n  }\n}")]),
    ("skeleton", ← callTool "session_skeleton" []),
    ("ctl", ← callTool "session_ctl" [("formula", (Json.parse "{\"AG\": {\"implies\": [{\"on\": \"Approved\"}, {\"AG\": {\"not\": {\"on\": \"Waitlisted\"}}}]}}").toOption.get!)]),
    ("compat", ← callTool "session_compat" [("old", Json.str lendingLean)]),
    ("actor", ← callTool "session_actor" [("role", "Member")]),
    ("dataset", ← callTool "session_dataset" [("sessions", (500 : Nat))]),
    ("types", ← callTool "session_types" []),
    ("explore", ← callTool "session_explore" []),
    ("exploreFocus", ← callTool "session_explore" [("focus", "Lending")]),
    ("exploreStates", ← callTool "session_explore" [("states", "Desk")]),
    ("exploreMessage", ← callTool "session_explore" [("message", "Borrow")]),
    ("next", Json.arr #[← callTool "session_next" [], ← callTool "session_next" [("events", borrow)]])]
  assertContains "session_simulate derives the stream's sessions" (results.getObjValD "simulate").compress "\"derivedSessions\""
  assertContains "the session tools' diagrams carry their calls for folding" (results.getObjValD "check").compress "\"calls\":[{"
  let kiroDraw (extra : List (String × Json)) : IO Json := do
    match ← LeanFM.KiroDiagram.answer (Json.mkObj ([("dir", Json.str "examples/kiro-shop/.kiro/specs"), ("file", Json.str "examples/sessions/PlaceOrder.leanfm")] ++ extra)) with
    | .ok (text, body) => pure (Json.mkObj [("content", Json.arr #[Json.mkObj [("type", "text"), ("text", text)]]), ("structuredContent", body)])
    | .error e => throw <| IO.userError s!"kiro_diagram: {e}"
  let openspecDraw ← match ← LeanFM.KiroDiagram.openspecAnswer (Json.mkObj [("dir", Json.str "examples/openspec-orders/openspec"),
      ("file", Json.str "examples/sessions/PlaceOrder.leanfm"), ("criterion", Json.str "4.1")]) with
    | .ok (text, body) => pure (Json.mkObj [("content", Json.arr #[Json.mkObj [("type", "text"), ("text", text)]]), ("structuredContent", body)])
    | .error e => throw <| IO.userError s!"openspec_diagram: {e}"
  let results := ((results.setObjVal! "kiroCriteria" (← kiroDraw [("criterion", "2.1")])).setObjVal! "kiroTrace" (← kiroDraw [("view", "trace")])).setObjVal! "openspecCriteria" openspecDraw
  let results := results.setObjVal! "projectView" (← projectViewResults)
  -- a project file's tree in its two answers, the outline and the rows (selfhost.requirements.tree)
  let fileExplore (args : Json) : IO Json := do
    let req := Json.mkObj [("jsonrpc", "2.0"), ("id", (93 : Nat)), ("method", "tools/call"),
      ("params", Json.mkObj [("name", "session_explore"), ("arguments", args)])]
    IO.ofExcept ((Json.parse (← dispatch req.compress).body).map (·.getObjValD "result"))
  let leanFile := Json.mkObj [("project", "LeanFM"), ("file", "LeanFM/LLMGenerated/LeanFM.leanfm")]
  -- project files are off until main turns them on later: on for these two calls only
  let wasOn ← LeanFM.ServerLogs.enabled.get
  LeanFM.ServerLogs.enabled.set true
  let outlineAnswer ← fileExplore leanFile
  let rowsAnswer ← fileExplore (leanFile.setObjVal! "requirementRows" (Json.bool true))
  LeanFM.ServerLogs.enabled.set wasOn
  if (outlineAnswer.getObjValAs? Bool "isError").toOption == some true || (rowsAnswer.getObjValAs? Bool "isError").toOption == some true then
    throw <| IO.userError "session_explore of LeanFM's own protocol by project and file was refused for the view's fixtures"
  let results := (results.setObjVal! "exploreFile" outlineAnswer).setObjVal! "exploreRows" rowsAnswer
  IO.FS.writeFile ".cache/tests/session-view.html" shtml
  IO.FS.writeFile ".cache/tests/session-view-results.json" results.compress
  let smoke ← IO.Process.output { cmd := "node", args := #["scripts/session_view_smoke.js",
    ".cache/tests/session-view.html", ".cache/tests/session-view-results.json"] }
  if smoke.exitCode != 0 then
    throw <| IO.userError s!"MCP session view fails when driven:\n{smoke.stdout}{smoke.stderr}"
  IO.println s!"ok: MCP session view runs every session tool's result, the walk-through and the animation ({(smoke.stdout.splitOn "\n").length - 1} checks)"
  -- the view in a whole browser window (clause selfhost.mcp.session.standalone)
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"failed: {label}"
  let host := LeanFM.MCP.sessionHostHtml
  -- never wider than its window (clause selfhost.mcp.session.view)
  expect "the view's outer grid has one column of minmax(0, 1fr), so it is never wider than its window" (LeanFM.MCP.sessionViewHtml.contains "main { padding: 14px 16px 16px; display: grid; grid-template-columns: minmax(0, 1fr);")
  expect "long text breaks rather than widen the page, and the code grid is one column when narrow" (LeanFM.MCP.sessionViewHtml.contains "main { overflow-wrap: anywhere; }" && LeanFM.MCP.sessionViewHtml.contains "@media (max-width: 700px) { .codegrid { grid-template-columns: minmax(0, 1fr); } }")
  expect "a long tree row wraps in its panel" (LeanFM.MCP.sessionViewHtml.contains ".frow .fname { min-width: 0; overflow-wrap: anywhere; }" && !LeanFM.MCP.sessionViewHtml.contains "padding: 1px 10px; white-space: nowrap;")
  expect "the standalone page passes a rate from the address only when it is a positive number of at most 4 digits and 3 decimals"
    (host.contains "if (rate && /^[0-9]{1,4}(\\.[0-9]{1,3})?$/.test(rate) && Number(rate) > 0) args.rate = Number(rate);")
  expect "the standalone page frames the view with scripts only, as the frame's own document" (host.contains "sandbox=\"allow-scripts\"></iframe>" && host.contains "const APP_PATH = PROOF_VIEW ? \"/view/proof\" : PROTOCOL_VIEW ? \"/view/protocol\" : \"/view/app\";" && host.contains "fetch(APP_PATH" && host.contains "frame.srcdoc")
  expect "the view keeps its own policy inside the standalone page's frame" (host.contains ("const APP_POLICY = \"" ++ LeanFM.MCP.sessionAppPolicy ++ "\""))
  expect "the standalone page offers no chat stage" (!host.contains "\"chat\"")
  -- nor does the view: picking a project before any stage opened its spec, never stage chat (refused)
  expect "the view asks for no chat stage, and a project picked first opens on its spec"
    (!LeanFM.MCP.sessionViewHtml.contains "\"chat\"" && LeanFM.MCP.sessionViewHtml.contains "openStage(nav.stage || \"requirements\", {})")
  expect "the standalone page forwards tool calls to this server's /mcp" (host.contains "fetch(\"/mcp\"")
  expect "a .leanfm file opens in the protocol view unless view=session asks for the session view (view=proof is the proof view)"
    (host.contains "const PROTOCOL_VIEW = !PROOF_VIEW && (query.get(\"view\") === \"protocol\" || (!!query.get(\"file\") && query.get(\"view\") !== \"session\"));")
  expect "the standalone page offers only full screen, except the protocol or proof view asked to show inline"
    (host.contains "availableDisplayModes: [MODE]" && host.contains "const MODE = (PROTOCOL_VIEW || PROOF_VIEW) && query.get(\"mode\") === \"inline\" ? \"inline\" : \"fullscreen\";")
  -- the protocol view (clause selfhost.mcp.protocol-view)
  let pv := LeanFM.MCP.protocolViewHtml
  checkScript "protocol view" pv
  for needle in ["http://", "https://", "src=\"", "href=", "fetch(", "XMLHttpRequest", "WebSocket", "innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function", "DOMParser"] do
    if (pv.replace "http://www.w3.org/2000/svg" "").contains needle then throw <| IO.userError s!"protocol view: forbidden text {needle}"
  expect "the protocol view moves with the four arrow keys and Home and End"
    (["\"ArrowDown\"", "\"ArrowUp\"", "\"ArrowRight\"", "\"ArrowLeft\"", "\"Home\"", "\"End\""].all (fun k : String => pv.contains k))
  expect "the protocol view stacks text above drawing under 560 pixels" (pv.contains "@media (max-width: 560px) { #panes { grid-template-columns: minmax(0, 1fr); }")
  expect "the protocol view switches between possible, simulated and actual, by button and by 1 2 3, and steps a run with n and p"
    (["data-source=\"possible\"", "data-source=\"simulated\"", "data-source=\"actual\"", "e.key === \"1\"", "e.key === \"n\"", "e.key === \"p\""].all (fun k : String => pv.contains k))
  expect "the protocol view shows an answer only while its source, seed, theme and node hold" (pv.contains "if (selected === id && d.node === id && keyOf(id) === key) showDrawing(d);")
  expect "the protocol view forwards a run's parameters and shows its load" (pv.contains "\"service\", \"capacity\", \"rate\", \"sessions\", \"measured\", \"allowing\", \"assuming\"]" && pv.contains "load.reading")
  -- the crash view: one button per set of roles down, sent with each drawing, c to move (selfhost.mcp.protocol-view.crash)
  expect "the protocol view offers the sets of roles down and sends the one picked"
    (pv.contains "id=\"crash\"" && pv.contains "if (downSet.length) args.down = downSet;" && pv.contains "e.key === \"c\"" && pv.contains "b.disabled = true")
  expect "the protocol view marks the lines of possibilities no requirement names, from LeanFM's answer"
    (pv.contains "unhandled = sc.unhandled && typeof sc.unhandled === \"object\"" && pv.contains "rows[l - 1].title = \"possible, named by no requirement\"" &&
     pv.contains "if (q && typeof q.question === \"string\") parts.push(el(\"div\", \"question\", q.question));" &&
     pv.contains "rows[l - 1].title = \"possible, taken in this run, named by no requirement\"" &&
     pv.contains "else if (e.key === \"u\" || e.key === \"U\") {" && pv.contains "n p event · u unhandled · c crash · space fold · f fold inside · F open all · + − size · h contrast" && pv.contains ":root[data-contrast=\"high\"]" && pv.contains "document.body.style.zoom = String(zoom);")
  expect "the protocol view lists each eventually's deadline and marks a late pair" (pv.contains "const dl = run.deadlines;" && pv.contains "markPair(o.cause, o.answer)")
  expect "the protocol view shows LeanFM's SVG as a data: image" (pv.contains "img.src = \"data:image/svg+xml;charset=utf-8,\" + encodeURIComponent(d.svg);")
  let protoList ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 91), ("method", "tools/list")]).compress
  expect "protocol_view takes a run's parameters" (["\"service\"", "\"capacity\"", "\"rate\"", "\"sessions\"", "\"measured\""].all fun k : String => LeanFM.MCP.tools.any fun t => (t.getObjValAs? String "name").toOption == some "protocol_view" && t.compress.contains k)
  -- a run is kept: the second node of the same simulated run reads it (selfhost.session.load)
  let runCall (node : Nat) : IO String := do
    let r ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 94), ("method", "tools/call"), ("params", Json.mkObj [("name", "protocol_view"),
      ("arguments", Json.mkObj [("example", "ride"), ("source", "simulated"), ("outline", Json.bool false), ("node", toJson node),
        ("service", Json.mkObj [("Request", "7 ms")])])])]).compress
    pure r.body
  let first ← runCall 0
  let second ← runCall 4
  expect "the same simulated run asked for another node is kept" (first.contains "\"cache\":\"new\"" && second.contains "\"cache\":\"kept\"")
  -- numbered diagrams (selfhost.mcp.diagrams), in a registry of the test's own
  LeanFM.DiagramRegistry.registryPath.set (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl")
  if ← (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl").pathExists then IO.FS.removeFile (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl")
  let drawAt (node : Nat) (theme : String) : IO String := do
    let r ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 95), ("method", "tools/call"), ("params", Json.mkObj [("name", "protocol_view"),
      ("arguments", Json.mkObj [("example", "ride"), ("outline", Json.bool false), ("node", toJson node), ("theme", Json.str theme)])])]).compress
    pure r.body
  let d1 ← drawAt 4 "dark"
  let d1again ← drawAt 4 "light"
  let d2 ← drawAt 5 "dark"
  expect "a drawing is Diagram 1, the same drawing in another theme keeps it, the next part is Diagram 2"
    (d1.contains "\"diagram\":1" && d1.contains "Diagram 1: Ride › loop Dispatch › Driver decides: choice of 2" &&
     d1again.contains "\"diagram\":1" && d2.contains "\"diagram\":2")
  let found ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 96), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [("n", toJson (1 : Nat))])])]).compress
  let missing ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 97), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [("n", toJson (9 : Nat))])])]).compress
  expect "diagram 1 is found where it was drawn, unchanged; diagram 9 is refused naming how many there are"
    (found.body.contains "the text is unchanged" && missing.body.contains "there is no diagram 9: 2 have been drawn")
  let diagrams ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 98), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [])])]).compress
  expect "diagram without n lists every diagram so far, newest first"
    (diagrams.body.contains "2 diagrams drawn so far" && diagrams.body.contains "Diagram 2: example ride: Ride › loop Dispatch › Driver decides: choice of 2 › branch 1" &&
     ((diagrams.body.splitOn "Diagram 2:").headD "").length < ((diagrams.body.splitOn "Diagram 1:").headD "").length)
  let kept := (← IO.FS.readFile (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl")).splitOn "\n" |>.filter (· != "")
  expect "the registry keeps one line per diagram, under the project's .cache" (kept.length == 2)
  -- another server of the project appended a diagram: it is seen, and the next one numbered follows it
  IO.FS.withFile (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl") .append fun h =>
    h.putStrLn (Json.mkObj [("n", toJson (99 : Nat)), ("args", Json.mkObj [("example", "other"), ("part", toJson (0 : Nat))])]).compress
  let d3 ← drawAt 6 "dark"
  let listedAfter ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 99), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [])])]).compress
  IO.FS.withFile (System.FilePath.mk ".cache" / "tests" / "diagrams.jsonl") .append fun h =>
    h.putStrLn (Json.mkObj [("n", toJson (99 : Nat)), ("args", Json.mkObj [("example", "another"), ("part", toJson (0 : Nat))]), ("path", Json.arr #["Twin"])]).compress
  let twin ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 100), ("method", "tools/call"), ("params", Json.mkObj [("name", "diagram"), ("arguments", Json.mkObj [("n", toJson (99 : Nat))])])]).compress
  expect "a number two servers took before numbering was locked is refused, naming both drawings"
    (twin.body.contains "diagram 99 names 2 drawings" && twin.body.contains "Twin")
  expect "a diagram another server added is seen, and the next one drawn is numbered after it, not from a count in memory"
    (d3.contains "\"diagram\":100" && listedAfter.body.contains "4 diagrams drawn so far" && !listedAfter.body.contains "(its text changed since)")
  expect "the view host opens a numbered crash drawing with its roles down, and takes down= from the address"
    (host.contains "for (const k of [\"allowing\", \"down\"])" && host.contains "if (down && down.length <= 400")
  expect "the protocol view puts each mark on its line with what it was checked under"
    (pv.contains "reqMarks = sc.requirements && Array.isArray(sc.requirements.marks)" && pv.contains "\"under \" + under.map")
  expect "the protocol view names each drawing's number" (pv.contains "\"Diagram \" + d.diagram")
  expect "protocol_view is listed with the versioned protocol view" (protoList.body.contains LeanFM.MCP.protocolViewUri && protoList.body.contains "\"protocol_view\"")
  for uri in [LeanFM.MCP.protocolViewUri, LeanFM.MCP.protocolViewBareUri] do
    let r ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 92), ("method", "resources/read"), ("params", Json.mkObj [("uri", Json.str uri)])]).compress
    let text := match Json.parse r.body with
      | .ok j => ((((j.getObjValD "result").getObjValD "contents").getArrVal? 0).toOption.getD Json.null).getObjValAs? String "text" |>.toOption.getD ""
      | .error _ => ""
    expect s!"resources/read {uri} answers the protocol view" (text == pv)
  let protoCall ← dispatch (Json.mkObj [("jsonrpc", "2.0"), ("id", 93), ("method", "tools/call"),
    ("params", Json.mkObj [("name", "protocol_view"), ("arguments", Json.mkObj [("example", "ride")])])]).compress
  expect "protocol_view on ride answers the tree and node 0's drawing" (protoCall.body.contains "\"tree\"" && protoCall.body.contains "\"drawing\"" && protoCall.body.contains "Ride: 15 messages")
  let hostListed := ((host.splitOn "const VIEW_TOOLS = [").getD 1 "").splitOn "];" |>.headD ""
  let hostNames : List String := (hostListed.splitOn "\"").zipIdx.filterMap (fun (x, i) => if i % 2 == 1 then some x else none)
  expect "the standalone page forwards exactly the view's tools and session_next"
    (hostNames.length == LeanFM.MCP.sessionHostTools.length && LeanFM.MCP.sessionHostTools.all hostNames.contains)
  for needle in ["http://", "https://", "innerHTML", "outerHTML", "eval(", "new Function", "allow-same-origin"] do
    if host.contains needle then throw <| IO.userError s!"standalone session page: forbidden text {needle}"
  IO.FS.writeFile ".cache/tests/session-host.js" (((host.splitOn "<script>").getD 1 "").splitOn "</script>" |>.headD "")
  let hostCheck ← IO.Process.output { cmd := "node", args := #["--check", ".cache/tests/session-host.js"] }
  if hostCheck.exitCode != 0 then throw <| IO.userError s!"standalone session page script does not parse:\n{hostCheck.stderr}"
  IO.println "ok: the standalone session page's script parses"
  let sbare := shtml.replace "http://www.w3.org/2000/svg" ""
  for needle in ["http://", "https://", "src=", "href=", "fetch(", "XMLHttpRequest", "WebSocket", "EventSource",
      "import(", "innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function",
      "DOMParser", "/home/", "/Users/", "leanfm://"] do
    if sbare.contains needle then throw <| IO.userError s!"MCP session view: forbidden text {needle}"
  IO.println "ok: MCP session view has no network access, no HTML or code from data, and no paths"
  assertContains "MCP session view speaks the MCP Apps handshake" shtml "\"ui/initialize\""
  assertContains "MCP session view renders tool results" shtml "\"ui/notifications/tool-result\""
  assertContains "MCP session view reports its size" shtml "\"ui/notifications/size-changed\""
  assertContains "MCP session view builds SVG elements, not markup" shtml "createElementNS"
  assertContains "MCP session view bounds the drawing" shtml "MAX_SHAPES = 4000, MAX_EVENTS = 600"
  assertContains "MCP session view starts the animation in full detail" shtml "detail = true"
  assertContains "MCP session view scrolls the animation both ways" shtml ".seq { overflow: auto;"
  assertContains "MCP session view tries seeds until every role takes part" shtml "const ANIM_TRIES = 8;"
  assertContains "MCP session view offers full screen" shtml "availableDisplayModes: [\"inline\", \"fullscreen\"]"
  assertContains "MCP session view asks the host for full screen" shtml "\"ui/request-display-mode\""
  assertContains "MCP session view plays one session alone" shtml "function sessionBody(body, keepIt)"
  assertContains "MCP session view picks sessions derived by LeanFM, not read from the events" shtml "body.derivedSessions"
  assertContains "MCP session view folds calls and elides the roles they hide" shtml "CALL_ROW = 30"
  assertContains "MCP session view shows every role's OpenAPI" shtml "async function openapiAll()"
  assertContains "MCP session view shows OpenAPI as coloured YAML" shtml "function yamlPre(text)"
  assertContains "MCP session view builds properties from the protocol's messages" shtml "const PROP_PATTERNS = ["
  assertContains "MCP session view scales its text and drawings, down to 10%" shtml "const UI_SCALES = [0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1, 1.1, 1.25, 1.5];"
  assertContains "MCP session view shrinks every drawing to the width in full screen" shtml ":root[data-mode=\"fullscreen\"] .scroll > svg, :root[data-mode=\"fullscreen\"] .scroll > img { max-width: 100%; height: auto; }"
  assertContains "MCP session view fits a state machine at any zoom" shtml "zoom = Math.max(0.02, Math.min(1, (seen - 20) / Math.max(1, fit.w)))"
  assertContains "MCP session view offers the walk-through" shtml "const WALK_TOOL = \"session_next\", MAX_WALK = 200;"
  let promptsListed ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":35,\"method\":\"prompts/list\"}"
  assertContains "MCP offers the session design prompt" promptsListed.body "design_with_session_types"
  let promptGot ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":36,\"method\":\"prompts/get\",\"params\":{\"name\":\"design_with_session_types\"}}"
  assertContains "MCP session design prompt ends at session_conform" promptGot.body "session_conform"
  assertContains "MCP session view edits through tools/call" shtml "\"tools/call\""
  assertContains "MCP session view calls only the session tools, bounded" shtml "const EDIT_TOOLS = [\"session_check\", \"session_simulate\", \"session_mdp\", \"session_actor\", \"session_dataset\", \"session_types\", \"session_explore\", \"session_review\", \"session_ctl\", \"session_sla\", \"session_instances\", \"session_skeleton\", \"session_openapi\"], MAX_EDIT_BYTES = 65536"
  let expect (label : String) (ok : Bool) : IO Unit :=
    if ok then IO.println s!"ok: {label}" else throw <| IO.userError s!"MCP stdio: {label}"
  -- compaction to the 25,000-token limit
  let step (i : Nat) : Json := Json.mkObj [("state", Json.str s!"s{i}"), ("message", Json.str "m"),
    ("holds", Json.mkObj [("Ivo", Json.arr ((List.range 40).map (fun k => Json.str s!"term-{i}-{k}")).toArray)])]
  let replyWith (n : Nat) : String := (Json.mkObj [("jsonrpc", "2.0"), ("id", (7 : Nat)), ("result", Json.mkObj
    [("structuredContent", Json.mkObj [("verdict", "disproved"), ("evidence", Json.mkObj [("path", Json.arr ((List.range n).map step).toArray)])])])]).compress
  let huge := replyWith 400
  let compacted := compactReply huge 20000
  expect "MCP compacts an oversized reply below the limit, keeping its verdict" (huge.length > 20000 && compacted.length ≤ 20000 && compacted.contains "\"verdict\":\"disproved\"" && compacted.contains "omitted")
  let irreducible := compactReply huge 200
  expect "MCP replaces an irreducible reply with error -32000" (irreducible.contains "-32000" && irreducible.length < 400)
  -- standard input and output (clause selfhost.mcp.stdio): the same dispatch, one message per line
  let sInit ← stdioReply "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}\r\n"
  expect "MCP stdio answers initialize on one line" (match sInit with
    | some l => l.contains "\"protocolVersion\"" && !l.contains "\n" && l.contains "\"id\":1"
    | none => false)
  expect "MCP stdio writes nothing for a notification" ((← stdioReply "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}").isNone)
  expect "MCP stdio writes nothing for a blank line" ((← stdioReply "  \n").isNone)
  expect "MCP stdio writes nothing for a response the client sends" ((← stdioReply "{\"jsonrpc\":\"2.0\",\"id\":9,\"result\":{}}").isNone)
  expect "MCP stdio answers a line that is not JSON with -32700" (match ← stdioReply "not json" with
    | some l => l.contains "-32700" && !l.contains "\n"
    | none => false)
  let hugeLine := "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"ping\",\"params\":{\"x\":\"" ++ String.ofList (List.replicate (maxBodyBytes + 1) 'a') ++ "\"}}"
  expect "MCP stdio refuses a message over 256 KiB with -32600" (match ← stdioReply hugeLine with
    | some l => l.contains "-32600" && l.length < 400
    | none => false)
  let sTools ← stdioReply "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/list\"}"
  let hTools ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/list\"}"
  expect "MCP stdio lists the same tools as leanfm-server's /mcp" (sTools == some hTools.body)
  -- the relay waits for a child's answer exactly when the child writes one (clause selfhost.mcp.through)
  for l in ["", "  \n", "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}", "{\"jsonrpc\":\"2.0\",\"id\":9,\"result\":{}}",
            "not json", "[1]", "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"ping\"}", hugeLine] do
    expect s!"MCP stdioAnswers agrees with stdioReply on {(l.take 40).toString}" (stdioAnswers l == (← stdioReply l).isSome)
  let sActor ← stdioReply "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"tools/call\",\"params\":{\"name\":\"session_actor\",\"arguments\":{\"role\":\"B\",\"lean\":\"protocol PingPong (A, B) { p: Ping from A to B; Pong from B to A cause p status 200; }\"}}}"
  expect "MCP stdio runs session_actor" (match sActor with
    | some l => l.contains "\"verdict\":\"projected\"" && l.contains "PingPong as B sees it"
    | none => false)
  let sData ← stdioReply "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"tools/call\",\"params\":{\"name\":\"session_dataset\",\"arguments\":{\"sessions\":50,\"lean\":\"protocol PingPong (A, B) { p: Ping from A to B; Pong from B to A cause p status 200; }\"}}}"
  expect "MCP stdio runs session_dataset" (match sData with
    | some l => l.contains "\"verdict\":\"generated\"" && l.contains "\"sessions\":50"
    | none => false)
  -- the examples LeanFM carries (clause selfhost.session.explorer): compiled in, each still the file it came from
  for (name, path, text) in LeanFM.SessionTools.examples do
    let onDisk ← IO.FS.readFile path
    expect s!"MCP example {name} is the current {path} (rebuild LeanFM.SessionTools after changing it)" (onDisk == text)
  let ex ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":40,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\"}}}"
  expect "MCP session_explore outlines the GoServer example" (ex.body.contains "\"verdict\":\"outlined\"" && ex.body.contains "include Challenge" && ex.body.length < 100000)
  let exFocus ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":41,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"focus\":\"Challenge\"}}}"
  expect "MCP session_explore draws one GoServer protocol" (exFocus.body.contains "\"verdict\":\"drawn\"" && exFocus.body.contains "\"focus\":\"Challenge\"")
  let exMsg ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":47,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"message\":\"PlayMove\"}}}"
  expect "MCP session_explore describes a GoServer message: example JSON, schema and protobuf" (exMsg.body.contains "\"verdict\":\"described\"" && exMsg.body.contains "message PlayMove {" && exMsg.body.contains "\"moveNo\":\"0\"")
  let exStates ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":48,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"states\":\"Bot\"}}}"
  expect "MCP session_explore gives the Bot's state machine, End included" (exStates.body.contains "\"verdict\":\"states\"" && exStates.body.contains "receive BotTurn from Server" && exStates.body.contains "\"to\":\"End\"")
  let exNoRole ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":49,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"states\":\"Mallory\"}}}"
  expect "MCP session_explore refuses a state machine of a role the protocol does not have" (exNoRole.body.contains "Mallory is not a role of GoServer")
  let exFocusStates ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":51,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"focus\":\"Turn\",\"states\":\"Bot\"}}}"
  expect "MCP session_explore gives a role's state machine in one protocol of the text" (exFocusStates.body.contains "\"verdict\":\"states\"" && exFocusStates.body.contains "\"name\":\"Turn\"" && exFocusStates.body.contains "receive BotTurn from Server")
  let exFocusNoRole ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":52,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"focus\":\"CreateRoomP\",\"states\":\"Bot\"}}}"
  expect "MCP session_explore refuses a role the focused protocol does not have" (exFocusNoRole.body.contains "Bot is not a role of CreateRoomP")
  let exNoMsg ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":50,\"method\":\"tools/call\",\"params\":{\"name\":\"session_explore\",\"arguments\":{\"example\":\"goserver\",\"message\":\"Nope\"}}}"
  expect "MCP session_explore refuses a message the protocol does not have" (exNoMsg.body.contains "Nope is not a message of GoServer")
  -- the walk names its state, the same after a loop's pass as at its start
  let n0 ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":51,\"method\":\"tools/call\",\"params\":{\"name\":\"session_next\",\"arguments\":{\"lean\":\"protocol L (A, B) { loop Loop { choice { More from A to B; continue Loop; } or { Stop from A to B; } } }\"}}}"
  let n1 ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":52,\"method\":\"tools/call\",\"params\":{\"name\":\"session_next\",\"arguments\":{\"lean\":\"protocol L (A, B) { loop Loop { choice { More from A to B; continue Loop; } or { Stop from A to B; } } }\",\"events\":[{\"id\":\"e1\",\"from\":\"A\",\"to\":\"B\",\"label\":\"More\"}]}}}"
  let n2 ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":53,\"method\":\"tools/call\",\"params\":{\"name\":\"session_next\",\"arguments\":{\"lean\":\"protocol L (A, B) { loop Loop { choice { More from A to B; continue Loop; } or { Stop from A to B; } } }\",\"events\":[{\"id\":\"e1\",\"from\":\"A\",\"to\":\"B\",\"label\":\"Stop\"}]}}}"
  let stateOf (r : Response) : String := match Json.parse r.body with
    | .ok j => (((j.getObjValD "result").getObjValD "structuredContent").getObjValAs? String "state").toOption.getD ""
    | .error _ => ""
  expect "MCP session_next names the state: a loop's pass returns to it, an end does not" (stateOf n0 != "" && stateOf n0 == stateOf n1 && stateOf n0 != stateOf n2)
  -- GoServer is an HTTP site: its session type routes 18 requests (sign-in, joining and watching a game and sign-out among them) (route "POST /api/..."), so the
  -- Server's projection is an OpenAPI document of 18 operations, and the review checks HTTP
  let oa ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":54,\"method\":\"tools/call\",\"params\":{\"name\":\"session_openapi\",\"arguments\":{\"example\":\"goserver\",\"role\":\"Server\"}}}"
  expect "MCP session_openapi gives GoServer's Server 18 operations within the result limit" (oa.body.contains "OpenAPI 3.1 for Server, 18 operations" && oa.body.contains "/api/play_move" && compactReply oa.body == oa.body)
  let srv ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":55,\"method\":\"tools/call\",\"params\":{\"name\":\"session_actor\",\"arguments\":{\"example\":\"goserver\",\"role\":\"Server\"}}}"
  expect "MCP session_actor of GoServer's Server serves 18 routes within the result limit, naming what it left out" (srv.body.contains "serves 18 routes" && srv.body.contains "the same document is in openapiYaml" && compactReply srv.body == srv.body)
  let rv ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":56,\"method\":\"tools/call\",\"params\":{\"name\":\"session_review\",\"arguments\":{\"example\":\"goserver\"}}}"
  expect "MCP session_review of GoServer checks HTTP and liveness over its whole state graph: clean" (rv.body.contains "\"verdict\":\"clean\"" && rv.body.contains "HTTP from 19 routed requests, liveness" && !rv.body.contains "not checked")
  -- GoServer's properties are decided, not skipped: its whole state graph passes the states limit, so a
  -- question no one thread answers is decided on smaller models (selfhost.session.accept-beside)
  let gEf ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":57,\"method\":\"tools/call\",\"params\":{\"name\":\"session_ctl\",\"arguments\":{\"example\":\"goserver\",\"formula\":{\"EF\":{\"on\":\"PlayMove\"}}}}}"
  -- PlayMove is a message of one thread, the session of a seat's moves, so it is decided over that
  -- thread's own machine (selfhost.session.threads), not over every thread interleaved
  expect "MCP session_ctl proves PlayMove can happen in GoServer over its own thread's 11 states (a seat's request, one of five kinds, which SignOut may end), with a witness" (gEf.body.contains "\"verdict\":\"proved\"" && gEf.body.contains "\"states\":11" && gEf.body.contains "except by SignOut" && gEf.body.contains "\"thread\":\"GoServer / accept / branch 2 / block 2 accept / accept, ended by SignOut\"" && gEf.body.contains "witness: PlayMove")
  expect "MCP session_ctl answers the formula in CTL notation" (gEf.body.contains "\"notation\":\"possibly PlayMove\"")
  let afStart ← IO.monoMsNow
  let gAf ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":58,\"method\":\"tools/call\",\"params\":{\"name\":\"session_ctl\",\"arguments\":{\"example\":\"goserver\",\"formula\":{\"AF\":{\"on\":\"PlayMove\"}}}}}"
  let afMs := (← IO.monoMsNow) - afStart
  -- the checker model is built in linear time (selfhost.session.ctl-scale), and the search stops at its limit
  expect s!"MCP session_ctl decides GoServer's AF over all its threads interleaved in under 5 s (took {afMs} ms)" (afMs < 5000)
  expect "MCP session_ctl disproves that PlayMove always happens in GoServer, with a counterexample that loops" (gAf.body.contains "\"verdict\":\"disproved\"" && gAf.body.contains "counterexample:" && gAf.body.contains "then repeats from")
  let exBad ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":42,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"example\":\"../../etc/passwd\"}}}"
  expect "MCP refuses an example LeanFM does not carry, naming the ones it does" (exBad.body.contains "example must be one of goserver" && !exBad.body.contains "root:")
  let exBoth ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":43,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"example\":\"ride\",\"lean\":\"protocol P (A, B) { X from A to B; }\"}}}"
  expect "MCP refuses example and lean together" (exBoth.body.contains "give example or lean")
  let chk ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":44,\"method\":\"tools/call\",\"params\":{\"name\":\"session_check\",\"arguments\":{\"example\":\"goserver\"}}}"
  expect "MCP session_check of GoServer fits the result limit, saying what it left out" (chk.body.contains "\"verdict\":\"ok\"" && (chk.body.contains "projections (each role" || !chk.body.contains "\"omitted\"") && compactReply chk.body == chk.body)
  let big ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":45,\"method\":\"tools/call\",\"params\":{\"name\":\"session_dataset\",\"arguments\":{\"example\":\"goserver\",\"sessions\":10000}}}"
  expect "MCP session_dataset runs 10000 GoServer sessions within the result limit" (big.body.contains "\"sessions\":10000" && big.body.contains "distinct paths" && big.body.length < 100000)
  let tooBig ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":46,\"method\":\"tools/call\",\"params\":{\"name\":\"session_dataset\",\"arguments\":{\"sessions\":2000,\"lean\":\"protocol Forever (A, B) { loop L { Ping from A to B; continue L; } }\"}}}"
  expect "MCP session_dataset refuses more than 1000000 events rather than truncating" (tooBig.body.contains "would exceed 1000000 events")
  -- LeanFM's own requirements and mappings are readable resources
  for uri in ["leanfm://project/specification/SelfHosting.lean", "leanfm://project/specification/McpLogicImplementation.lean",
      "leanfm://project/specification/SessionImplementation.lean"] do
    let r ← dispatch ("{\"jsonrpc\":\"2.0\",\"id\":30,\"method\":\"resources/read\",\"params\":{\"uri\":\"" ++ uri ++ "\"}}")
    assertContains s!"MCP lists {uri}" listed.body uri
    assertContains s!"MCP reads {uri}" r.body "\"contents\""
  assertContains "MCP instructions point at LeanFM's own requirements" initialized.body "SelfHosting.lean"
  -- server_logs (LeanFM/ServerLogs.lean): off and unlisted until the executable turns it on
  let offList ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":70,\"method\":\"tools/list\"}"
  expect "MCP does not list server_logs on a host that has not enabled it" (!offList.body.contains "\"server_logs\"")
  let offCall ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":71,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\"}}}"
  expect "MCP refuses server_logs where it is off" (offCall.body.contains "server_logs is off on this host" && !offCall.body.contains "\"lines\"")
  projectViewOffTests offList.body
  projectFilesOffTests
  serverInfoOffTests offList.body
  LeanFM.ServerLogs.enable
  serverInfoTests
  projectViewTests
  crashViewProjectTests
  projectFilesTests
  let onList ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":72,\"method\":\"tools/list\"}"
  expect "MCP lists server_logs once enabled" (onList.body.contains "\"name\":\"server_logs\"")
  let idx ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":73,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{}}}"
  expect "MCP server_logs without log lists the logs it can show" (idx.body.contains "desktop-mcp" && idx.body.contains "logs/serve.log")
  let trav ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":74,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"../../etc/passwd\"}}}"
  expect "MCP server_logs refuses a path, naming the logs it serves" (trav.body.contains "log must be one of desktop-mcp" && !trav.body.contains "root:")
  let zero ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":75,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"lines\":0}}}"
  expect "MCP server_logs refuses lines outside 1 to 2000" (zero.body.contains "lines must be between 1 and 2000")
  -- server_logs' bounds are limits (selfhost.mcp.limits.logs): the refusal names logLines; raised, the
  -- same lines are read; a malformed limits argument is refused; logChars 10 drops lines, saying so
  let over ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":81,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"lines\":2001}}}"
  expect "MCP server_logs names logLines when lines is over it" (over.body.contains "logLines")
  let raised ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":82,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"lines\":2001,\"limits\":{\"logLines\":3000}}}}"
  expect "MCP server_logs reads 2001 lines with logLines 3000" (raised.body.contains "\"log\":\"serve\"" && !raised.body.contains "lines must be between")
  let bad ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":83,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"limits\":{\"noSuch\":3}}}}"
  expect "MCP server_logs refuses an unknown limit" (bad.body.contains "unknown limit noSuch")
  let tiny ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":84,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"lines\":5,\"limits\":{\"logChars\":10}}}}"
  expect "MCP server_logs drops lines past logChars and says so, naming it" (!tiny.body.contains "\"found\":true" || tiny.body.contains "logChars")
  let serve ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":76,\"method\":\"tools/call\",\"params\":{\"name\":\"server_logs\",\"arguments\":{\"log\":\"serve\",\"lines\":5}}}"
  expect "MCP server_logs answers a named log within the result limit" (serve.body.contains "\"log\":\"serve\"" && serve.body.length < 100000)
  expect "server_logs redacts bearer tokens, API keys and token= values"
    (LeanFM.ServerLogs.redactLine "Authorization: Bearer abc123 key=sk-ABCDEFGHIJKLMNOPQRSTUV token=s3cret token=none"
      == "Authorization: Bearer [redacted] [redacted] token=[redacted] token=none")
  expect "server_logs prints times as UTC" (LeanFM.ServerLogs.isoUtc 1794853518 == "2026-11-16T18:25:18Z")
  let (st, _, _) ← LeanFM.ServerLogs.httpAnswer "/tools/logs?log=..%2F..%2Fetc%2Fpasswd"
  expect "GET /tools/logs refuses a path with 400" (st == 400)
  -- the model token (selfhost.mcp.model-token): a held token for the same text is a hit with the same answer
  let ctlCall (id : Nat) (text : String) (extra : String) : IO Json := do
    let r ← dispatch s!"\{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"tools/call\",\"params\":\{\"name\":\"session_ctl\",\"arguments\":\{\"lean\":{(Json.str text).compress},\"formula\":\"(possibly (on Quote))\"{extra}}}}"
    pure ((((Json.parse r.body).toOption.getD Json.null).getObjValD "result").getObjValD "structuredContent")
  let shop := "protocol Shop (Client, Shop) { o: Order from Client to Shop; choice { Quote from Shop to Client cause o; } or { SoldOut from Shop to Client cause o; } }"
  let first ← ctlCall 400 shop ""
  let token := (first.getObjValAs? String "model").toOption.getD ""
  expect "session_ctl hands out a 32-hex-digit model token on a miss"
    (token.length == 32 && token.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) && (first.getObjValAs? String "cache").toOption == some "miss")
  let second ← ctlCall 401 shop s!",\"model\":\"{token}\""
  let strip (j : Json) : String := match j with
    | .obj kv => (Json.mkObj (kv.toList.filter fun (k, _) => k != "model" && k != "cache")).compress | _ => j.compress
  expect "the same text with its token is a hit, and the answer is the same apart from model and cache"
    ((second.getObjValAs? String "cache").toOption == some "hit" && (second.getObjValAs? String "model").toOption == some token && strip second == strip first)
  let other ← ctlCall 402 (shop.replace "SoldOut" "Gone") s!",\"model\":\"{token}\""
  expect "a token used with another text is a miss with a new token"
    ((other.getObjValAs? String "cache").toOption == some "miss" && (other.getObjValAs? String "model").toOption != some token)
  LeanFM.ModelCache.clear
  LeanFM.ModelCache.capacity.set 2
  let t1 := (((← ctlCall 403 shop "").getObjValAs? String "model").toOption.getD "")
  let _ ← ctlCall 404 (shop.replace "Quote" "Offer") ""
  let _ ← ctlCall 405 (shop.replace "Order" "Ask") ""
  let again ← ctlCall 406 shop s!",\"model\":\"{t1}\""
  expect "the cache holds at most its size and drops the least recently used"
    ((← LeanFM.ModelCache.size) == 2 && (again.getObjValAs? String "cache").toOption == some "miss")
  LeanFM.ModelCache.capacity.set LeanFM.ModelCache.defaultCapacity
  -- per-call limits (selfhost.mcp.limits): listed on every tool, reported when changed, capped, one call only
  let listed ← dispatch "{\"jsonrpc\":\"2.0\",\"id\":300,\"method\":\"tools/list\"}"
  let listedTools := match (Json.parse listed.body).toOption.map (fun j => (j.getObjValD "result").getObjValD "tools") with
    | some (.arr a) => a.toList | _ => []
  expect "MCP every tool LeanFM's checks run in lists the limits argument"
    (!listedTools.isEmpty && listedTools.all fun t =>
      let n := (t.getObjValAs? String "name").toOption.getD ""
      n == "server_logs" || n == "project_view" || n == "server_info" || n == "introduction" || n == "setup_script" || n == "openspec_check" || n == "kiro_check" || n == "project_init" || n == "kiro_diagram" || n == "openspec_diagram" || (((t.getObjValD "inputSchema").getObjValD "properties").getObjVal? "limits").isOk)
  expect "MCP the instructions say how to raise a limit and list the limits" (LeanFM.MCP.instructions.contains "\"limits\": {\"states\": 100000}" && LeanFM.MCP.instructions.contains "datasetEvents 1000000")
  expect "MCP tools/list stays under the client's result limit" (listed.body.length < 100000)
  let imagesLean := (Json.str "protocol Images (Browser, Server) {\n  g: GetImage from Browser to Server;\n  choice {\n    Image from Server to Browser cause g;\n  } or {\n    NotFound from Server to Browser cause g;\n  }\n}").compress
  let callWith (id : Nat) (extra : String) : IO LeanFM.MCP.Response :=
    dispatch s!"\{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"tools/call\",\"params\":\{\"name\":\"session_ctl\",\"arguments\":\{\"lean\":{imagesLean},\"formula\":\{\"AF\":\"stop\"}{extra}}}}"
  let raised ← callWith 301 ",\"limits\":{\"states\":40000}"
  expect "MCP an answer under a raised limit carries limitsApplied and a warning line"
    (raised.body.contains "\"limitsApplied\"" && raised.body.contains "limits changed for this call: states 40000 (default 20000)" && raised.body.contains "\"verdict\":\"proved\"")
  let plain ← callWith 302 ""
  expect "MCP one call's limits do not reach the next call" (!plain.body.contains "limitsApplied" && plain.body.contains "\"verdict\":\"proved\"")
  let lowered ← callWith 303 ",\"limits\":{\"states\":2}"
  expect "MCP a limit an answer runs into is named with the argument that raises it"
    (lowered.body.contains "the states limit (2)" && lowered.body.contains "\"isError\":true")
  let unknown ← callWith 304 ",\"limits\":{\"stats\":5}"
  expect "MCP an unknown limit is refused naming the limits" (unknown.body.contains "unknown limit stats" && unknown.body.contains "\"isError\":true")
  let factor ← LeanFM.CallLimits.ceilingFactor.get
  LeanFM.CallLimits.ceilingFactor.set 2
  let capped ← callWith 305 ",\"limits\":{\"states\":999999999}"
  LeanFM.CallLimits.ceilingFactor.set factor
  expect "MCP a request past the operator's ceiling is capped and says so"
    (capped.body.contains "\"applied\":40000" && capped.body.contains "capped at the operator's ceiling")
  -- a signal requirement answered by a reduce program over a log (selfhost.requirements.signal-reduced)
  let some lean := (← LeanFM.ProjectView.projects)[0]? | throw (IO.userError "no LeanFM project")
  let reducedOk ← LeanFM.ProjectView.readReduced lean "book/examples/usl-fitted.reduce" "book/examples/leanfm-load-run.jsonl"
  expect "MCP a reduced entry runs its program over its log and gives its samples"
    (match reducedOk with
     | (Except.ok ("samples", .arr a), origin) => a.size == 48 && origin.startsWith "48 samples from book/examples/usl-fitted.reduce"
     | _ => false)
  for (prog, log, why) in [("/etc/passwd", "book/examples/leanfm-load-run.jsonl", "relative paths inside the project root"),
                           ("book/examples/usl-fitted.reduce", "../outside.jsonl", "relative paths inside the project root"),
                           ("book/examples/no-such.reduce", "book/examples/leanfm-load-run.jsonl", "no program"),
                           ("book/examples/usl.reduce", "book/examples/leanfm-load-run.jsonl", "not a list of samples"),
                           ("book/examples", "book/examples/leanfm-load-run.jsonl", "is a directory"),
                           ("book/examples/usl-fitted.reduce", "book/examples/no-such.jsonl", "no such log")] do
    let (r, _) ← LeanFM.ProjectView.readReduced lean prog log
    expect s!"MCP a reduced entry is refused for {prog} over {log}"
      (match r with | Except.error e => e.startsWith s!"reduced {prog} over {log}: " && (e.splitOn why).length > 1 | .ok _ => false)
  -- a log refused for a reduced entry names that entry, never a conform entry
  let (missingLog, _) ← LeanFM.ProjectView.readReduced lean "book/examples/usl-fitted.reduce" "book/examples/no-such.jsonl"
  expect "MCP a reduced entry's missing log is named without a conform prefix"
    (match missingLog with | Except.error e => (e.splitOn "conform").length == 1 | _ => false)
