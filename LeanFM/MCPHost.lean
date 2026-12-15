import Lean
import LeanFM.CallLimitsHost
import LeanFM.MCP

/-! MCP over standard input and output (clauses selfhost.mcp.stdio and selfhost.mcp.through).

Everything here is a function of one line, so it is tested without a process
(LeanFM/MCPTests.lean). `McpServer.lean` is the executable that reads the lines. It links
LeanFM.MCP and not the full service (Server.lean), so no view, render or tools page is reached
through it. -/

namespace LeanFM.MCPHost
open Lean

def maxBodyBytes : Nat := 262144
/-- The Claude directory's 25,000-token limit on a tool result, at about four characters a token. -/
def resultCharLimit : Nat := 100000
/-- Path steps kept when a reply is still too large after dropping per-step knowledge. -/
def keptPathSteps : Nat := 64

/-! ## Reply compaction -/

private def mapPath (reply : Json) (f : Array Json → Array Json) (note : String) : Json :=
  let result := reply.getObjValD "result"
  let sc := result.getObjValD "structuredContent"
  match (sc.getObjValD "evidence").getObjValD "path" |>.getArr? with
  | .ok path =>
    let ev := (sc.getObjValD "evidence").setObjVal! "path" (Json.arr (f path))
    let prior := (sc.getObjValAs? String "note").toOption.getD ""
    let sc := (sc.setObjVal! "evidence" ev).setObjVal! "note" (if prior.isEmpty then note else prior ++ "; " ++ note)
    reply.setObjVal! "result" (result.setObjVal! "structuredContent" sc)
  | .error _ => reply

def dropHolds (reply : Json) : Json :=
  mapPath reply (·.map (fun step => match step with
    | .obj kvs => Json.obj (kvs.erase "holds")
    | other => other))
    "per-step knowledge omitted to fit the 25,000-token result limit"

def keepLastSteps (reply : Json) : Json :=
  mapPath reply (fun path => path.extract (path.size - min path.size keptPathSteps) path.size)
    s!"only the last {keptPathSteps} path steps are included to fit the 25,000-token result limit"

/-- A resources/read reply (its result carries contents): the views' HTML, the book and the
references. The 25,000-token limit is on tool results, so these are never compacted; replacing the
session view's HTML with an error left the host with no view at all ("Unable to reach leanfm"). -/
def isResourceReply (reply : Json) : Bool :=
  match (reply.getObjValD "result").getObjVal? "contents" with
  | .ok _ => true
  | .error _ => false

/-- Keep a tool result within `limit` characters: drop per-step knowledge, then early path steps,
and otherwise replace it with an error that names the limit. Resource reads pass unchanged. -/
def compactReply (body : String) (limit : Nat := resultCharLimit) : String :=
  if body.length ≤ limit then body else
  match Json.parse body with
  | .error _ => body
  | .ok reply =>
    if isResourceReply reply then body else
    let a := (dropHolds reply).compress
    if a.length ≤ limit then a else
    let b := (keepLastSteps (dropHolds reply)).compress
    if b.length ≤ limit then b else
    (Json.mkObj [("jsonrpc", "2.0"), ("id", reply.getObjValD "id"),
      ("error", Json.mkObj [("code", (-32000 : Int)),
        ("message", Json.str s!"the result exceeds the {limit}-character (25,000-token) limit; ask a narrower question")])]).compress

/-! ## Standard input and output (clause selfhost.mcp.stdio)

A client that starts LeanFM as a child process (Claude Desktop's configuration file, Claude Code,
an editor) speaks MCP as one JSON-RPC message per line on standard input, and reads one per line on
standard output. Standard output carries nothing else: the banner and any error go to standard
error. The messages go to `LeanFM.MCP.dispatchJson`, the dispatcher leanfm-server's /mcp uses, with
the same result compaction. -/

/-- What one line read asks for: nothing (a blank line, a notification, a response the client
sends), an error answer (over `maxBodyBytes`, or not JSON), or dispatch with or without an answer. -/
inductive LineKind where
  | silent
  | tooLarge
  | notJson (err : String)
  | dispatch (message : Json) (answered : Bool)

def lineKind (line : String) : LineKind :=
  let line := line.trimAsciiEnd.toString
  if line.isEmpty then .silent else
  if line.utf8ByteSize > maxBodyBytes then .tooLarge else
  match Json.parse line with
  | .error err => .notJson err
  | .ok message =>
    match message with
    | .obj kvs =>
      -- a response from the client (to a request the server never makes) needs no answer
      if !kvs.contains "method" && (kvs.contains "result" || kvs.contains "error") then .silent
      else .dispatch message (kvs.contains "id")
    | _ => .dispatch message true

/-- Whether `stdioReply` writes a line for this line (selfhost.mcp.through): the relay waits for a
child's answer exactly when this holds, so it never waits for one that will not come. -/
def stdioAnswers (line : String) : Bool :=
  match lineKind line with
  | .silent => false
  | .dispatch _ answered => answered
  | _ => true

/-- The line to write for one line read, or none: nothing for a blank line, a notification or a
response the client sends; a JSON-RPC error for a line that is not JSON or is over `maxBodyBytes`.
The reply is compact JSON, which has no raw newline, so it is exactly one line. -/
def stdioReply (line : String) : IO (Option String) := do
  match lineKind line with
  | .silent => return none
  | .tooLarge => return some (LeanFM.MCP.rpcError Json.null (-32600) s!"the message exceeds the {maxBodyBytes}-byte limit").body
  | .notJson err => return some (LeanFM.MCP.rpcError Json.null (-32700) err).body
  | .dispatch message answered =>
    let reply ← LeanFM.MCP.dispatchJson message
    if !answered then return none
    return some (if reply.status == 200 then compactReply reply.body else reply.body)

end LeanFM.MCPHost
