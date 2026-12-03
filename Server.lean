-- not the LeanFM root, which also imports every test module (LeanFM/Library.lean)
import LeanFM.Library
import LeanFM.CallLimitsHost
import LeanFM.MCPHost
import LeanFM.HttpRequest
import LeanFM.KeepAlive
import Std.Async.TCP
import Std.Async.Timer

open Std
open Std.Net

namespace LeanFM.Server

abbrev TcpServer := Std.Async.TCP.Socket.Server
abbrev TcpClient := Std.Async.TCP.Socket.Client

def bindAddr (port : UInt16) : SocketAddress :=
  SocketAddress.v4
    { addr := IPv4Addr.ofParts 127 0 0 1
    , port
    }

def configuredPort : IO UInt16 := do
  let raw := (← IO.getEnv "LEANFM_PORT").getD "8080"
  match raw.toNat? with
  | some port =>
      -- 0: a port the system picks, named in the Listening line (selfhost.server.any-port)
      if port ≤ 65535 then pure (UInt16.ofNat port)
      else throw <| IO.userError "LEANFM_PORT must be between 0 and 65535"
  | none => throw <| IO.userError "LEANFM_PORT must be a decimal port number"

def requestPath (request : String) : String :=
  match request.splitOn "\r\n" with
  | firstLine :: _ =>
      match firstLine.splitOn " " with
      | _method :: path :: _ =>
          match path.splitOn "?" with
          | clean :: _ => clean
          | _ => path
      | _ => "/"
  | _ => "/"

def requestMethod (request : String) : String :=
  match request.splitOn "\r\n" with
  | firstLine :: _ =>
      match firstLine.splitOn " " with
      | method :: _ => method
      | _ => "GET"
  | _ => "GET"

def requestBody (request : String) : String :=
  match request.splitOn "\r\n\r\n" with
  | _headers :: body :: _ => body
  | _ => ""

structure Response where
  status : Nat
  contentType : String
  body : ByteArray
  headers : List String := []

def response (status : Nat) (contentType body : String) (headers : List String := []) : Response :=
  { status, contentType, body := body.toUTF8, headers }

def byteResponse (status : Nat) (contentType : String) (body : ByteArray) (headers : List String := []) : Response :=
  { status, contentType, body, headers }

def jsonEscape (s : String) : String :=
  String.join <| s.toList.map fun c =>
    if c == '"' then "\\\""
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c == '\r' then "\\r"
    else if c == '\t' then "\\t"
    else c.toString

def requestTarget (request : String) : String :=
  match request.splitOn "\r\n" with
  | firstLine :: _ =>
      match firstLine.splitOn " " with
      | _method :: target :: _ => target
      | _ => "/"
  | _ => "/"

def responseBody (path : String) (request : String) : IO Response := do
  match path with
  | "/renders/" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "all")
  | "/metrics" => do
      let checks ← LeanFM.CheckMetrics.checkStats.get
      pure <| response 200 "text/plain; version=0.0.4; charset=utf-8" ((LeanFM.prometheusMetrics LeanFM.LLMGenerated.RenderSpec.worker) ++ "\n" ++ checks.render)
  | "/openapi.yaml" => pure <| response 200 "application/yaml; charset=utf-8" (LeanFM.openApiYaml LeanFM.LLMGenerated.RenderSpec.worker)
  | "/report" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.textReport
  | "/tools/scenarios" => pure <| response 200 "application/json; charset=utf-8" LeanFM.scenarioCatalogJson
  | "/tools/protocol-sketches" => pure <| response 200 "application/json; charset=utf-8" LeanFM.protocolSketchCatalogJson
  | "/tools/conversations" => pure <| response 200 "application/json; charset=utf-8" LeanFM.conversationCatalogJson
  | "/tools/leanfm-language/reference" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.leanFMLanguageReference
  | "/tools/leanfm-language/requirements-reference" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.leanFMRequirementsReference
  | "/tools/leanfm-language/implementation-reference" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.leanFMImplementationReference
  | "/tools/static-assets/validate" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.StaticAssets.validationReport
  | "/tools/generated-requirements/prompt" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.generatedRequirementSystemPrompt
  | "/tools/llm-generated/requirements/prompt" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.generatedRequirementSystemPrompt
  | "/tools/requirements/interrogation" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.requirementsInterrogationChecklist
  | "/tools/code-generation/prompt" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.codeGenerationSystemPrompt
  | "/tools/generated-requirements/validate" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.LLMGenerated.Requirements.validationReport
  | "/tools/llm-generated/requirements/validate" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.LLMGenerated.Requirements.validationReport
  | "/tools/llm-generated/implementation/validate" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.LLMGenerated.Implementation.validationReport
  | "/tools/generated-artifacts/validate" => pure <| response 200 "text/plain; charset=utf-8" (LeanFM.LLMGenerated.Requirements.validationReport ++ LeanFM.LLMGenerated.Implementation.validationReport)
  | "/tools/aggregate-graph/validate" => pure <| response 200 "text/plain; charset=utf-8" (LeanFM.aggregateGraphDataValidationReport LeanFM.LLMGenerated.RenderSpec.worker)
  | "/tools/logs" => do
      match LeanFM.HttpRequest.headerValue? request "Range" with
      | some range =>
          let (status, contentType, headers, body) ← LeanFM.ServerLogs.rangeAnswer (requestTarget request) range
          pure <| response status contentType body (headers ++ ["Cache-Control: no-store"])
      | none =>
          let (status, contentType, body) ← LeanFM.ServerLogs.httpAnswer (requestTarget request)
          pure <| response status contentType body ["Accept-Ranges: lines", "Cache-Control: no-store"]
  | "/health" => pure <| response 200 "text/plain; charset=utf-8" "ok\n"
  | _ => pure <| response 404 "text/plain; charset=utf-8" "not found\n"

/-- What leanfm-server serves (clause selfhost.server.mcp-only): its MCP endpoint and the views an MCP
client opens. LeanFM has no chat UI of its own; the conversation happens in the agent. -/
def served (path : String) : Bool :=
  ["/mcp", "/view", "/view/", "/view/app", "/view/protocol", "/health", "/metrics", "/renders/", "/openapi.yaml", "/report"].contains path ||
    path.startsWith "/tools/"

def notServedBody : String :=
  "{\"error\":\"This server serves MCP at /mcp and the views an MCP client opens.\"}\n"

/-- The admission settings, read once at startup: the port and LEANFM_PUBLIC_ORIGIN. -/
structure Admission where
  port : String := "8080"
  publicOrigin : String := ""
  /-- LEANFM_VIEW_DIR, checked at startup: the views' HTML read from here on each request -/
  viewDir : Option System.FilePath := none
  deriving Inhabited

initialize admission : IO.Ref Admission ← IO.mkRef {}

/-- LEANFM_PUBLIC_ORIGIN: empty when unset, else a scheme, host and optional port, nothing more. -/
def configuredPublicOrigin : IO String := do
  let raw := ((← IO.getEnv "LEANFM_PUBLIC_ORIGIN").getD "").trimAscii.toString
  if raw.isEmpty then return ""
  let ok := (raw.startsWith "http://" || raw.startsWith "https://") &&
    ((raw.splitOn "://").getD 1 "").length > 0 && !((raw.splitOn "://").getD 1 "").contains '/'
  if ok then return raw
  throw <| IO.userError "LEANFM_PUBLIC_ORIGIN must be a scheme and host, like https://fm.example.com, with no path"

/-- LEANFM_VIEW_DIR (selfhost.mcp.session.standalone): none when unset or empty, else an existing
directory inside the checkout (the working directory), resolved once; anything else stops startup. -/
def configuredViewDir : IO (Option System.FilePath) := do
  let raw := ((← IO.getEnv "LEANFM_VIEW_DIR").getD "").trimAscii.toString
  if raw.isEmpty then return none
  let bad := IO.userError s!"LEANFM_VIEW_DIR must name an existing directory inside the checkout, not {raw}"
  let dir ← try IO.FS.realPath raw catch _ => throw bad
  let root ← IO.FS.realPath "."
  unless (← dir.isDir) && (dir == root || dir.toString.startsWith (root.toString ++ "/")) do throw bad
  return some dir

/-- A view's HTML: read from LEANFM_VIEW_DIR on each request when it is set, else the compiled copy. -/
def viewHtml (dir : Option System.FilePath) (name compiled : String) : IO (Except String String) := do
  match dir with
  | none => return .ok compiled
  | some d => try return .ok (← IO.FS.readFile (d / name)) catch _ => return .error name

/-- A view's page with its policy, or 500 naming a file LEANFM_VIEW_DIR does not hold. -/
def viewResponse (dir : Option System.FilePath) (name compiled policy : String) : IO Response := do
  let r ← viewHtml dir name compiled
  let headers := ["Content-Security-Policy: " ++ policy, "Cache-Control: no-store", "X-Content-Type-Options: nosniff"]
  match r with
  | .ok html => pure (response 200 "text/html; charset=utf-8" html headers)
  | .error n => pure <| response 500 "application/json; charset=utf-8" ("{\"error\":\"LEANFM_VIEW_DIR has no readable " ++ n ++ "\"}\n")

def responseForRequest (request : String) : IO Response := do
  let path := requestPath request
  let method := requestMethod request
  if !served path then
    return response 404 "application/json; charset=utf-8" notServedBody
  let a ← admission.get
  if path != "/health" && !LeanFM.HttpRequest.admitted a.port a.publicOrigin method request then
    return response 403 "application/json; charset=utf-8" "{\"error\":\"The request Host or Origin is not admitted.\"}\n"
  -- the views: compiled, or read from LEANFM_VIEW_DIR when developing one (make serve-dev)
  let view := viewResponse a.viewDir
  if method == "GET" && (path == "/view" || path == "/view/") then
    view "SessionHost.html" LeanFM.MCP.sessionHostHtml LeanFM.MCP.sessionHostPolicy
  else if method == "GET" && path == "/view/app" then
    view "SessionView.html" LeanFM.MCP.sessionViewHtml LeanFM.MCP.sessionAppPolicy
  else if method == "GET" && path == "/view/protocol" then
    view "ProtocolView.html" LeanFM.MCP.protocolViewHtml LeanFM.MCP.sessionAppPolicy
  else if path == "/mcp" then
    if method == "POST" then
      let mcpResponse ← LeanFM.MCP.dispatchWith (requestBody request) (LeanFM.HttpRequest.headerValue? request LeanFM.CallLimits.headerName)
      pure <| response mcpResponse.status "application/json; charset=utf-8" mcpResponse.body
        ["MCP-Protocol-Version: " ++ LeanFM.MCP.protocolVersion]
    else
      pure <| response 405 "application/json; charset=utf-8"
        "{\"error\":\"MCP uses POST with a JSON-RPC body\"}\n"
        ["Allow: POST", "MCP-Protocol-Version: " ++ LeanFM.MCP.protocolVersion]
  else if method == "GET" then
    responseBody path request
  else
    pure <| response 405 "application/json; charset=utf-8" "{\"error\":\"Only GET is served here\"}\n" ["Allow: GET"]

def statusText : Nat -> String
  | 200 => "OK"
  | 206 => "Partial Content"
  | 201 => "Created"
  | 202 => "Accepted"
  | 400 => "Bad Request"
  | 303 => "See Other"
  | 403 => "Forbidden"
  | 401 => "Unauthorized"
  | 404 => "Not Found"
  | 409 => "Conflict"
  | 413 => "Content Too Large"
  | 415 => "Unsupported Media Type"
  | 416 => "Range Not Satisfiable"
  | 422 => "Unprocessable Content"
  | 405 => "Method Not Allowed"
  | 408 => "Request Timeout"
  | 417 => "Expectation Failed"
  | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error"
  | 502 => "Bad Gateway"
  | 503 => "Service Unavailable"
  | _ => "OK"

def httpHeader (status : Nat) (contentType : String) (body : ByteArray) (extraHeaders : List String := []) (keepAlive : Bool := false) : String :=
  "HTTP/1.1 " ++ toString status ++ " " ++ statusText status ++ "\r\n" ++
  "Content-Type: " ++ contentType ++ "\r\n" ++
  "Content-Length: " ++ toString body.size ++ "\r\n" ++
  "Cache-Control: no-store\r\n" ++
  "X-Content-Type-Options: nosniff\r\n" ++
  (String.join (extraHeaders.map fun h => h ++ "\r\n")) ++
  -- whether this connection stays open after this answer (selfhost.mcp.keepalive)
  (if keepAlive then "Connection: keep-alive\r\n\r\n" else "Connection: close\r\n\r\n")

/-- One request from the bytes already received and the connection, with the bytes after its frame
(they begin the next request); `none` when the connection closed or stayed idle past `idleMs` before
a request began (selfhost.mcp.keepalive). A request that has begun has 15 seconds to complete. -/
def readRequest (client : TcpClient) (pending : ByteArray) (idleMs : Nat) :
    IO (Except LeanFM.HttpRequest.FrameError (Option (String × ByteArray))) := do
  let mut bytes := pending
  let mut deadline := (← IO.monoMsNow) + (if pending.isEmpty then idleMs else 15000)
  let factor ← LeanFM.CallLimits.ceilingFactor.get
  repeat
    match LeanFM.HttpRequest.frameLength? bytes (fun h => LeanFM.CallLimits.requestCap h LeanFM.HttpRequest.maxBodyBytes factor) with
    | .error failure => return .error failure
    | .ok (some expected) =>
        if bytes.size ≥ expected then
          return match String.fromUTF8? (bytes.extract 0 expected) with
            | some text => .ok (some (text, bytes.extract expected bytes.size))
            | none => .error (400, "HTTP request is not valid UTF-8.")
    | .ok none => pure ()
    let now ← IO.monoMsNow
    if now >= deadline then
      return if bytes.isEmpty then .ok none else .error (408, "HTTP request did not complete within 15 seconds.")
    let received ← (do
      let timer ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat (deadline - now))
      Std.Async.Selectable.one #[
        .case (client.recvSelector 65536) (fun chunk => pure (some chunk)),
        .case timer (fun _ => pure none)]).block
    match received with
    | none => return if bytes.isEmpty then .ok none else .error (408, "HTTP request did not complete within 15 seconds.")
    | some none => return if bytes.isEmpty then .ok none else .error (400, "HTTP request ended before its complete frame arrived.")
    | some (some chunk) =>
        if chunk.isEmpty then
          return if bytes.isEmpty then .ok none else .error (400, "HTTP request ended before its complete frame arrived.")
        if bytes.isEmpty then deadline := (← IO.monoMsNow) + 15000
        bytes := bytes ++ chunk
  return .error (400, "Incomplete HTTP request.")

/-- Serve requests on one connection until it should close (selfhost.mcp.keepalive). -/
partial def handleClient (client : TcpClient) (pending : ByteArray := .empty) (served : Nat := 0) : IO Unit := do
  let ka ← LeanFM.KeepAlive.settings.get
  let request ← match ← readRequest client pending (ka.idleSeconds * 1000) with
    | .ok (some r) => pure r
    | .ok none => return
    | .error (status, detail) =>
        let res := response status "application/json; charset=utf-8"
          ("{\"error\":\"" ++ jsonEscape detail ++ "\",\"code\":\"leanfm_http_frame_invalid\"}\n")
        (client.sendAll #[(httpHeader res.status res.contentType res.body res.headers).toUTF8, res.body]).block
        return
  let (request, rest) := request
  let requestId := (LeanFM.HttpRequest.headerValue? request "X-LeanFM-Request-ID").getD "unassigned"
  let res ← try
      responseForRequest request
    catch err =>
      IO.eprintln s!"request_id={requestId} unhandled request failure: {err}"
      pure <| response 500 "application/json; charset=utf-8"
        ("{\"error\":\"Internal server error\",\"request_id\":\"" ++ jsonEscape requestId ++
          "\",\"detail\":\"" ++ jsonEscape (toString err) ++ "\"}\n")
  let res := { res with headers := ("X-LeanFM-Request-ID: " ++ requestId) :: res.headers }
  let asksClose := ((LeanFM.HttpRequest.headerValue? request "Connection").map
    (fun v => LeanFM.KeepAlive.wantsClose [("Connection", v)])).getD false
  let keep := !asksClose && served + 1 < ka.requests
  (client.sendAll #[(httpHeader res.status res.contentType res.body res.headers keep).toUTF8, res.body]).block
  if keep then handleClient client rest (served + 1)

partial def serveLoop (server : TcpServer) : IO Unit := do
  let client ← (server.accept).block
  let _ ← IO.asTask (do
    if ← LeanFM.KeepAlive.tryOpen then
      try handleClient client
      catch err => IO.eprintln s!"request failed: {err}"
      LeanFM.KeepAlive.close
    else
      let body := "{\"error\":\"too many open connections\"}\n".toUTF8
      try (client.sendAll #[(httpHeader 503 "application/json; charset=utf-8" body).toUTF8, body]).block
      catch _ => pure ()) Task.Priority.dedicated
  serveLoop server

def main (args : List String) : IO UInt32 := do
  -- first: how long launch took to reach main (selfhost.env.launch)
  LeanFM.Launch.read
  -- projects outside the checkout (selfhost.project.external): --project DIR, nothing else
  let startDir ← IO.currentDir
  let projects ← match LeanFM.ProjectRoots.split args with
    | .ok (ps, []) => pure (ps.map (LeanFM.ProjectRoots.absolute startDir))
    | .ok (_, other :: _) => IO.eprintln s!"unknown argument {other}\nusage: leanfm-server [--project DIR]..."; return 2
    | .error why => IO.eprintln s!"{why}\nusage: leanfm-server [--project DIR]..."; return 2
  -- the startup as event lines on standard output (selfhost.session.event-log)
  let launch ← LeanFM.Launch.emitStart (← IO.getStdout) "leanfm-server"
  LeanFM.EventLog.sink.set (some (← IO.getStdout))
  let asked ← configuredPort
  let publicOrigin ← configuredPublicOrigin
  let viewDir ← configuredViewDir
  -- checked before serving, so a bad value stops the server now (selfhost.env.startup)
  LeanFM.CallLimits.configureFromEnv
  LeanFM.Reduce.configureFromEnv
  LeanFM.ModelCache.configureFromEnv
  LeanFM.KeepAlive.configureFromEnv
  try LeanFM.ProjectRoots.configure projects catch e =>
    IO.eprintln s!"leanfm-server: {e}"
    return 2
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (bindAddr asked)
  server.listen 128
  -- the port bound, which is the one asked for unless that was 0 (selfhost.server.any-port)
  let port : Nat := match ← server.getSockName with
    | .v4 a => a.port.toNat
    | .v6 a => a.port.toNat
  -- read once, before serving (selfhost.server.mcp-only, selfhost.env.startup)
  admission.set { port := toString port, publicOrigin, viewDir }
  -- bound to 127.0.0.1 only: logs are the local user's own (GET /tools/logs, MCP server_logs)
  LeanFM.ServerLogs.enable
  LeanFM.ServerInfo.capture
  IO.println s!"LeanFM server listening on http://127.0.0.1:{port}{← LeanFM.Launch.note}"
  LeanFM.Launch.emitListening (← IO.getStdout) "leanfm-server" launch port
  (← IO.getStdout).flush
  -- the view's first look at a specification as quick as its second (selfhost.requirements.tree):
  -- fill the kept verdicts in the background, never delaying a request
  let _ ← IO.asTask (do LeanFM.ProjectView.warmVerdicts; LeanFM.MCP.warmSuggestions) Task.Priority.dedicated
  serveLoop server
  return 0

end LeanFM.Server

def main (args : List String) : IO UInt32 :=
  LeanFM.Server.main args
