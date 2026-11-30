-- not the LeanFM root, which also imports every test module (LeanFM/Library.lean)
import LeanFM.Library
import LeanFM.CallLimitsHost
import LeanFM.MCPHost
import LeanFM.ChatServer
import LeanFM.ChatUI.HttpRequest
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
      if port > 0 && port ≤ 65535 then pure (UInt16.ofNat port)
      else throw <| IO.userError "LEANFM_PORT must be between 1 and 65535"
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

def sessionChars : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_".toList

def isSessionChar (c : Char) : Bool :=
  sessionChars.contains c

def sanitizeSessionId (s : String) : String :=
  String.ofList ((s.toList.filter isSessionChar).take 48)

partial def takeSessionPrefixLoop (cs acc : List Char) : String :=
  match cs with
  | [] => String.ofList acc.reverse
  | c :: rest =>
      if isSessionChar c then
        takeSessionPrefixLoop rest (c :: acc)
      else
        String.ofList acc.reverse

def takeSessionPrefix (s : String) : String :=
  takeSessionPrefixLoop s.toList []

def sessionId? (request : String) : Option String :=
  match request.splitOn "leanfm_session=" with
  | _ :: rest :: _ =>
      let sid := sanitizeSessionId (takeSessionPrefix rest)
      if sid.length == 0 then none else some sid
  | _ => none

def hasSession (request : String) : Bool :=
  (sessionId? request).isSome

def sessionsRoot : String :=
  "/tmp/leanfm-sessions"

def sessionWorkspaceString (sessionId : String) : String :=
  sessionsRoot ++ "/" ++ sessionId

def sessionGeneratedLeanString (sessionId : String) : String :=
  sessionWorkspaceString sessionId ++ "/Requirements.lean"

def sessionGeneratedProtoString (sessionId : String) : String :=
  sessionWorkspaceString sessionId ++ "/Requirements.proto"

def sessionGeneratedImplementationString (sessionId : String) : String :=
  sessionWorkspaceString sessionId ++ "/Implementation.lean"

def sessionWorkspace (sessionId : String) : System.FilePath :=
  System.FilePath.mk (sessionWorkspaceString sessionId)

def sessionGeneratedLeanPath (sessionId : String) : System.FilePath :=
  System.FilePath.mk (sessionGeneratedLeanString sessionId)

def sessionGeneratedProtoPath (sessionId : String) : System.FilePath :=
  System.FilePath.mk (sessionGeneratedProtoString sessionId)

def sessionGeneratedImplementationPath (sessionId : String) : System.FilePath :=
  System.FilePath.mk (sessionGeneratedImplementationString sessionId)

def ensureSessionWorkspace (sessionId : String) : IO Unit :=
  IO.FS.createDirAll (sessionWorkspace sessionId)

def newSessionId : IO String := do
  let a ← IO.rand 100000000 999999999
  let b ← IO.rand 100000000 999999999
  pure ("s" ++ toString a ++ "-" ++ toString b)

def loginPage : String :=
  "<!doctype html><html><head><meta charset=\"utf-8\"><title>LeanFM Login</title>" ++
  "<meta name=\"color-scheme\" content=\"dark only\">" ++
  "<style>html,body{background:#111;color:#f8f8f8;color-scheme:dark only}body{font-family:system-ui,sans-serif;margin:2rem}form{max-width:360px;border:1px solid #444;background:#090909;padding:1rem}input,button{box-sizing:border-box;width:100%;margin:.4rem 0;padding:.65rem;background:#000;color:#fff;border:1px solid #666}button{background:#1d4ed8;border-color:#93c5fd;font-weight:700}</style>" ++
  "</head><body><h1>LeanFM</h1><form method=\"post\" action=\"/login\"><label>Password <input name=\"password\" type=\"password\" autofocus></label><button type=\"submit\">Log in</button></form></body></html>"

structure Response where
  status : Nat
  contentType : String
  body : ByteArray
  headers : List String := []

def response (status : Nat) (contentType body : String) (headers : List String := []) : Response :=
  { status, contentType, body := body.toUTF8, headers }

def byteResponse (status : Nat) (contentType : String) (body : ByteArray) (headers : List String := []) : Response :=
  { status, contentType, body, headers }

def requestedByteRange (request : String) (size : Nat) : Except String (Option (Nat × Nat)) := do
  let some header := LeanFM.ChatUI.Store.headerValue? request "Range" | return none
  if !header.startsWith "bytes=" || header.contains "," || size == 0 then throw "invalid range"
  let spec := (header.drop 6).toString.trimAscii.toString
  match spec.splitOn "-" with
  | [startText, endText] =>
      if startText.isEmpty then
        let some suffix := endText.toNat? | throw "invalid suffix range"
        if suffix == 0 then throw "invalid suffix range"
        let length := min suffix size
        return some (size - length, size)
      else
        let some start := startText.toNat? | throw "invalid range start"
        if start ≥ size then throw "range starts beyond representation"
        let inclusiveEnd ← if endText.isEmpty then pure (size - 1) else
          match endText.toNat? with | some value => pure (min value (size - 1)) | none => throw "invalid range end"
        if inclusiveEnd < start then throw "range end precedes start"
        return some (start, inclusiveEnd + 1)
  | _ => throw "invalid range"

def rangedByteResponse (request contentType : String) (body : ByteArray) (headers : List String := []) : Response :=
  match requestedByteRange request body.size with
  | .ok none => byteResponse 200 contentType body ("Accept-Ranges: bytes" :: headers)
  | .ok (some (start, stop)) =>
      byteResponse 206 contentType (body.extract start stop)
        (("Content-Range: bytes " ++ toString start ++ "-" ++ toString (stop - 1) ++ "/" ++ toString body.size) ::
          "Accept-Ranges: bytes" :: headers)
  | .error _ =>
      byteResponse 416 "application/octet-stream" ByteArray.empty
        ["Content-Range: bytes */" ++ toString body.size, "Accept-Ranges: bytes"]

def jsonEscape (s : String) : String :=
  String.join <| s.toList.map fun c =>
    if c == '"' then "\\\""
    else if c == '\\' then "\\\\"
    else if c == '\n' then "\\n"
    else if c == '\r' then "\\r"
    else if c == '\t' then "\\t"
    else c.toString

partial def takeJsonStringLoop (cs : List Char) (acc : List Char) (escaped : Bool) : String :=
  match cs with
  | [] => String.ofList acc.reverse
  | c :: rest =>
      if escaped then
        let decoded :=
          if c == 'n' then '\n'
          else if c == 'r' then '\r'
          else if c == 't' then '\t'
          else c
        takeJsonStringLoop rest (decoded :: acc) false
      else if c == '\\' then
        takeJsonStringLoop rest acc true
      else if c == '"' then
        String.ofList acc.reverse
      else
        takeJsonStringLoop rest (c :: acc) false

def takeJsonString (s : String) : String :=
  takeJsonStringLoop s.toList [] false

def responseOutputText (json : String) : Option String :=
  match json.splitOn "\"output_text\":\"" with
  | _ :: rest :: _ => some (takeJsonString rest)
  | _ =>
      match json.splitOn "\"text\":\"" with
      | _ :: rest :: _ => some (takeJsonString rest)
      | _ =>
          match json.splitOn "\"content\":\"" with
          | _ :: rest :: _ => some (takeJsonString rest)
          | _ => none

def languageReferenceToolInstruction : String :=
  "Before generating or revising artifacts, use both HTTP tools GET /tools/leanfm-language/requirements-reference and GET /tools/leanfm-language/implementation-reference when available. Use the first for observable requirements and protobuf objects, and the second for implementation mappings; do not guess constructors from memory. Both references are included below as a fallback for this server-hosted chat.\n\n" ++
  LeanFM.leanFMLanguageReference ++ "\n\n"

def llmSystemPrompt : String := languageReferenceToolInstruction ++
  "You are LeanFM's requirements interviewer. Do not invent facts needed to calculate a requested property. Treat the conversation as an argument over which answers and artifacts are desired. Before fixing fields, plan every derived property with its originating prompt, precise question, required observations, event reducer, unit, visualization, and scenario/accounting boundary. Start with interaction diagrams, state machines, latency, throughput, outcomes, queues, concurrency, reliability, gross sales, refunds, net revenue, labor, materials, taxes, other costs, profit/loss, and waste units/cost/rate; explicitly mark inapplicable or indeterminate entries. Ask focused questions until scenario boundaries, event backpointers, actors and instances, bytes, clocks, work, observation windows, financial recognition rules, probabilities, distributions, outages, and tolerances make the requested results identifiable. Separate observed distributions from expected assumptions. Then emit durable Lean requirements, protobuf values, implementation choices, event reducers, desired outputs, and acceptance checks. Assume this conversation will be lost: the generated files must contain the complete current understanding. Every sufficiently identified (session, scenario) stream should yield its own interaction diagram and state machine plus planned line and pie/histogram derivatives. Every scalar, 2D rendering, diagram, and state machine must retain the prompt and question that justified it. Never call contribution margin profit after tax unless the tax and cost boundary supports that claim. To synthesize a similar scenario, characterize the source, generate a candidate, replay the same reducers, and require metric agreement within declared tolerances."

def openAIRequestJson (model prompt : String) : String :=
  "{\"model\":\"" ++ jsonEscape model ++
  "\",\"input\":[{\"role\":\"system\",\"content\":\"" ++ jsonEscape llmSystemPrompt ++
  "\"},{\"role\":\"user\",\"content\":\"" ++ jsonEscape prompt ++ "\"}]}"

def callLLM (prompt : String) : IO Response := do
  match (← IO.getEnv "OPENAI_API_KEY") with
  | none =>
      pure <| response 503 "text/plain; charset=utf-8" "OPENAI_API_KEY is not set; using deterministic LeanFM tools instead.\n"
  | some key =>
      let model ←
        match (← IO.getEnv "LEANFM_LLM_MODEL") with
        | some m => pure m
        | none => pure "gpt-5-mini"
      let payload := openAIRequestJson model prompt
      let out ← IO.Process.output {
        cmd := "curl"
        args := #[
          "-sS", "--max-time", "6", "https://api.openai.com/v1/responses",
          "-H", "Content-Type: application/json",
          "-H", "Authorization: Bearer " ++ key,
          "-d", payload
        ]
      }
      if out.exitCode == 0 then
        match responseOutputText out.stdout with
        | some text => pure <| response 200 "text/plain; charset=utf-8" text
        | none => pure <| response 502 "text/plain; charset=utf-8" ("LLM response did not include output_text; raw response follows.\n" ++ out.stdout)
      else
        pure <| response 502 "text/plain; charset=utf-8" ("LLM request failed.\n" ++ out.stderr)

def readTextOrElse (path : System.FilePath) (fallback : IO String) : IO String := do
  try
    IO.FS.readFile path
  catch _ =>
    fallback

def defaultGeneratedRequirementsLean : IO String :=
  readTextOrElse (System.FilePath.mk "LeanFM/LLMGenerated/Requirements.lean") (pure LeanFM.workerLeanFile)

def defaultGeneratedImplementationLean : IO String :=
  readTextOrElse (System.FilePath.mk "LeanFM/LLMGenerated/Implementation.lean")
    (pure "import LeanFM.LLMGenerated.Requirements\n\n-- Supply an ImplementationSpec here.\n")

def sessionRequiredResponse (request : String) : IO Response := do
  match sessionId? request with
  | some sessionId =>
      ensureSessionWorkspace sessionId
      pure <| response 200 "application/json; charset=utf-8"
        ("{\"session\":\"" ++ jsonEscape sessionId ++
          "\",\"workspace\":\"" ++ jsonEscape (sessionWorkspaceString sessionId) ++
          "\",\"files\":{\"requirementsLean\":\"/api/session/generated/requirements.lean\",\"requirementsProto\":\"/api/session/generated/requirements.proto\",\"implementationLean\":\"/api/session/generated/implementation.lean\"}}\n")
  | none =>
      pure <| response 401 "application/json; charset=utf-8" "{\"error\":\"missing session\"}\n"

def saveSessionArtifactResponse (sessionId path contentType body : String) : IO Response := do
  ensureSessionWorkspace sessionId
  IO.FS.writeFile (System.FilePath.mk path) body
  pure <| response 200 "application/json; charset=utf-8"
    ("{\"session\":\"" ++ jsonEscape sessionId ++
      "\",\"path\":\"" ++ jsonEscape path ++
      "\",\"contentType\":\"" ++ jsonEscape contentType ++
      "\",\"bytes\":" ++ toString body.toUTF8.size ++ "}\n")

def sessionGeneratedLeanResponse (request : String) : IO Response := do
  match sessionId? request with
  | none => pure <| response 401 "text/plain; charset=utf-8" "missing session\n"
  | some sessionId =>
      if requestMethod request == "POST" then
        saveSessionArtifactResponse sessionId (sessionGeneratedLeanString sessionId) "text/plain; charset=utf-8" (requestBody request)
      else
        ensureSessionWorkspace sessionId
        let body ← readTextOrElse (sessionGeneratedLeanPath sessionId) defaultGeneratedRequirementsLean
        pure <| response 200 "text/plain; charset=utf-8" body

def sessionGeneratedProtoResponse (request : String) : IO Response := do
  match sessionId? request with
  | none => pure <| response 401 "text/plain; charset=utf-8" "missing session\n"
  | some sessionId =>
      if requestMethod request == "POST" then
        saveSessionArtifactResponse sessionId (sessionGeneratedProtoString sessionId) "text/x-protobuf; charset=utf-8" (requestBody request)
      else
        ensureSessionWorkspace sessionId
        let body ← readTextOrElse (sessionGeneratedProtoPath sessionId) (pure LeanFM.LLMGenerated.Requirements.workerProtoFile)
        pure <| response 200 "text/x-protobuf; charset=utf-8" body

def sessionGeneratedImplementationResponse (request : String) : IO Response := do
  match sessionId? request with
  | none => pure <| response 401 "text/plain; charset=utf-8" "missing session\n"
  | some sessionId =>
      if requestMethod request == "POST" then
        saveSessionArtifactResponse sessionId (sessionGeneratedImplementationString sessionId) "text/plain; charset=utf-8" (requestBody request)
      else
        ensureSessionWorkspace sessionId
        let body ← readTextOrElse (sessionGeneratedImplementationPath sessionId) defaultGeneratedImplementationLean
        pure <| response 200 "text/plain; charset=utf-8" body

/-- The request target with its query string, e.g. /tools/logs?log=serve&lines=50. -/
def requestTarget (request : String) : String :=
  match request.splitOn "\r\n" with
  | firstLine :: _ =>
      match firstLine.splitOn " " with
      | _method :: target :: _ => target
      | _ => "/"
  | _ => "/"

def responseBody (path : String) (request : String) : IO Response := do
  if path.startsWith "/renders/" && path.endsWith ".svg" then
    let name := ((path.drop "/renders/".length).dropEnd ".svg".length).toString
    match (LeanFM.renderSvg LeanFM.LLMGenerated.RenderSpec.worker) name with
    | some body => pure <| response 200 "image/svg+xml; charset=utf-8" body
    | none => pure <| response 404 "text/plain; charset=utf-8" "unknown render\n"
  else match path with
  | "/" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.htmlPage LeanFM.LLMGenerated.RenderSpec.worker)
  | "/examples" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.examplesPage LeanFM.LLMGenerated.RenderSpec.worker)
  | "/diagrams/" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "all")
  | "/renders/" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "all")
  | "/renders/auth" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "auth")
  | "/renders/worker" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "worker")
  | "/renders/get_docs" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "get_docs")
  | "/renders/post_review" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "post_review")
  | "/renders/tasks" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "tasks")
  | "/renders/assembled" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.diagramRenderPage "assembled")
  | "/renders/theorems" => pure <| response 200 "text/html; charset=utf-8" (LeanFM.theoremRenderPage LeanFM.LLMGenerated.RenderSpec.worker)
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
  | "/api/session" => sessionRequiredResponse request
  | "/api/session/files" => sessionRequiredResponse request
  | "/api/session/generated/requirements.lean" => sessionGeneratedLeanResponse request
  | "/api/session/generated/requirements.proto" => sessionGeneratedProtoResponse request
  | "/api/session/generated/implementation.lean" => sessionGeneratedImplementationResponse request
  | "/generated/worker.proto" => pure <| response 200 "text/x-protobuf; charset=utf-8" LeanFM.LLMGenerated.Requirements.workerProtoFile
  | "/llm-generated/requirements.proto" => pure <| response 200 "text/x-protobuf; charset=utf-8" LeanFM.LLMGenerated.Requirements.workerProtoFile
  | "/llm-generated/implementation.lean" => defaultGeneratedImplementationLean >>= fun body => pure <| response 200 "text/plain; charset=utf-8" body
  | "/api/llm" => callLLM (requestBody request)
  | "/lean/auth.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.authLeanFile
  | "/lean/get_docs.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.getDocsLeanFile
  | "/lean/post_review.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.postReviewLeanFile
  | "/lean/worker.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.workerLeanFile
  | "/lean/assembled.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.assembledLeanFile
  | "/lean/logic.lean" => pure <| response 200 "text/plain; charset=utf-8" (include_str "book/logic.lean")
  | "/lean/sketch/kerberos.lean" => pure <| response 200 "text/plain; charset=utf-8" LeanFM.kerberosLeanSketch
  | "/docs/" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.docsIndex
  | "/docs/index.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.docsIndex
  | "/docs/auth.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.authDoc
  | "/docs/worker.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.workerDoc
  | "/docs/get_docs.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.getDocsDoc
  | "/docs/post_review.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.postReviewDoc
  | "/docs/assembled.md" => pure <| response 200 "text/markdown; charset=utf-8" LeanFM.assembledDoc
  | "/graph.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.groupedGraphDot
  | "/auth.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.authGraphDot
  | "/get_docs.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.getDocsGraphDot
  | "/post_review.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.postReviewGraphDot
  | "/tasks.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.taskGraphDot
  | "/assembled.dot" => pure <| response 200 "text/vnd.graphviz; charset=utf-8" LeanFM.assembledGraphDot
  | "/tools/logs" => do
      match LeanFM.ChatUI.Store.headerValue? request "Range" with
      | some range =>
          let (status, contentType, headers, body) ← LeanFM.ServerLogs.rangeAnswer (requestTarget request) range
          pure <| response status contentType body (headers ++ ["Cache-Control: no-store"])
      | none =>
          let (status, contentType, body) ← LeanFM.ServerLogs.httpAnswer (requestTarget request)
          pure <| response status contentType body ["Accept-Ranges: lines", "Cache-Control: no-store"]
  | "/health" => pure <| response 200 "text/plain; charset=utf-8" "ok\n"
  | _ => pure <| response 404 "text/plain; charset=utf-8" "not found\n"

def configuredPassword : IO String := do
  match (← IO.getEnv "LEANFM_PASSWORD") with
  | some password => pure password
  | none => pure "leanfm"

def redirectResponse (location : String) (headers : List String := []) : Response :=
  response 303 "text/plain; charset=utf-8" "see other\n" (("Location: " ++ location) :: headers)

def projectBookResponse? (path method request : String) : IO (Option Response) := do
  match LeanFM.ChatUI.Server.pathSegments path with
  | ["api", "projects", projectId, "book", file] =>
      if method != "GET" || (file != "main.pdf" && file != "main-dark.pdf") then return none
      let username := (← LeanFM.ChatUI.Server.sessionUser? request).getD ""
      do
          match ← LeanFM.ChatUI.Server.authorizedProjectRoot? username projectId with
          | none => return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Project not found.\"}\n")
          | some root =>
              let pdf := System.FilePath.mk (root ++ "/book/" ++ file)
              if !(← pdf.pathExists) then return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Book PDF has not been built.\"}\n")
              return some (rangedByteResponse request "application/pdf" (← IO.FS.readBinFile pdf)
                ["Content-Disposition: inline; filename=\"" ++ file ++ "\"", "Cache-Control: no-store"])
  | _ => return none

def projectImageResponse? (path method request : String) : IO (Option Response) := do
  match LeanFM.ChatUI.Server.pathSegments path with
  | "api" :: "projects" :: projectId :: "files" :: fileParts =>
      if method != "GET" then return none
      let username := (← LeanFM.ChatUI.Server.sessionUser? request).getD ""
      do
          match ← LeanFM.ChatUI.Server.authorizedProjectRoot? username projectId with
          | none => return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Project not found.\"}\n")
          | some root =>
              let relative := String.intercalate "/" (fileParts.map LeanFM.ChatUI.Store.urlDecode)
              if projectId == "leanfm-workspace" && (relative.startsWith "." || relative.startsWith "projects/" || relative.startsWith "data/") then
                return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Project image not found.\"}\n")
              let lower := relative.toLower
              let contentType? :=
                if lower.endsWith ".gif" then some "image/gif"
                else if lower.endsWith ".png" then some "image/png"
                else if lower.endsWith ".jpg" || lower.endsWith ".jpeg" then some "image/jpeg"
                else if lower.endsWith ".mp4" then some "video/mp4"
                else if lower.endsWith ".webm" then some "video/webm"
                else if lower.endsWith ".pdf" then some "application/pdf"
                else none
              let permittedRoot := relative.startsWith "spec/images/" || relative.startsWith "spec/media/" ||
                relative.startsWith "artifacts/" || relative.startsWith "renders/"
              if !permittedRoot then
                return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Project media not found.\"}\n")
              let some contentType := contentType? | return none
              let realRoot ← IO.FS.realPath (System.FilePath.mk root)
              match ← LeanFM.ChatUI.Server.resolveWorkspacePath realRoot.toString relative with
              | .error _ => return some (response 404 "application/json; charset=utf-8" "{\"error\":\"Project image not found.\"}\n")
              | .ok imagePath =>
                  let bytes ← IO.FS.readBinFile (System.FilePath.mk imagePath)
                  return some (rangedByteResponse request contentType bytes ["Content-Disposition: inline", "Cache-Control: no-store"])
  | _ => return none

/-- Whether the chat UI is served (clause selfhost.chatui.switch): LEANFM_CHATUI, read once at startup. -/
initialize chatUi : IO.Ref Bool ← IO.mkRef false

/-- What leanfm-server serves with the chat UI off: its MCP endpoint and the views a client opens. -/
def servedWithoutChatUi (path : String) : Bool :=
  ["/mcp", "/view", "/view/", "/view/app", "/health", "/metrics", "/renders/", "/openapi.yaml", "/report"].contains path ||
    path.startsWith "/tools/"

def chatUiOffBody : String :=
  "{\"error\":\"The chat UI is off: this server serves MCP at /mcp and the views an MCP client opens. Start it with LEANFM_CHATUI=1 to serve the chat UI.\"}\n"

def responseForRequest (request : String) : IO Response := do
  let path := requestPath request
  let method := requestMethod request
  if !(← chatUi.get) && !servedWithoutChatUi path then
    return response 404 "application/json; charset=utf-8" chatUiOffBody
  if path.startsWith "/app-view/" then
    if !(← LeanFM.ChatUI.Server.admittedWorkspaceRequest "GET" request) then
      return response 403 "application/json" "{\"error\":\"Unapproved preview host\"}"
    if let some preview ← LeanFM.ChatUI.Server.applicationPreviewResponse? path method request then
      return byteResponse preview.status preview.contentType (preview.bodyBytes.getD preview.body.toUTF8) preview.headers
  if path != "/health" && !(← LeanFM.ChatUI.Server.admittedWorkspaceRequest method request) then
    return response 403 "application/json; charset=utf-8" "{\"error\":\"The request Host or Origin is not admitted.\"}\n"
  if method == "GET" && (path == "/view" || path == "/view/") then
    pure <| response 200 "text/html; charset=utf-8" LeanFM.MCP.sessionHostHtml
      ["Content-Security-Policy: " ++ LeanFM.MCP.sessionHostPolicy, "Cache-Control: no-store", "X-Content-Type-Options: nosniff"]
  else if method == "GET" && path == "/view/app" then
    pure <| response 200 "text/html; charset=utf-8" LeanFM.MCP.sessionViewHtml
      ["Content-Security-Policy: " ++ LeanFM.MCP.sessionAppPolicy, "Cache-Control: no-store", "X-Content-Type-Options: nosniff"]
  else if path == "/mcp" then
    if method == "POST" then
      let mcpResponse ← LeanFM.MCP.dispatchWith (requestBody request) (LeanFM.ChatUI.Store.headerValue? request LeanFM.CallLimits.headerName)
      pure <| response mcpResponse.status "application/json; charset=utf-8" mcpResponse.body
        ["MCP-Protocol-Version: " ++ LeanFM.MCP.protocolVersion]
    else
      pure <| response 405 "application/json; charset=utf-8"
        "{\"error\":\"MCP uses POST with a JSON-RPC body\"}\n"
        ["Allow: POST", "MCP-Protocol-Version: " ++ LeanFM.MCP.protocolVersion]
  else if method == "GET" && (path.startsWith "/tools/" || path == "/renders/" || path == "/metrics" || path == "/openapi.yaml" || path == "/report") then
    responseBody path request
  else if path == "/tools/leanfm-language/reference" ||
      path == "/tools/leanfm-language/requirements-reference" ||
      path == "/tools/leanfm-language/implementation-reference" ||
      path == "/tools/requirements/interrogation" then
    responseBody path request
  else match ← projectImageResponse? path method request with
  | some imageResponse => pure imageResponse
  | none => match ← projectBookResponse? path method request with
  | some bookResponse => pure bookResponse
  | none => match ← LeanFM.ChatUI.Server.handle? path method request with
  | some chatResponse =>
      pure <| byteResponse chatResponse.status chatResponse.contentType (chatResponse.bodyBytes.getD chatResponse.body.toUTF8) chatResponse.headers
  | none =>
      if path == "/health" then
        responseBody path request
      else if path == "/login" then
        if requestMethod request == "POST" then
          let password ← configuredPassword
          if (requestBody request).contains ("password=" ++ password) then
            let sessionId ← newSessionId
            ensureSessionWorkspace sessionId
            pure <| redirectResponse "/" ["Set-Cookie: leanfm_session=" ++ sessionId ++ "; Path=/; HttpOnly; SameSite=Lax"]
          else
            pure <| response 403 "text/html; charset=utf-8" loginPage
        else
          pure <| response 200 "text/html; charset=utf-8" loginPage
      else if hasSession request then
        responseBody path request
      else
        pure <| redirectResponse "/login"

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
    IO (Except LeanFM.ChatUI.HttpRequest.FrameError (Option (String × ByteArray))) := do
  let mut bytes := pending
  let mut deadline := (← IO.monoMsNow) + (if pending.isEmpty then idleMs else 15000)
  let factor ← LeanFM.CallLimits.ceilingFactor.get
  repeat
    match LeanFM.ChatUI.HttpRequest.frameLength? bytes (fun h => LeanFM.CallLimits.requestCap h LeanFM.ChatUI.HttpRequest.maxBodyBytes factor) with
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
  let requestId := (LeanFM.ChatUI.Store.headerValue? request "X-LeanFM-Request-ID").getD "unassigned"
  let res ← try
      responseForRequest request
    catch err =>
      IO.eprintln s!"request_id={requestId} unhandled request failure: {err}"
      LeanFM.ChatUI.Server.logUnhandledProjectFailure (requestPath request) requestId request (toString err)
      pure <| response 500 "application/json; charset=utf-8"
        ("{\"error\":\"Internal server error\",\"request_id\":\"" ++ jsonEscape requestId ++
          "\",\"detail\":\"" ++ jsonEscape (toString err) ++ "\"}\n")
  let res := { res with headers := ("X-LeanFM-Request-ID: " ++ requestId) :: res.headers }
  let asksClose := ((LeanFM.ChatUI.Store.headerValue? request "Connection").map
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
  -- the chat UI is off unless asked for (selfhost.chatui.switch)
  match LeanFM.MCPHost.parseSwitch "LEANFM_CHATUI" false (← IO.getEnv "LEANFM_CHATUI") with
  | .ok on => chatUi.set on
  | .error e => throw (IO.userError e)
  let port ← configuredPort
  -- checked before serving, so a bad value stops the server now (selfhost.env.startup)
  LeanFM.CallLimits.configureFromEnv
  LeanFM.Reduce.configureFromEnv
  LeanFM.ModelCache.configureFromEnv
  LeanFM.KeepAlive.configureFromEnv
  try LeanFM.ProjectRoots.configure projects catch e =>
    IO.eprintln s!"leanfm-server: {e}"
    return 2
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (bindAddr port)
  server.listen 128
  -- bound to 127.0.0.1 only: logs are the local user's own (GET /tools/logs, MCP server_logs)
  LeanFM.ServerLogs.enable
  LeanFM.ServerInfo.capture
  IO.println s!"LeanFM server listening on http://127.0.0.1:{port}{← LeanFM.Launch.note}"
  LeanFM.Launch.emitListening (← IO.getStdout) "leanfm-server" launch
  (← IO.getStdout).flush
  serveLoop server
  return 0

end LeanFM.Server

def main (args : List String) : IO UInt32 :=
  LeanFM.Server.main args
