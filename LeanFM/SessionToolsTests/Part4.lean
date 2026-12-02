import LeanFM.SessionToolsTests.Common

/-! Part 4 of the session tools' checks (clause selfhost.mcp.session.tools); the definitions are in
Common, and LeanFM.SessionToolsTests imports every part, so the parts build in parallel. -/

namespace LeanFM.SessionToolsTests
open Lean LeanFM.SessionTools

/-! ## session_conform -/

-- session_simulate's events, fed back unchanged, conform; the PlaceOrder stream has 20 sessions
#guard verdict (conform (conformArgs simEvents)) == "conforms"
#guard ((field (conform (conformArgs simEvents)) "reading").getStr?.toOption.getD "").contains "in 20 sessions follow the protocol"
-- a log in the documented shape, with string ids and from/to
#guard verdict (conform (conformArgs (parse! goodLog))) == "violates"
#guard (strs (field (conform (conformArgs (parse! goodLog))) "issues")).head? ==
  some "session s2, event e4: the session stops early; the protocol still expects Pay from Client to Shop"
#guard verdict (conform ((conformArgs (parse! goodLog)).setObjVal! "allowIncomplete" (toJson true))) == "conforms"
-- a bug in the implementation: the shop charges the bank before the client pays
#guard (strs (field (conform (conformArgs (parse! badLog))) "issues")).head? ==
  some "session s1, event e3: Charge from Shop to Bank is not allowed here; the protocol allows Pay from Client to Shop"
-- malformed logs are rejected, not guessed
#guard (reason (conform (conformArgs (parse! r#"[{"id": "e1", "from": "Client", "to": "Shop"}]"#)))).contains "has no label"
#guard (reason (conform (conformArgs (Json.str "nope")))).contains "events must be an array"

/-! ## session_next -/

#guard verdict (next (leanArgs lendingProtocol)) == "running"
#guard nextOf (next (leanArgs lendingProtocol)) == "[{\"from\":\"Member\",\"label\":\"Borrow\",\"to\":\"Desk\"}]"
-- the steps are in the report, which goes into the text a model reads
#guard (field (next (leanArgs lendingProtocol)) "report").getStr?.toOption == some "- Borrow from Member to Desk"
-- after Borrow the Desk chooses, and both steps name the Borrow as their cause
#guard nextOf (walk r#"[{"id":"w1","from":"Member","to":"Desk","label":"Borrow"}]"#) ==
  "[{\"cause\":\"w1\",\"from\":\"Desk\",\"label\":\"Lent\",\"to\":\"Member\"},{\"cause\":\"w1\",\"from\":\"Desk\",\"label\":\"Hold\",\"to\":\"Librarian\"}]"
-- a whole session ends there
#guard verdict (walk fullWalk) == "finished"
#guard (field (walk fullWalk) "canEnd") == Json.bool true
-- negative: a walk the protocol does not allow is reported, not extended; malformed events are rejected
#guard verdict (walk r#"[{"id":"w1","from":"Desk","to":"Member","label":"Lent"}]"#) == "violates"
#guard (strs (field (walk r#"[{"id":"w1","from":"Desk","to":"Member","label":"Lent"}]"#) "issues")).head? ==
  some "event w1: Lent from Desk to Member is not allowed here; the protocol allows Borrow from Member to Desk"
#guard (reason (walk r#"[{"id":"w1","from":"Member","to":"Desk"}]"#)).contains "has no label"
#guard (reason (next ((leanArgs lendingProtocol).setObjVal! "events" (Json.arr ((List.range 201).map fun i => parse! s!"\{\"id\":\"{i}\",\"from\":\"Member\",\"to\":\"Desk\",\"label\":\"Borrow\"}").toArray)))) ==
  "at most 200 events in a walk"
-- events and par: both branches are offered at once, and the event after them only when both end
#guard nextOf (next (leanArgs "protocol F (H, A, B) { parallel { x: Ping from H to A; } and { y: Ping from H to B; } Bye at H; }")) ==
  "[{\"from\":\"H\",\"label\":\"Ping\",\"to\":\"A\"},{\"from\":\"H\",\"label\":\"Ping\",\"to\":\"B\"}]"
#guard nextOf (next ((leanArgs "protocol F (H, A, B) { parallel { x: Ping from H to A; } and { y: Ping from H to B; } Bye at H; }").setObjVal! "events"
  (parse! r#"[{"id":"1","from":"H","to":"A","label":"Ping"},{"id":"2","from":"H","to":"B","label":"Ping"}]"#))) ==
  "[{\"act\":true,\"from\":\"H\",\"label\":\"Bye\"}]"

/-! ## session_openapi: a role's HTTP interface -/

#guard verdict (check ((leanArgs signIn).setObjVal! "mayCall" (parse! "[[\"Browser\",\"App\"],[\"Browser\",\"Idp\"],[\"App\",\"Idp\"]]"))) == "ok"
#guard opsOf (api signIn "App") == ["get /callback", "get /login"]
#guard (((((field (api signIn "App") "openapi").getObjValD "paths").getObjValD "/callback").getObjValD "get").getObjValD "responses").compress.contains "\"401\":{\"content\""
#guard ((field (api signIn "App") "openapi").getObjValAs? String "openapi").toOption == some "3.1.0"
-- the document in code is YAML, block style, one key per line
#guard ((api signIn "App").toOption.bind (fun j => (j.getObjValAs? String "language").toOption)) == some "yaml"
#guard ((api signIn "App").toOption.bind (fun j => (j.getObjValAs? String "code").toOption)).map (·.startsWith "openapi: \"3.1.0\"\n") == some true
#guard ((api signIn "App").toOption.bind (fun j => (j.getObjValAs? String "code").toOption)).map (fun c => decide ((c.splitOn "\n").length > 20)) == some true
-- every included request protocol of GoServer names its request q: each route still answers only
-- its own responses, not every response to any q
#guard goReplies "/api/create_game" == "GameCreated or RequestRejected"
#guard goReplies "/api/enter_room" == "RoomEntered or RequestRejected"
-- a POST carries its request's label as its body; a request without a status gets a default response
#guard opsOf (api tripSequential "Flights") == ["post /seats/confirmations", "delete /seats/holds", "post /seats/holds"]
#guard ((((field (api tripSequential "Flights") "openapi").getObjValD "paths").getObjValD "/seats/holds").getObjValD "post").compress.contains "\"requestBody\""
-- negative: requests without a route are listed, not guessed; conflicting or malformed routes and
-- unknown roles are rejected
#guard strs (field (api "protocol P (A, B) { q: Ask from A to B; Answer from B to A cause q; }" "B") "unrouted") == ["Ask from A"]
-- one route may carry two messages: they share one operation
#guard opsOf (api "protocol P (A, B) { Ask from A to B route \"GET /x\"; Tell from A to B route \"GET /x\"; }" "B") == ["get /x"]
#guard (((((field (api "protocol P (A, B) { Ask from A to B route \"GET /x\"; Tell from A to B route \"GET /x\"; }" "B") "openapi").getObjValD "paths").getObjValD "/x").getObjValD "get").getObjValAs? String "operationId").toOption == some "AskTell"
#guard reason (api "protocol P (A, B) { Ask from A to B route \"FETCH /x\"; }" "B") == "route \"FETCH /x\": fetch is not an HTTP method"
#guard reason (api "protocol P (A, B) { Ask from A to B route \"GET x\"; }" "B") == "route \"GET x\": the path must start with /"
#guard reason (api signIn "Nobody") == "Nobody is not a role of SignIn; its roles are Browser, App, Idp"
-- a name in the path template is a required path parameter, whatever its field declares; a
-- template name no field has is still declared (an undeclared one makes the document invalid)
#guard imgParams imgApi == "[{\"in\":\"path\",\"name\":\"id\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
#guard imgParams (imgApi.replace "id : String" "size : Nat") == "[{\"in\":\"query\",\"name\":\"size\",\"required\":true,\"schema\":{\"minimum\":0,\"type\":\"integer\"}},{\"in\":\"path\",\"name\":\"id\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
#guard LeanFM.Session.OpenApi.templateNames "/a/{x}/b/{y}" == ["x", "y"]
-- media: a body that is not JSON (selfhost.session.openapi); its fields travel as headers
#guard (pngOk.getObjValD "content").compress == "{\"image/png\":{\"schema\":{\"contentMediaType\":\"image/png\",\"format\":\"binary\",\"type\":\"string\"}}}"
#guard (pngOk.getObjValD "headers").compress == "{\"Id\":{\"required\":true,\"schema\":{\"type\":\"string\"}}}"
-- wire constraints (selfhost.session.wire-constraints): header names, bounds everywhere, a body's size
#guard [LeanFM.Session.Types.headerName "cacheControl", LeanFM.Session.Types.headerName "xRequestId", LeanFM.Session.Types.headerName "xAPIKey", LeanFM.Session.Types.headerName "id", LeanFM.Session.Types.headerName "content_length"] ==
  ["Cache-Control", "X-Request-Id", "X-Api-Key", "Id", "Content-Length"]
#guard ((((sizedOk.getObjValD "content").getObjValD "image/png").getObjValD "schema").getObjValAs? Nat "maxLength").toOption == some 5000000
#guard (((sizedOk.getObjValD "headers").getObjValD "Cache-Control").getObjValD "schema").compress == "{\"enum\":[\"max-age=3600\",\"no-store\"],\"type\":\"string\"}"
#guard ((sizedOk.getObjValD "headers").getObjVal? "Content-Length").isOk
#guard has (sizedGet.getObjValD "parameters").compress "{\"in\":\"query\",\"name\":\"width\",\"required\":true,\"schema\":{\"maximum\":4096,\"minimum\":0,\"type\":\"integer\"}}"
-- a constraint that relates a header to the size stays listed where no bound expresses it
#guard has (field (api sized "Server") "openapi").compress "measured: contentLength = size"
-- negative: size read by a message sent without a media type
#guard has (reason (api (sized.replace " media \"image/png\"" "") "Server")) "Image: its constraints read size, the length of a raw body, but Image is sent without a media type"
-- the text writes media back as it read it
#guard (match LeanFM.Session.Text.readText pngApi with | .ok (ds, _) => has (LeanFM.Session.Text.Def.write ds.getLast!) "status 200 media \"image/png\";" | .error _ => false)
-- protobuf: the bytes follow the declared fields
#guard has ((match types (leanArgs pngApi) with | .ok j => (j.getObjValAs? String "proto").toOption.getD "" | .error e => e)) "message Image {\n  string id = 1; // header\n  bytes body = 2; // the image/png bytes\n}"
-- negative: a body field, a malformed media type, and one label with two media types are refused
#guard has (reason (api (pngApi.replace "id : Header String" "id : String") "Server")) "Image.id: Image is sent as image/png, so its body is the bytes; make id a Header, PathParam or QueryParam"
#guard has (reason (api (pngApi.replace "media \"image/png\"" "media \"Image/PNG\"") "Server")) "is not a media type"
#guard has (reason (api (pngApi.replace "media \"image/png\"" "media \"png\"") "Server")) "is not a media type"
#guard has (reason (api (pngApi.replace "status 200 media \"image/png\"; }" "status 200 media \"image/png\"; Image from Server to Browser status 200; }") "Server")) "Image is sent with two media types"
-- wire constraints (selfhost.session.wire-constraints): header names, bounds wherever a field travels, a raw body's size
#guard [Session.Types.headerName "cacheControl", Session.Types.headerName "contentLength", Session.Types.headerName "xRequestId",
    Session.Types.headerName "xAPIKey", Session.Types.headerName "id", Session.Types.headerName "if_match"] ==
  ["Cache-Control", "Content-Length", "X-Request-Id", "X-Api-Key", "Id", "If-Match"]
#guard has (wireOp.getObjValD "parameters").compress "{\"in\":\"query\",\"name\":\"width\",\"required\":true,\"schema\":{\"maximum\":4096,\"minimum\":0,\"type\":\"integer\"}}"
#guard has (wireOp.getObjValD "parameters").compress "{\"in\":\"header\",\"name\":\"Trace-Id\""
#guard ((wireOk.getObjValD "headers").getObjValD "Cache-Control").compress == "{\"required\":true,\"schema\":{\"enum\":[\"max-age=3600\",\"no-store\"],\"type\":\"string\"}}"
#guard (((wireOk.getObjValD "content").getObjValD "image/png").getObjValD "schema").compress == "{\"contentMediaType\":\"image/png\",\"format\":\"binary\",\"maxLength\":5000000,\"minLength\":1,\"type\":\"string\"}"
-- a log's size is checked against the constraints; a constraint that holds passes
#guard has (reason (conform (wireLog "48213" "48000")) ++ (field (conform (wireLog "48213" "48000")) "reading").compress) "Image.measured does not hold"
#guard ((conform (wireLog "48000" "48000")).toOption.bind fun j => (j.getObjValAs? String "verdict").toOption) == some "conforms"
-- generated code checks fields, never size
#guard !has ((match types (leanArgs wireApi) with | .ok j => (j.getObjValAs? String "leanModule").toOption.getD "" | .error e => e)) "v.size"
-- negative: size read by a message sent without a media type
#guard has (reason (api (wireApi.replace " media \"image/png\"" "") "Server")) "Image: its constraints read size, the length of a raw body, but Image is sent without a media type"
#guard LeanFM.Session.OpenApi.templateNames "/a/{}/b{" == []

/-! ## session_review: every check that applies, with an edit for each finding -/

#guard [lendingProtocol, loginProtocol, tripSequential, signIn].all (fun t => verdict (rev t) == "clean")
-- HTTP comes from routes, so the first login draft is caught with no flags, and the answer is written out
#guard strs (field (rev draft) "issues") ==
  ["EnterCode (e) from User to App never gets a response (try: Answer it: `EnterCodeDone from App to User cause e status 200;` (or the status it means).)"]
-- a routed request without an id gets one in the suggestion; a response without a status is named
#guard (suggestions (rev "protocol P (A, B) { Ask from A to B route \"GET /x\"; }")).head? ==
  some "Give Ask an id (`x: Ask from A to B ...`), then answer it: `AskDone from B to A cause x status 200;`."
#guard strs (field (rev "protocol P (A, B) { q: Ask from A to B route \"GET /x\"; Answer from B to A cause q; }") "issues") ==
  ["Answer answers Ask (GET /x) without a status (try: Add the status it means, such as `status 200`, to Answer.)"]
-- a loop with no way out, with the steps into it; a role that takes no part
#guard strs (field (rev "protocol P (A, B) { Hello from A to B; loop L { Ping from A to B; continue L; } }") "issues") ==
  ["the session can never end, whatever happens (try: Give the loop a branch that leaves it (one without continue), or end it.)"]
#guard strs (field (rev "protocol P (A, B) { choice { Quit from A to B; } or { Stay from A to B; loop L { Ping from A to B; continue L; } } }") "issues") ==
  ["after Stay, the session can never end (try: Give the loop a branch that leaves it (one without continue), or end it.)"]
#guard kinds (rev "protocol P (A, B, C) { Hi from A to B; }") == ["roles"]
-- the structural rules come with their usual fix
#guard (suggestions (rev "protocol P (A, B, C) { choice { X from A to B; } or { Y from B to C; } }")).any (·.startsWith "Let one role send the first message")
#guard (suggestions (rev (loginInline))).any (·.startsWith "Send Sms a message in each branch")

/-! ## session_compat -/

#guard verdict (compatOf lendingV2 lendingProtocol) == "incompatible"
#guard (field (compatOf lendingV2 lendingProtocol) "reading").getStr?.toOption == some "Lending -> Lending: upgrade first: Desk, Librarian; clean upgrade path: Desk then Member then Librarian"
#guard (strs (field (compatOf lendingV2 lendingProtocol) "issues")) ==
  [ "Member cannot upgrade first: Member is stuck trying to send Renew to Desk; Desk waits to receive Return from Member (after Member -> Desk: Borrow; Desk -> Member: Lent; Member chooses to send Renew to Desk)"
  , "Desk cannot stay on the old version: Member is stuck trying to send Renew to Desk; Desk waits to receive Return from Member (after Member -> Desk: Borrow; Desk -> Member: Lent; Member chooses to send Renew to Desk)" ]
-- the same protocol is compatible with itself, and v1 after v2 is the mirror image
#guard verdict (compatOf lendingProtocol lendingProtocol) == "compatible"
#guard (field (compatOf lendingProtocol lendingV2) "reading").getStr?.toOption == some "Lending -> Lending: upgrade first: Member, Librarian; clean upgrade path: Member then Desk then Librarian"
-- dropping holds: the Desk may answer Refused at once, which the old Member accepts there, so the
-- Desk can go first (a role-by-role subtyping check would refuse this); the Member cannot, because
-- the old Desk may still put it on hold and send Waitlisted
#guard (field (compatOf noHolds lendingProtocol) "reading").getStr?.toOption == some "Lending -> Lending: upgrade first: Desk; clean upgrade path: Desk then Member"
#guard (strs (field (compatOf noHolds lendingProtocol) "notes")) == ["only in the old version: Librarian"]
#guard (strs (field (compatOf noHolds lendingProtocol) "issues")).head? ==
  some "Member cannot upgrade first: Member waits to receive Lent from Desk, receive Refused from Desk; Desk is stuck trying to send Waitlisted to Member (after Member -> Desk: Borrow; Desk -> Librarian: Hold; Librarian -> Desk: Approved)"
-- negative: a message nobody sends any more leaves its receiver waiting
#guard (strs (field (compatOf "protocol P (A, B) { x: Ping from A to B; }" "protocol P (A, B) { x: Ping from A to B; Pong from B to A cause x; }") "issues")) ==
  [ "A cannot upgrade first: B is stuck trying to send Pong to A (after A -> B: Ping)"
  , "A cannot stay on the old version: A waits to receive Pong from B (after A -> B: Ping)"
  , "B cannot upgrade first: A waits to receive Pong from B (after A -> B: Ping)"
  , "B cannot stay on the old version: B is stuck trying to send Pong to A (after A -> B: Ping)" ]
-- par: branches interleave in the composed system, and a reordering inside a branch is found
#guard verdict (compatOf "protocol F (H, A, B) { parallel { Ping from H to A; } and { Ping from H to B; } }" "protocol F (H, A, B) { parallel { Ping from H to B; } and { Ping from H to A; } }") == "compatible"
#guard verdict (compatOf "protocol T (S, R) { x: Ask from S to R; y: Tell from S to R; }" "protocol T (S, R) { y: Tell from S to R; x: Ask from S to R; }") == "incompatible"
-- a version that drops the text gateway's answer cannot go first against the old Auth
#guard verdict (compatOf (loginProtocol.replace "Queued from Sms to Auth cause s status 202; " "") loginProtocol) == "incompatible"
#guard reason (compat (leanArgs lendingProtocol)) == "old is required: the previous version's LeanFM protocol text, unless the text keeps two versions (protocol Name (...) version 1 { ... } then version 2)"
#guard (reason (compatOf lendingProtocol "protocol Broken (A) { oops }")).startsWith "the old version: line 1"

-- GoServer's simulated logs that fit the argument limit conform: each seed simulated and checked once
-- (moved here from part 3 so the two slow checks build in parallel)
#guard
  let answers := ((List.range 6).map (· + 1)).map goAnswer
  let fits := answers.filter fun a => !a.startsWith "arguments exceed"
  fits.length ≥ 3 && fits.all (· == "conforms")

end LeanFM.SessionToolsTests
