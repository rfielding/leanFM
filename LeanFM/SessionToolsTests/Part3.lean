import LeanFM.SessionToolsTests.Common

/-! Part 3 of the session tools' checks (clause selfhost.mcp.session.tools); the definitions are in
Common, and LeanFM.SessionToolsTests imports every part, so the parts build in parallel. -/

namespace LeanFM.SessionToolsTests
open Lean LeanFM.SessionTools


#guard verdict po == "ok"
#guard strs (field po "issues") == []
#guard ((field po "projections").getObjValD "Client" |>.getObjValAs? String "typestate").toOption ==
  some ("start : S0\nS0.sendCreateOrder(m : CreateOrder) : S1    -- to Shop\n" ++
        "S1.receive() : Quote -> S2 (from Shop) | SoldOut -> End (from Shop)\n" ++
        "S2.sendPay(m : Pay) : S3    -- to Shop\n" ++
        "S3.receive() : Receipt -> End (from Shop) | PaymentDeclined -> End (from Shop)")
#guard (field po "callsText").getStr?.toOption ==
  some ("o: CreateOrder  Client -> Shop  POST /orders\n  returns Quote 201 | SoldOut 409\n" ++
        "p: Pay  Client -> Shop\n  returns Receipt 200 | PaymentDeclined 402\n" ++
        "    c: Charge  Shop -> Bank\n      returns Charged | Declined")
-- the diagram comes as shapes: an alt frame names the shop as the role that selects
#guard !((field po "diagram").getObjValD "shapes").compress.contains "[Shop decides]"
-- every answer echoes the protocol it checked, so the view can edit it
#guard (field po "protocol").compress == (parse! placeOrder).compress
#guard (field (call diagram (withProtocol placeOrder)) "protocol").compress == (parse! placeOrder).compress
-- the same arguments give the same answer
#guard (call check (withProtocol placeOrder)).toOption.map (·.compress) == po.toOption.map (·.compress)

-- the core rules report what SessionTests reports for the Lean versions
#guard verdict race == "issues"
#guard strs (field race "issues") ==
  ["no single role decides a choice, so it is a race: Sender starts Timeout; Receiver starts Ack"]

#guard strs (field hold "issues") == ["Bank cannot tell which branch Shop chose"]
#guard (((field hold "projections").getObjValD "Bank").getObjValAs? String "error").toOption ==
  some "Bank cannot tell which branch Shop chose"

#guard (strs (field borrowed "issues")).contains "Paid: Bank never saw o"

-- with mayCall every channel is HTTP: Paid answers the client's call but goes to the shop
#guard strs (field http "httpCuts") ==
  [ "Paid answers p, which Client sent to Bank, but goes to Shop"
  , "Shipped is a request from Shop to Client, which Shop may not call"
  , "Pay (p) from Client to Bank never gets a response"
  , "Paid from Bank to Shop never gets a response"
  , "Shipped from Shop to Client never gets a response" ]
#guard verdict http == "issues"
-- a where text is shown in the diagram, never evaluated
#guard ((field (call diagram (withProtocol purchase)) "svg").getStr?.toOption.getD "").contains "[p.amount = q.price]"

-- rejections name the step
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"msg": "X", "from": "A", "to": "C"}]}"# "steps[0]: to names C"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"msg": "X", "from": "A", "to": "B", "colour": "red"}]}"# "unknown keys [colour]"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"send": "X"}]}"# "unknown step"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"msg": "X", "event": "Y", "from": "A", "to": "B"}]}"# "exactly one kind"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"choice": [[{"continue": "L"}]]}]}"# "steps[0].choice[0].steps[0]: continue L is not inside loop L"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"loop": "L", "steps": [{"continue": "L"}, {"msg": "X", "from": "A", "to": "B"}]}]}"# "must be the last step"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"join": 3, "of": [[], []]}]}"# "out of range"
#guard rejects r#"{"roles": ["A", "A"], "steps": []}"# "distinct"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"msg": "X\u0007", "from": "A", "to": "B"}]}"# "control character"
#guard rejects r#"{"roles": [], "steps": []}"# "at least one role"
-- protocol text sent under the JSON form's key is pointed to lean, not met with "roles must be ..."
#guard let r := call check r#"{"protocol": "protocol P (A, B) { X from A to B; }"}"#
  verdict r == "rejected" && (reason r).contains "put LeanFM protocol text in lean"
#guard rejects r#"{"roles": ["A", "B"], "steps": [], "code": "rm -rf /"}"# "unknown keys [code]"
#guard verdict (call check "{}") == "rejected"
-- the limits hold
#guard rejects manyRoles "at most 12 roles"
#guard rejects manySteps "more than 200 steps"
#guard rejects ("{\"roles\": [\"A\"], \"steps\": " ++ deep 30 ++ "}") "nested more than 24 deep"
-- each is a limit (selfhost.mcp.limits.protocol): the refusal names it, the call's limits argument
-- raises or lowers it for that call alone, and the next call without it gets the default again
#guard rejects manyRoles "\"limits\": {\"protocolRoles\": 24}"
#guard rejects manySteps "\"limits\": {\"protocolSteps\": 400}"
def withLimits (p : String) (lim : String) : Except String Json :=
  check (Json.mkObj [("protocol", parse! p), ("limits", parse! lim)])
#guard verdict (withLimits manyRoles "{\"protocolRoles\": 13}") != "rejected"
#guard verdict (withLimits manySteps "{\"protocolSteps\": 201}") != "rejected"
#guard verdict (withLimits ("{\"roles\": [\"A\"], \"steps\": " ++ deep 30 ++ "}") "{\"protocolDepth\": 40}") != "rejected"
#guard rejects manyRoles "at most 12 roles"
#guard (reason (withLimits "{\"roles\": [\"A\", \"B\", \"C\"], \"steps\": []}" "{\"protocolRoles\": 2}")).contains "at most 2 roles"
#guard (reason (withLimits "{\"roles\": [\"A\", \"B\"], \"steps\": [{\"msg\": \"Longer\", \"from\": \"A\", \"to\": \"B\"}]}" "{\"protocolString\": 3}")).contains "protocolString"
-- the text reader takes the same limits
def leanWith (t : String) (lim : String) : Except String Json := check (Json.mkObj [("lean", Json.str t), ("limits", parse! lim)])
def thirteen : String := "protocol P (" ++ ", ".intercalate ((List.range 13).map fun i => s!"R{i}") ++ ") { X from R0 to R1; }"
#guard leanRejects thirteen "protocolRoles"
#guard verdict (leanWith thirteen "{\"protocolRoles\": 13}") != "rejected"
#guard verdict (leanWith ("protocol P (A, B) {" ++ String.join ((List.range 201).map fun _ => " X from A to B;") ++ " }") "{\"protocolSteps\": 250}") != "rejected"
#guard (reason (leanWith "protocol P (A, B) { choice { X from A to B; } or { Y from A to B; } or { Z from A to B; } }" "{\"protocolBranches\": 2}")).contains "protocolBranches"

-- a simulation is bounded, deterministic, and fits the result limit, saying what it left out
#guard verdict (sim r#", "seed": 7, "instances": 20"#) == "generated"
#guard (field (sim r#", "seed": 7, "instances": 20"#) "sessions") == toJson 20
#guard (sim r#", "seed": 7"#).toOption.map (·.compress) == (sim r#", "seed": 7"#).toOption.map (·.compress)
#guard verdict (sim r#", "instances": 201"#) == "rejected"
-- GoServer's lobby loop ends at sign-out; a game runs as a session of its own beside the lobby, so
-- some runs start a game and finish it, and for some seeds the server asks the bot to play
-- three seeds simulated once and read three ways (each simulation took a second interpreted): seed 7
-- starts no game that finishes, seed 32 finishes one, and in seed 13 the server asks the bot to play
#guard
  let sims := [7, 32, 13].map goSim
  sims.any (·.contains "\"label\":\"Finished\"") && sims.all (·.contains "\"label\":\"IssueSession\"") &&
    sims.any (·.contains "\"src\":\"Bot\"")
-- each simulated GoServer message carries example fields that satisfy its where clause: the
-- requests carry a person's sessionId, and the stream, fed back with its fields, conforms; a run
-- that joins a game before anyone made one has no contents (a Ref names a live game), so seed 7
#guard (goEvents 7).compress.contains "\"sessionId\":\"sess-"
#guard (goEvents 7).compress.contains "\"fields\":{"
-- every stream small enough to send back conforms (conform itself refuses arguments over 64 KiB, and
-- that refusal is what decides which streams fit), and most streams fit
-- a bound in a where clause (t.n > q.n) is kept, never broken: each Tell's n is above its Ask's
-- (selfhost.session.restrictions)
#guard match simulate (Json.mkObj [("lean", Json.str ltText), ("instances", toJson (3 : Nat))]) with
  | .ok j =>
    let evs := ((j.getObjValD "events").getArr?.toOption.getD #[]).toList
    let n (e : Json) : Int := (((e.getObjValD "fields").getObjValAs? String "n").toOption.bind (·.toInt?)).getD 0
    let asks := evs.filter fun e => e.getObjValD "label" == Json.str "Ask"
    let tells := evs.filter fun e => e.getObjValD "label" == Json.str "Tell"
    !tells.isEmpty && tells.all fun t => asks.any fun a => a.getObjValD "session" == t.getObjValD "session" && n t > n a
  | .error _ => false
#guard verdict (sim r#", "maxEvents": 601"#) == "rejected"
#guard (big.toOption.map (·.compress.length)).getD 0 ≤ limits.maxResult
#guard !(strs (field big "omitted")).isEmpty || (big.toOption.map (·.compress.length)).getD 0 ≤ limits.maxResult
-- the answer's size and the run's are the call's limits (selfhost.mcp.limits.answer): a refusal names
-- the limit; raised, the same arguments run; a smaller resultChars fits the answer smaller, saying so
#guard (reason (sim r#", "instances": 201"#)).contains "\"limits\": {\"simulateInstances\": 400}"
#guard verdict (sim r#", "instances": 201, "limits": {"simulateInstances": 300}"#) == "generated"
#guard verdict (sim r#", "maxEvents": 601, "limits": {"simulateEvents": 700}"#) == "generated"
#guard verdict (sim r#", "loops": 9"#) == "rejected" && verdict (sim r#", "loops": 9, "limits": {"simulateLoops": 9}"#) == "generated"
def smallFit := sim r#", "seed": 3, "instances": 20, "limits": {"resultChars": 4000}"#
#guard (smallFit.toOption.map (·.compress.length)).getD 0 ≤ 4000 && !(strs (field smallFit "omitted")).isEmpty
#guard (strs (field (sim r#", "seed": 3, "instances": 20"#) "omitted")).isEmpty
-- sessions derived from a log, the outline and a state machine's layout are the call's limits too
-- (selfhost.mcp.limits.models), and a cut says so, naming the limit
def derivedOf (r : Except String Json) : Json := match r with | .ok j => j.getObjValD "derivedSessions" | .error _ => Json.null
#guard let d := derivedOf (sim r#", "seed": 3, "instances": 20, "limits": {"logSessions": 5}"#)
  (d.getObjValD "omitted").getNat?.toOption.getD 0 > 0 && ((d.getObjValAs? String "reading").toOption.getD "").contains "logSessions"
#guard ((derivedOf (sim r#", "seed": 3, "instances": 20"#)).getObjValD "omitted") == toJson (0 : Nat)
#guard ((field (call explore (withProtocol placeOrder r#", "limits": {"outlineNodes": 3}"#)) "reading").getStr?.toOption.getD "").contains "outlineNodes"
#guard let r := call explore (withProtocol placeOrder r#", "states": "Shop", "limits": {"layoutStates": 1}"#)
  field r "layout" == Json.null && ((field r "layoutNote").getStr?.toOption.getD "").contains "layoutStates"
#guard field (call explore (withProtocol placeOrder r#", "states": "Shop""#)) "layoutNote" == Json.null
-- session_conform lists at most logSessions sessions and says how many it left out (selfhost.mcp.limits.logs)
def simEvents5 : Json := field (sim r#", "seed": 3, "instances": 5"#) "events"
def conformWith (lim : Json) : Except String Json :=
  conform (Json.mkObj [("protocol", parse! placeOrder), ("events", simEvents5), ("limits", lim)])
#guard let r := conformWith (Json.mkObj [("logSessions", (2 : Nat))])
  ((field r "sessions").getArr?.toOption.map (·.size)) == some 2 && ((field r "sessionsOmitted").getStr?.toOption.getD "").contains "logSessions"
#guard field (conformWith (Json.mkObj [])) "sessionsOmitted" == Json.null
-- a list cut at answerIssues says how many it left out; a log window over logWindowLines is refused
-- naming it (selfhost.mcp.limits.cuts)
def dangle (id : String) : Json := Json.mkObj [("id", Json.str id), ("session", "s"), ("from", "Client"), ("to", "Shop"),
  ("label", "Order"), ("cause", Json.str ("missing-" ++ id)), ("ts", "1")]
def dangling (lim : Json) : Except String Json :=
  conform (Json.mkObj [("protocol", parse! placeOrder), ("events", Json.arr #[dangle "a", dangle "b", dangle "c"]), ("limits", lim)])
#guard let r := dangling (Json.mkObj [("answerIssues", (1 : Nat))])
  ((field r "issues").getArr?.toOption.map (·.size)) == some 1 && ((field r "issuesOmitted").getStr?.toOption.getD "").contains "answerIssues"
#guard let r := dangling (Json.mkObj [])
  ((field r "issues").getArr?.toOption.map (·.size)) == some 3 && field r "issuesOmitted" == Json.null
#guard (reason (conform (Json.mkObj [("protocol", parse! placeOrder), ("log", ""), ("lastLines", (100001 : Nat))]))).contains "logWindowLines"
#guard !(reason (conform (Json.mkObj [("protocol", parse! placeOrder), ("log", ""), ("lastLines", (100001 : Nat)),
  ("limits", Json.mkObj [("logWindowLines", (200000 : Nat))])]))).contains "logWindowLines"

-- the light theme is a real theme
#guard ((field (call diagram (withProtocol placeOrder r#", "theme": "light""#)) "svg").getStr?.toOption.getD "").contains "#ffffff"

-- LeanFM's own MCP Apps handshake, specified with the session tools (examples/sessions)
#guard verdict mcpAppsCheck == "ok"
-- the view's acknowledgement answers the host's context, so it is its own call, not part of ui/initialize
#guard ((field mcpAppsCheck "callsText").getStr?.toOption.getD "").contains "Initialized  View -> Host\n  returns no reply"

/-! ## The worked example: examples/vibecode/lending

A protocol, the module session_skeleton generates from it (lending_protocol.py), a service built on
that module (lending.py), and two logs it wrote: the correct Desk conforms; the Desk with the bug
(it lends a returned copy on an approved hold, going around its typestate to do it) runs without
error on its own, and session_conform names the event where it breaks the protocol. Regenerate
with session_skeleton, then `python3 lending.py > log.json` and `--bug > bug-log.json`. -/

#guard verdict (check (leanArgs lendingProtocol)) == "ok"
-- the README's picture is the generated diagram of the current protocol, not a drawing. A copy may
-- carry a provenance manifest (C2PA content credentials, added when a file is delivered); that one
-- metadata element is set aside and everything drawn is compared exactly
#guard (field (diagram ((leanArgs lendingProtocol).setObjVal! "theme" (Json.str "dark"))) "svg").getStr?.toOption ==
  some (withoutProvenance (include_str "../../examples/vibecode/lending/Lending.svg"))
-- negative: only the metadata goes; a change to the drawing still shows
#guard withoutProvenance "<svg xmlns:c2pa=\"http://c2pa.org/manifest\"><metadata>m</metadata><text>A</text></svg>" == "<svg><text>A</text></svg>"
#guard withoutProvenance "<svg><text>A</text></svg>" != "<svg><text>B</text></svg>"
#guard withoutProvenance "<svg><metadata>1</metadata><metadata>2</metadata></svg>" == "<svg><metadata>1</metadata><metadata>2</metadata></svg>"
#guard verdict (conform (lendingArgs (include_str "../../examples/vibecode/lending/log.json"))) == "conforms"
#guard ((field (conform (lendingArgs (include_str "../../examples/vibecode/lending/log.json"))) "reading").getStr?.toOption.getD "").contains
  "80 events in 20 sessions follow the protocol"
#guard verdict (conform (lendingArgs (include_str "../../examples/vibecode/lending/bug-log.json"))) == "violates"
#guard strs (field (conform (lendingArgs (include_str "../../examples/vibecode/lending/bug-log.json"))) "issues") ==
  [ "session 5, event 5.Desk.2: Lent from Desk to Member is not allowed here; the protocol allows Waitlisted from Desk to Member"
  , "session 12, event 12.Desk.2: Lent from Desk to Member is not allowed here; the protocol allows Waitlisted from Desk to Member" ]

-- the checked-in module is what session_skeleton generates from the current protocol
#guard (field (skeleton (leanArgs lendingProtocol)) "code").getStr?.toOption ==
  some (include_str "../../examples/vibecode/lending/lending_protocol.py")

-- and the TypeScript module, which the example type-checks (npm run check)
#guard (field (skeleton ((leanArgs lendingProtocol).setObjVal! "language" (Json.str "typescript"))) "code").getStr?.toOption ==
  some (include_str "../../examples/vibecode/lending/lending_protocol.ts")

/-! ## HTTP: every request gets a response -/

#guard strs (field (httpCheck loginDraft "[[\"User\",\"App\"]]") "httpCuts") == ["EnterCode (e) from User to App never gets a response"]
-- a request made before a loop and answered after it is not reported by a run that goes round again
#guard strs (field (httpCheck "protocol P (C, S) { o: Order from C to S; loop W { choice { Busy at S; continue W; } or { Ready at S; } } Done from S to C cause o; }" "[[\"C\",\"S\"]]") "httpCuts") == []
-- notHttp: a text message is not an HTTP request, so it needs no response and no permission
#guard strs (field (httpCheck withText "[[\"User\",\"App\"],[\"App\",\"Sms\"]]") "httpCuts") ==
  ["Text is a request from Sms to User, which Sms may not call", "Text from Sms to User never gets a response"]
#guard strs (field (httpCheck withText "[[\"User\",\"App\"],[\"App\",\"Sms\"]]" [("notHttp", parse! "[[\"Sms\",\"User\"]]")]) "httpCuts") == []
#guard reason (httpCheck withText "[[\"User\",\"App\"]]" [("notHttp", parse! "[\"Sms\"]")]) == "notHttp must be an array of [role, role] pairs"

/-! ## Diagram layout found by using the tools: captions and label room -/

#guard !loginSvg.contains "[Auth decides]"
-- "c: CheckPassword · POST /auth/password" is 38 characters: lifelines move apart to fit it
#guard loginSvg.startsWith "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"1086\""
-- short labels keep the narrowest spacing
#guard ((field (diagram (leanArgs "protocol P (A, B) { Hi from A to B; }")) "svg").getStr?.toOption.getD "").startsWith "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"360\""

/-! ## The guinea pig cage: examples/guinea-pigs (decision logic-signal)

The log written for the book's chapter Measured Requirements follows the cage's protocol, and the
book's four claims over its measurements come out as the book says. -/

#guard (match cageOrder with | .ok j => j.getObjValD "verdict" == Json.str "conforms" | _ => false)
-- without allowIncomplete the devices, still running, are reported
#guard (match conformLog (Json.mkObj [("lean", Json.str cageProtocol),
    ("logWindow", Json.mkObj [("log", Json.str "cage"), ("fromLine", toJson (1 : Nat)), ("logLines", toJson cageLines),
      ("nextLine", toJson (cageLines + 1)), ("logFingerprint", Json.str "")])]) cageLog conformEvents with
  | .ok j => j.getObjValD "verdict" != Json.str "conforms" | _ => false)
#guard cageClaim "(always (and (above temp 18) (below temp 26)))" == "fails"
#guard cageClaim "(never (throughout 1800 (below water 100)))" == "holds"
#guard cageClaim "(always (implies (below food 20) (within 600 (on Dispense))))" == "fails"
#guard cageClaim "(always (within 7200 (above motion 0.3)))" == "fails"

-- a bounded loop is drawn folded, and checked expanded (selfhost.session.rec.bounded)
#guard (tttSvg.splitOn ">x: MoveX<").length == 2
#guard (tttSvg.splitOn "[Round, at most 5]").length == 2 && (tttSvg.splitOn "[otherwise, after 5]").length == 2
#guard (tttSvg.splitOn "x_2: MoveX").length == 1
#guard match explore (Json.mkObj [("lean", Json.str tictactoe)]) with
  | .ok j => (((j.getObjValD "tree").getArr?.toOption.getD #[]).filter (fun n => (n.getObjValAs? String "message").toOption == some "MoveX")).size == 1
  | .error _ => false
#guard match check (Json.mkObj [("lean", Json.str tictactoe)]) with
  | .ok j => ((j.getObjValAs? String "reading").toOption.getD "").startsWith "TicTacToe: no issues; 3 roles, 44 messages"
  | .error _ => false

end LeanFM.SessionToolsTests
