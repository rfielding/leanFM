import LeanFM.SessionToolsTests.Common

/-! Part 1 of the session tools' checks (clause selfhost.mcp.session.tools); the definitions are in
Common, and LeanFM.SessionToolsTests imports every part, so the parts build in parallel. -/

namespace LeanFM.SessionToolsTests
open Lean LeanFM.SessionTools

/-! ## session_skeleton -/

#guard (code lendingProtocol).contains "class DeskS2(State):\n    \"\"\"Desk at S2: send_lent -> DeskS3; send_hold -> DeskS5.\"\"\""
-- a send fills in the protocol's ids: Lent is l, caused by b
#guard (code lendingProtocol).contains "ep.send(\"Member\", \"Lent\", \"l\", \"b\", body)"
-- a role that only serves sessions starts each one in the body's first state
#guard (code lendingProtocol).contains "def desk(session, transport, log=None, new_id=None):\n    \"\"\"Desk's start state in a new session.\"\"\"\n    return DeskS1("
-- an empty branch for this role is skip; loops come back; par and join fork
#guard (code lendingProtocol).contains "    def skip(self):"
#guard (code "protocol T (S, R) { loop B { d: Data from S to R; choice { Ack from R to S cause d; continue B; } or { Done from R to S cause d; } } }").contains "return msg, SS0(ep)"
#guard (code "protocol F (H, A, B) { parallel { x: Ping from H to A; Pong from A to H cause x; } and { y: Ping from H to B; Pong from B to H cause y; } Bye at H; }").contains
  "return Fork([HS1(ep), HS3(ep)], lambda: HS5(ep))"
-- join k of: the generated fork joins on k ends
#guard (code "protocol R (P, A, B, C) { join 2 of { wa: W from P to A; S from A to P cause wa; } and { wb: W from P to B; S from B to P cause wb; } and { wc: W from P to C; S from C to P cause wc; } Done at P; }").contains
  "return Fork([PS1(ep), PS3(ep), PS5(ep)], lambda: PS7(ep), need=2)"
-- choices are captioned with the role that decides
-- who decides a choice is shown by the arrows leaving its lifeline, not by a caption
#guard !((field (diagram (leanArgs lendingProtocol)) "svg").getStr?.toOption.getD "").contains "decides]"
#guard ((field (check (leanArgs lendingProtocol)) "projections").getObjValD "Member" |>.getObjValAs? String "local").toOption.map (·.contains "offer {") == some true
-- two messages alike with different ids or causes: the cause is passed, not guessed
#guard (code "protocol A (C, S) { a: Ask from C to S; Reply from S to C cause a; b: Ask from C to S; Reply from S to C cause b; }").contains
  "def send_reply(self, cause=None, body: Optional[Reply] = None):"
-- TypeScript: the same states, so a step a state does not allow is a missing method, a type error
#guard (tsClass lendingProtocol "DeskS2").contains "  sendLent(body?: Lent): DeskS3 {"
#guard (tsClass lendingProtocol "DeskS2").contains "  sendHold(body: Hold): DeskS5 {"
-- the lending bug cannot be written: an approved hold's state has no sendLent
#guard (tsClass lendingProtocol "DeskS6").contains "sendWaitlisted" && !(tsClass lendingProtocol "DeskS6").contains "sendLent"
-- states with the same methods are still different types, and receive narrows by label
#guard (tsClass lendingProtocol "DeskS6").contains "  readonly state = \"DeskS6\" as const;"
#guard (tsClass lendingProtocol "MemberS2").contains "receive(msg: Message): { label: \"Lent\"; msg: Message; body: Lent; next: MemberS3 } | { label: \"Waitlisted\"; msg: Message; body: Waitlisted; next: End }"
#guard (tsCode "protocol R (P, A, B, C) { join 2 of { wa: W from P to A; S from A to P cause wa; } and { wb: W from P to B; S from B to P cause wb; } and { wc: W from P to C; S from C to P cause wc; } Done at P; }").contains
  "return new Fork([new PS1(ep), new PS3(ep), new PS5(ep)] as [PS1, PS3, PS5], () => new PS7(ep), 2);"
#guard (tsCode "protocol A (C, S) { a: Ask from C to S; Reply from S to C cause a; b: Ask from C to S; Reply from S to C cause b; }").contains
  "sendReply(cause?: string, body?: Reply): "
#guard reason (skeleton ((leanArgs "protocol C (C, S) { q: Q from C to S; choice { SoldOut from S to C cause q; } or { soldOut from S to C cause q; } }").setObjVal! "language" (Json.str "typescript"))) ==
  "S: two methods of S1 would both be called sendSoldOut"
-- negative: two methods with one Python name, an unknown language
#guard reason (skel "protocol C (C, S) { q: Q from C to S; choice { SoldOut from S to C cause q; } or { Sold_out from S to C cause q; } }") ==
  "S: two methods of S1 would both be called send_sold_out"
#guard reason (skeleton ((leanArgs lendingProtocol).setObjVal! "language" (Json.str "cobol"))) ==
  "language cobol is not supported; use python or typescript"
-- negative: names reach the code only as identifiers and escaped literals, so a quote or a newline
-- in a «name» cannot end a string or start a statement
#guard (reason (skel "protocol I («x)\nimport os», B) { }")).contains "a role contains a line break or another control character"
#guard verdict (skel hostile) == "generated"
#guard !((code hostile).splitOn "\n").any (·.startsWith "import os")
#guard !((code hostile).splitOn "\n").any fun l => (l.dropWhile (· == ' ')).startsWith "import os"
#guard (code hostile).contains "class a_bS0(State):"
#guard (code hostile).contains "ep.send(\"x)\\\\nimport os\", \"Go\\\"\\\"\\\"!\""

#guard !((tsCode hostile).splitOn "\n").any fun l => (l.dropWhile (· == ' ')).startsWith "import os"
#guard (tsCode hostile).contains "ep.send(\"x)\\\\nimport os\", \"Go\\\"\\\"\\\"!\""

-- outcomes over the book's PlaceOrder (selfhost.mcp.logic.functions): every order ends one of three
-- ways, each possible; one AF per outcome would say one particular end is inevitable, and is false
#guard verdict (ctlOver "(outcomes (on Receipt) (on PaymentDeclined) (on SoldOut))") == "proved"
#guard verdict (ctlOver "(or (AF (on Receipt)) (AF (on PaymentDeclined)) (AF (on SoldOut)))") == "disproved"
#guard verdict (ctlOver "(outcomes (on Receipt) (on PaymentDeclined))") == "disproved"
-- the other functions over PlaceOrder: its next steps, its responses and its order
#guard verdict (ctlOver "(follows (on CreateOrder) (on Quote) (on SoldOut))") == "proved"
#guard verdict (ctlOver "(follows (on Charge) (on Charged) (on Declined))") == "proved"
#guard verdict (ctlOver "(leadsTo (on Pay) (or (on Receipt) (on PaymentDeclined)))") == "proved"
#guard verdict (ctlOver "(precedes (on Quote) (on Pay))") == "proved"
-- ATL over PlaceOrder (selfhost.logic.atl): a step is its sender's move. The Shop cannot force a
-- Receipt (the Bank may decline); Shop and Bank together can; the Shop can avoid any Charge (SoldOut);
-- the Bank cannot force SoldOut, and the Client cannot prevent a Charge
#guard verdict (ctlOver "(can (Shop) (eventually (on Receipt)))") == "disproved"
#guard verdict (ctlOver "(can (Shop Bank) (eventually (on Receipt)))") == "proved"
#guard verdict (ctlOver "(can (Shop) (never (on Charge)))") == "proved"
#guard verdict (ctlOver "(can (Bank) (eventually (on SoldOut)))") == "disproved"
#guard verdict (ctlOver "(can (Client) (never (on Charge)))") == "disproved"
#guard verdict (ctlOver "(can (Bank) (never (on Receipt)))") == "proved"
-- the abilities EARS translates (WHEN Pay, THE Bank SHALL be able to prevent Receipt), decided; a
-- coalition or knower that is no role is refused, naming it, never answered as a role with no moves
#guard verdict (ctlOver "(stronglyImplies (on Pay) (can (Bank) (never (on Receipt))))") == "proved"
#guard verdict (ctlOver "(stronglyImplies (on Pay) (can (Shop) (eventually (on Receipt))))") == "disproved"
#guard (match ctlOver "(can (Nobody) (eventually (on Receipt)))" with | .ok j => j.compress.contains "has no role Nobody" | .error e => e.contains "has no role Nobody")
#guard (match ctlOver "(knowsThat Nobody (on Receipt))" with | .ok j => j.compress.contains "has no role Nobody" | .error e => e.contains "has no role Nobody")
-- proved with the strategy (the Shop answers SoldOut), disproved with the run the others force (the
-- Bank declines)
#guard (field (ctlOver "(can (Shop) (never (on Charge)))") "evidence").getObjValD "kind" == Json.str "strategy"
#guard ((field (ctlOver "(can (Shop) (never (on Charge)))") "evidence").getObjValD "strategy").compress.contains "\"move\":{\"message\":\"SoldOut\""
#guard (field (ctlOver "(can (Shop) (eventually (on Receipt)))") "evidence").getObjValD "kind" == Json.str "counter-strategy"
#guard pathOf (ctlOver "(can (Shop) (eventually (on Receipt)))") |>.contains "Declined"
-- obligation and permission over breach messages (selfhost.logic.deontic): a shop that may log the
-- card to a Log before charging, the log marked breach
def leaky : String := "protocol Leaky (Client, Shop, Bank, Log) {\n  o: CreateOrder from Client to Shop;\n  choice {\n    q: Quote from Shop to Client cause o;\n    p: Pay from Client to Shop cause q;\n    choice {\n      c: Charge from Shop to Bank cause p;\n    } or {\n      l: LogCard from Shop to Log cause p breach;\n      c: Charge from Shop to Bank cause p;\n    }\n    choice {\n      d: Charged from Bank to Shop cause c;\n      Receipt from Shop to Client cause d;\n    } or {\n      x: Declined from Bank to Shop cause c;\n      PaymentDeclined from Shop to Client cause x;\n    }\n  } or {\n    SoldOut from Shop to Client cause o;\n  }\n}"
def leakyOver (f : String) : Except String Json := ctl (Json.mkObj [("lean", Json.str leaky), ("formula", Json.str f)])
#guard verdict (leakyOver "(permitted (on Receipt))") == "proved"
#guard verdict (leakyOver "(forbidden (on LogCard))") == "proved"
#guard verdict (leakyOver "(permitted (on LogCard))") == "disproved"
#guard verdict (leakyOver "(always (implies violated (on LogCard)))") == "proved"
#guard verdict (leakyOver "(obliged (or (on Receipt) (on PaymentDeclined) (on SoldOut)))") == "proved"
#guard verdict (leakyOver "(obliged (on Receipt))") == "disproved"
-- the mark changes no run: the same formulas without breach decide the same order
#guard verdict (leakyOver "(possibly (on LogCard))") == "proved"
#guard verdict (ctl (Json.mkObj [("lean", Json.str (leaky.replace " breach;" ";")), ("formula", Json.str "(forbidden (on LogCard))")])) == "disproved"
-- written back where it was
#guard (LeanFM.Session.Text.write (match LeanFM.Session.Text.readText leaky with | .ok (ds, _) => ds | .error _ => [])).contains "l: LogCard from Shop to Log cause p breach;"
-- knowsThat over PlaceOrder (selfhost.logic.knows-that): having paid, the Client cannot tell whether
-- the bank declined until the Shop says; the Shop knows the charge went through when it hears Charged
#guard verdict (ctlOver "(always (implies (on Declined) (not (knowsThat Client (on Declined)))))") == "proved"
#guard verdict (ctlOver "(always (implies (on Charged) (knowsThat Shop (on Charged))))") == "proved"
#guard verdict (ctlOver "(always (implies (on PaymentDeclined) (knowsThat Client (on PaymentDeclined))))") == "proved"
#guard ((field (ctlOver "(always (implies (on Charged) (knowsThat Client (on Charged))))") "evidence").getObjValAs? String "note").toOption.getD "" |>.startsWith "Client cannot tell the end of this path from state s4 after Pay"
#guard verdict (ctlOver "(precedes (on Pay) (on Quote))") == "disproved"
-- the JSON protocol form names its steps parallel and loop (selfhost.session.keywords)
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"par": [[{"msg": "X", "from": "A", "to": "B"}]]}]}"# "unknown step"
#guard rejects r#"{"roles": ["A", "B"], "steps": [{"rec": "L", "steps": [{"msg": "X", "from": "A", "to": "B"}, {"continue": "L"}]}]}"# "unknown step"
#guard verdict (call check (withProtocol r#"{"roles": ["A", "B"], "steps": [{"parallel": [[{"msg": "X", "from": "A", "to": "B"}], [{"msg": "Y", "from": "B", "to": "A"}]]}, {"loop": "L", "steps": [{"msg": "Z", "from": "A", "to": "B"}, {"continue": "L"}]}]}"#)) != "rejected"
-- words that read as English (selfhost.mcp.logic.words)
#guard verdict (ctlOver "(always (implies (on CreateOrder) (inevitably (or (on Receipt) (on PaymentDeclined) (on SoldOut)))))") == "proved"
#guard verdict (ctlOver "(allNext (on Quote))") == "disproved"
#guard verdict (ctlOver "(possibly (on SoldOut))") == "proved"
-- each faithful rule is also laid out for reading, beside its one-line formula (selfhost.session.ctl-scale)
#guard ruleRows.all fun r => let t := (field (.ok r) "sexprPretty").getStr?.toOption.getD ""; !t.contains "terminal" && !t.contains "(after "
#guard ruleRows.any fun r => ((field (.ok r) "sexprPretty").getStr?.toOption.getD "").contains "stop"
-- faithful rules print the atom as on, never after (selfhost.mcp.logic.on)
#guard ruleRows.all fun r => let t := (field (.ok r) "sexprPretty").getStr?.toOption.getD ""; !t.contains "(after " && !t.contains "terminal"
-- each typestate's rule is follows over states, and unfolds to the always/someNext/allNext rule it replaced
-- (selfhost.mcp.logic.state)
#guard (ruleRows.drop 1).all fun r => let t := (field (.ok r) "formula").getStr?.toOption.getD ""; t.startsWith "(transition " || t.startsWith "(final "
#guard (ruleRows.take 1).all fun r => (field (.ok r) "formula").getStr?.toOption == some "start"
#guard (ruleRows.drop 1).all fun r =>
  let old (a : LeanFM.Logic.Formula) (bs : List LeanFM.Logic.Formula) := LeanFM.Logic.Formula.unfold (.ag (.implies a (.and (bs.map .ex ++ [.ax (.or bs)]))))
  match LeanFM.Logic.parseFormula (Json.str ((field (.ok r) "formula").getStr?.toOption.getD "")) with
  | .ok f@(.transition a bs) => f.unfold == old a bs
  | .ok f@(.final m) => f.unfold == old (.state m true) [.state m true]
  | _ => false
#guard verdict (ctlOver "(transition Quote Pay)") == "proved"
#guard verdict (ctlOver "(transition Charge Charged Declined)") == "proved"
#guard verdict (ctlOver "(final Receipt)") == "proved"
#guard verdict (ctlOver "(transition start CreateOrder)") == "proved"
#guard verdict (ctlOver "(follows (state Quote) (state Pay))") == "proved"
#guard verdict (ctlOver "(follows (state Charge) (state Charged) (state Declined))") == "proved"
#guard verdict (ctlOver "(follows (state Quote) (state Pay stop))") == "disproved"
#guard verdict (ctlOver "(possibly (state Receipt stop))") == "proved"
#guard !ruleRows.isEmpty && ruleRows.all (fun r => (r.getObjValAs? String "sexprPretty").toOption.isSome)
-- session_ctl answers carry the indented reading (selfhost.mcp.logic.explain)
#guard ((field (ctlOver "(leadsTo (on Pay) (on Charge))") "readingIndented").getStr?.toOption.getD "").startsWith "it is possible that eventually:"

-- hidden state per message name (selfhost.session.bits)
#guard (List.range 6 |>.drop 1 |>.map LeanFM.SessionCtl.Faithful.bitsFor) == [0, 1, 2, 2, 3]
#guard (bitsRows retryText).contains ("Ask", 3, 2) && (bitsRows retryText).contains ("Busy", 3, 2)
#guard (bitsRows retryText).all fun (n, _, b) => n == "Ask" || n == "Busy" || b == 0
#guard (bitsRows retryText).any (·.1 == "start") && (bitsRows retryText).any (·.1 == "GiveUp") && (bitsRows retryText).any (·.1 == "Ok")
#guard hiddenOf retryText == 2
#guard hiddenOf ordersProtocol == 0
#guard ((field (ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("faithful", Json.str "rules")])) "reading").getStr?.toOption.getD "").contains "no hidden state"

-- a proof that leans on a condition that never happens is vacuous, not proved (selfhost.mcp.logic.vacuity)
#guard verdict (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") == "vacuous"
#guard (reason (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") == "") &&
  (((field (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") "reading").getStr?.toOption.getD "").startsWith "Assuming no message is lost and no role crashes: PlaceOrder: proved only because (Quote was just delivered and Pay was just delivered) never happens")
#guard (((field (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") "vacuousParts").getArr?).toOption.getD #[]).size == 1
#guard verdict (ctlOver "(precedes (on Quote) (and (on Pay) (on Quote)))") == "vacuous"
#guard verdict (ctlOver "(always (implies (on Pay) (inevitably (or (on Receipt) (on PaymentDeclined)))))") == "proved"
#guard verdict (ctlOver "(and (always (implies (and (on Quote) (on Pay)) (on Receipt))) (always (on Quote)))") == "disproved"
#guard verdict (ctlOver "(not (implies (and (on Quote) (on Pay)) (on Receipt)))") != "vacuous"

-- ifEver: a condition allowed never to happen is no vacuity, and is said (selfhost.mcp.logic.vacuity)
#guard verdict (ctlOver "(always (ifEver (and (on Quote) (on Pay)) (on Receipt)))") == "proved"
#guard ((field (ctlOver "(always (ifEver (and (on Quote) (on Pay)) (on Receipt)))") "reading").getStr?.toOption.getD "").endsWith "(Quote was just delivered and Pay was just delivered) never happens)"
#guard (((field (ctlOver "(always (ifEver (and (on Quote) (on Pay)) (on Receipt)))") "neverHappens").getArr?).toOption.getD #[]).size == 1
#guard verdict (ctlOver "(always (ifEver (on Pay) (on Quote)))") == "disproved"

-- event lines in an ordinary log (selfhost.session.event-log)
#guard verdict (logConform pingLog) == "conforms"
#guard (field (logConform pingLog) "logOtherLines") == toJson (2 : Nat) && (field (logConform pingLog) "logEventLines") == toJson (2 : Nat)
-- the same two lines in the opposite order: order comes from the events, not the file
#guard verdict (logConform reversedLog) == "conforms"
-- a line that begins with the tag but is not JSON is refused, naming its line
#guard ((reason (logConform "ok\nfine\n{\"type\":\"leanFM\",not json\n")).splitOn "line 3").length > 1
-- a payload that would pass the bound is cut and marked, the line staying under 4096 bytes
#guard bigLine.utf8ByteSize < 4096 && (bigLine.splitOn "truncated").length > 1 && bigLine.startsWith "{\"type\":\"leanFM\","

-- a log of one JSON object per line: objects with type leanFM are events, wherever the marker stands; other JSON is ignored
#guard verdict (logConform jsonlLog) == "conforms" && (field (logConform jsonlLog) "logOtherLines") == toJson (1 : Nat)

-- a log of several protocols: each check takes its own protocol's events and counts the others
#guard verdict (logConform namedPingLog) == "conforms" && field (logConform namedPingLog) "logOtherProtocolEvents" == toJson (1 : Nat)
-- none of the events is the main protocol's: never conforms over nothing (selfhost.session.event-log)
-- the last protocol of a text is its main one: Main here
#guard verdict (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) == "conforms" &&
  field (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) "logProtocolChosen" == Json.str "Side" &&
  field (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) "logEventLines" == toJson (2 : Nat)
-- several protocols, none the main one: refused, naming each and its count
#guard ((reason (twoConform mixedLog)).splitOn "none of the log's 2 events is Main's; they are Side (1), Third (1); pass protocolName").length > 1
-- one protocol the text does not define: refused, naming it
#guard ((reason (twoConform ((sideLine "n1" "s1").replace "\"Side\"" "\"Elsewhere\""))).splitOn "their protocol Elsewhere is not defined in this text").length > 1
-- protocolName given: checked as asked, nothing chosen
#guard field (conform (Json.mkObj [("lean", Json.str twoText), ("protocolName", "Side"), ("log", Json.str (sideLine "n1" "s1"))])) "logProtocolChosen" == Json.null

-- logs are read by lines: a window, nextLine to poll from, and sessions cut by the window's start left out
#guard verdict (windowConform 1 none) == "conforms" && field (windowConform 1 none) "logLines" == toJson (4 : Nat)
#guard field (windowConform 1 (some 2)) "nextLine" == toJson (3 : Nat) && field (windowConform 1 (some 2)) "logEventLines" == toJson (2 : Nat)
-- from line 3: both Pongs answer Pings before the window, so both sessions began before it and are left out
#guard field (windowConform 3 none) "sessionsBeganBeforeWindow" == toJson (2 : Nat) && field (windowConform 3 none) "nextLine" == toJson (5 : Nat)
-- a cause in another protocol of the log, inside the window, does not cut the session; negative: before the window it does
def crossLog := "{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"x0\",\"session\":\"x\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"o1\",\"session\":\"s\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"protocol\":\"PingPong\",\"id\":\"a1\",\"session\":\"s\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\",\"cause\":\"o1\"}\n{\"type\":\"leanFM\",\"protocol\":\"PingPong\",\"id\":\"a2\",\"session\":\"s\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"a1\"}\n"
def crossConform (fromLine : Nat) : Except String Json :=
  conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str crossLog), ("fromLine", toJson fromLine)])
#guard field (crossConform 2) "sessionsBeganBeforeWindow" == toJson (0 : Nat) && verdict (crossConform 2) == "conforms"
#guard field (crossConform 3) "sessionsBeganBeforeWindow" == toJson (1 : Nat)
#guard verdict (crossConform 1) == "conforms" && field (crossConform 1) "crossProtocolLinks" == toJson (1 : Nat)
-- negative: a cause naming no event of the log at all is still a violation
#guard verdict (conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str (crossLog.replace "\"cause\":\"o1\"" "\"cause\":\"nowhere\""))])) == "violates"
#guard ((reason (conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str twoSessionLog), ("fromLine", toJson (0 : Nat))]))).splitOn "fromLine").length > 1

end LeanFM.SessionToolsTests
