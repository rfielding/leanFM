import LeanFM.SessionTools
import LeanFM.Session.SessionTests
import LeanFM.Signal

/-! Tests for the MCP session tools (clause selfhost.mcp.session.tools). Built with the library, so
`lake build` runs every `#guard`. -/

namespace LeanFM.SessionToolsTests
open Lean LeanFM.SessionTools

def parse! (s : String) : Json := (Json.parse s).toOption.getD Json.null

def call (f : Json → Except String Json) (s : String) : Except String Json := f (parse! s)

def verdict (r : Except String Json) : String :=
  match r with
  | .ok j => (j.getObjValAs? String "verdict").toOption.getD "?"
  | .error _ => "rejected"

def reason (r : Except String Json) : String := match r with | .error e => e | .ok _ => ""

def field (r : Except String Json) (k : String) : Json :=
  match r with | .ok j => j.getObjValD k | .error _ => Json.null

def strs (j : Json) : List String :=
  match j with | .arr a => a.toList.filterMap (·.getStr?.toOption) | _ => []

/-- The reference's example protocol: the documentation's own JSON is what the test checks. -/
def placeOrder : String := ((reference.splitOn "```json\n")[1]!.splitOn "\n```")[0]!

def withProtocol (p : String) (extra : String := "") : String :=
  "{\"protocol\": " ++ p ++ extra ++ "}"

-- the documented example checks ok, with the client's typestate and the calls tree
def po := call check (withProtocol placeOrder)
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
#guard ((field po "diagram").getObjValD "shapes").compress.contains "[Shop decides]"
-- every answer echoes the protocol it checked, so the view can edit it
#guard (field po "protocol").compress == (parse! placeOrder).compress
#guard (field (call diagram (withProtocol placeOrder)) "protocol").compress == (parse! placeOrder).compress
-- the same arguments give the same answer
#guard (call check (withProtocol placeOrder)).toOption.map (·.compress) == po.toOption.map (·.compress)

-- the core rules report what SessionTests reports for the Lean versions
def race := call check (withProtocol r#"{"roles": ["Sender", "Receiver"], "steps": [
  {"loop": "Block", "steps": [
    {"msg": "Data", "id": "d", "from": "Sender", "to": "Receiver"},
    {"choice": [
      [{"event": "Timeout", "at": "Sender"}, {"continue": "Block"}],
      [{"msg": "Ack", "from": "Receiver", "to": "Sender", "cause": "d"}, {"continue": "Block"}]]}]}]}"#)
#guard verdict race == "issues"
#guard strs (field race "issues") ==
  ["no single role decides a choice, so it is a race: Sender starts Timeout; Receiver starts Ack"]

def hold := call check (withProtocol r#"{"roles": ["Client", "Shop", "Bank"], "steps": [
  {"msg": "Hold", "id": "h", "from": "Client", "to": "Bank"},
  {"msg": "Order", "id": "o", "from": "Client", "to": "Shop"},
  {"choice": [
    [{"msg": "Quote", "id": "q", "from": "Shop", "to": "Client", "cause": "o"},
     {"msg": "Pay", "id": "p", "from": "Client", "to": "Bank", "cause": "q"}],
    [{"msg": "SoldOut", "from": "Shop", "to": "Client", "cause": "o"}]]}]}"#)
#guard strs (field hold "issues") == ["Bank cannot tell which branch Shop chose"]
#guard (((field hold "projections").getObjValD "Bank").getObjValAs? String "error").toOption ==
  some "Bank cannot tell which branch Shop chose"

def borrowed := call check (withProtocol r#"{"roles": ["Client", "Shop", "Bank"], "steps": [
  {"msg": "Order", "id": "o", "from": "Client", "to": "Shop"},
  {"msg": "Paid", "from": "Bank", "to": "Shop", "cause": "o"}]}"#)
#guard (strs (field borrowed "issues")).contains "Paid: Bank never saw o"

-- with mayCall every channel is HTTP: Paid answers the client's call but goes to the shop
def purchase : String := r#"{"roles": ["Client", "Shop", "Bank"],
  "types": [{"name": "Quote", "fields": ["price : Nat"]}, {"name": "Pay", "fields": ["amount : Nat"]}], "steps": [
  {"msg": "Order", "id": "o", "from": "Client", "to": "Shop"},
  {"choice": [
    [{"msg": "Quote", "id": "q", "from": "Shop", "to": "Client", "cause": "o"},
     {"msg": "Pay", "id": "p", "from": "Client", "to": "Bank", "cause": "q", "where": "p.amount = q.price"},
     {"msg": "Paid", "from": "Bank", "to": "Shop", "cause": "p"},
     {"msg": "Shipped", "from": "Shop", "to": "Client"}],
    [{"msg": "SoldOut", "from": "Shop", "to": "Client", "cause": "o"}]]}]}"#
def http := call check (withProtocol purchase r#", "mayCall": [["Client", "Shop"], ["Client", "Bank"], ["Shop", "Bank"]]"#)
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
def rejects (p : String) (needle : String) : Bool :=
  let r := call check (withProtocol p)
  verdict r == "rejected" && (reason r).contains needle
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
def manyRoles : String := "{\"roles\": [" ++ ",".intercalate ((List.range 13).map fun i => s!"\"R{i}\"") ++ "], \"steps\": []}"
#guard rejects manyRoles "at most 12 roles"
def manySteps : String := "{\"roles\": [\"A\", \"B\"], \"steps\": [" ++
  ",".intercalate ((List.range 201).map fun _ => "{\"msg\": \"X\", \"from\": \"A\", \"to\": \"B\"}") ++ "]}"
#guard rejects manySteps "more than 200 steps"
def deep : Nat → String
  | 0 => "[]"
  | n + 1 => "[{\"parallel\": [" ++ deep n ++ "]}]"
#guard rejects ("{\"roles\": [\"A\"], \"steps\": " ++ deep 30 ++ "}") "nested more than 24 deep"

-- a simulation is bounded, deterministic, and fits the result limit, saying what it left out
def sim (extra : String) := call simulate (withProtocol placeOrder extra)
#guard verdict (sim r#", "seed": 7, "instances": 20"#) == "generated"
#guard (field (sim r#", "seed": 7, "instances": 20"#) "sessions") == toJson 20
#guard (sim r#", "seed": 7"#).toOption.map (·.compress) == (sim r#", "seed": 7"#).toOption.map (·.compress)
#guard verdict (sim r#", "instances": 201"#) == "rejected"
-- GoServer's lobby loop ends at sign-out; a game runs as a session of its own beside the lobby, so
-- some runs start a game and finish it, and for some seeds the server asks the bot to play
def goSim (seed : Nat) : String :=
  ((simulate (Json.mkObj [("example", "goserver"), ("instances", toJson (10 : Nat)), ("seed", toJson seed)])).toOption.map
    fun j => (j.getObjValD "events").compress).getD ""
#guard (List.range 8).any fun s => (goSim (s + 1)).contains "\"label\":\"Finished\""
#guard (List.range 8).all fun s => (goSim (s + 1)).contains "\"label\":\"IssueSession\""
#guard (List.range 8).any fun s => (goSim (s + 1)).contains "\"src\":\"Bot\""
-- each simulated GoServer message carries example fields that satisfy its where clause: the
-- requests carry a person's sessionId, and the stream, fed back with its fields, conforms
def goEvents (seed : Nat) : Json :=
  ((simulate (Json.mkObj [("example", "goserver"), ("instances", toJson (10 : Nat)), ("seed", toJson seed)])).toOption.map
    (·.getObjValD "events")).getD Json.null
#guard (goEvents 1).compress.contains "\"sessionId\":\"sess-1\""
#guard (goEvents 1).compress.contains "\"fields\":{"
-- every stream small enough to send back conforms (conform itself refuses arguments over 64 KiB, and
-- that refusal is what decides which streams fit), and most streams fit
def goAnswer (s : Nat) : String := match conform (Json.mkObj [("example", "goserver"), ("events", goEvents s)]) with
  | .ok j => (j.getObjValAs? String "verdict").toOption.getD "?"
  | .error e => e
def goFits : List Nat := ((List.range 6).map (· + 1)).filter fun s => !(goAnswer s).startsWith "arguments exceed"
#guard goFits.length ≥ 3
#guard goFits.all fun s => goAnswer s == "conforms"
-- a where clause that is not equalities leaves the stream without fields rather than inventing them
def ltText : String := "structure Ask where\n  n : Nat\n  deriving TypeName\nstructure Tell where\n  n : Nat\n  deriving TypeName\nprotocol Lt (A, B) {\n  q: Ask from A to B;\n  t: Tell from B to A cause q where t.n > q.n;\n}\n"
#guard !((simulate (Json.mkObj [("lean", Json.str ltText)])).toOption.map (·.compress.contains "\"fields\"")).getD true
#guard verdict (sim r#", "maxEvents": 601"#) == "rejected"
def big := sim r#", "seed": 3, "instances": 200, "maxEvents": 600, "spread": 400"#
#guard (big.toOption.map (·.compress.length)).getD 0 ≤ limits.maxResult
#guard !(strs (field big "omitted")).isEmpty || (big.toOption.map (·.compress.length)).getD 0 ≤ limits.maxResult

-- the light theme is a real theme
#guard ((field (call diagram (withProtocol placeOrder r#", "theme": "light""#)) "svg").getStr?.toOption.getD "").contains "#ffffff"

-- LeanFM's own MCP Apps handshake, specified with the session tools (examples/sessions)
def mcpApps : String := include_str "../examples/sessions/McpAppsToolCall.json"
def mcpAppsCheck := call check (withProtocol mcpApps)
#guard verdict mcpAppsCheck == "ok"
-- the view's acknowledgement answers the host's context, so it is its own call, not part of ui/initialize
#guard ((field mcpAppsCheck "callsText").getStr?.toOption.getD "").contains "Initialized  View -> Host\n  returns no reply"

/-! ## Lean protocol text (the main input) -/

open LeanFM.Session in
/-- The text parser and the `protocol` command agree: the same diagram, issues and projections. -/
def agrees {R : Type} [DecidableEq R] [ToString R] (text : String) (g : Global R) (roles : List R) : Bool :=
  -- the message types the purchases' conditions read; types do not change the global type
  let types := "structure Quote where price : Nat\nstructure Pay where amount : Nat\nstructure Receipt where amount : Nat\nstructure Confirm where amount : Nat\n"
  match LeanFM.Session.Text.parse (types ++ text) with
  | .error _ => false
  | .ok p =>
    p.roles == roles.map toString &&
    p.global.diagram p.roles == g.diagram roles &&
    p.global.issues p.roles == g.issues roles &&
    (p.roles.zip roles).all fun (s, r) =>
      ((p.global.project s).toOption.map Local.render) == ((g.project r).toOption.map Local.render)

open LeanFM.Session.SessionTests in
#guard agrees "protocol Purchase (Client, Shop, Bank) {
  o: Order from Client to Shop;
  choice {
    q: Quote from Shop to Client cause o;
    p: Pay   from Client to Bank cause q where p.amount = q.price;
       Paid  from Bank to Shop cause p;
       Shipped from Shop to Client;
  } or {
       SoldOut from Shop to Client cause o;
  }
}" LeanFM.Session.SessionTests.purchase roles3

open LeanFM.Session.SessionTests in
#guard agrees "-- the receiver decides whether the block repeats
protocol Transfer (Sender, Receiver) {
  loop Block {
    d: Data from Sender to Receiver;
    choice {
      Ack from Receiver to Sender cause d;
      continue Block;
    } or {
      LastAck from Receiver to Sender cause d;
    }
  }
}" transfer [.sender, .receiver]

open LeanFM.Session.SessionTests in
#guard agrees "protocol TransferWithTimer (Sender, Receiver) {
  loop Block {
    d: Data from Sender to Receiver;
    choice {
      Timeout at Sender;
      continue Block;
    } or {
      Ack from Receiver to Sender cause d;
      continue Block;
    }
  }
}" (TransferWithTimer Role.sender Role.receiver) [.sender, .receiver]

open LeanFM.Session.SessionTests in
#guard agrees "/-- Two of three replicas store the write. -/
protocol Replicate (P, A, B, C) {
  join 2 of {
    wa: Write from P to A; Stored from A to P cause wa;
  } and {
    wb: Write from P to B; Stored from B to P cause wb;
  } and {
    wc: Write from P to C; Stored from C to P cause wc;
  }
}
protocol ReplicatedOrder (Client, Primary, R1, R2, R3) {
  o: Order from Client to Primary;
  include Replicate Primary R1 R2 R3;
  Done from Primary to Client cause o;
}" replicatedOrder [.client, .primary, .r1, .r2, .r3]

open LeanFM.Session.SessionTests in
#guard agrees "protocol PurchaseHttp (Client, Shop, Bank) {
  o: Order from Client to Shop;
  choice {
    q: Quote   from Shop to Client cause o;
    p: Pay     from Client to Bank cause q where p.amount = q.price;
    r: Receipt from Bank to Client cause p;
    c: Confirm from Client to Shop cause r where c.amount = r.amount;
    v: Verify  from Shop to Bank cause c;
    w: Paid    from Bank to Shop cause v;
       Shipped from Shop to Client cause w;
  } or {
       SoldOut from Shop to Client cause o;
  }
}" (PurchaseHttp Role.client Role.shop Role.bank) roles3

open LeanFM.Session.SessionTests in
#guard agrees "protocol Serve (Client, Shop) {
  sessions {
    g: Get from Client to Shop;
       Page from Shop to Client cause g;
  }
}" (Serve Role.client Role.shop) [.client, .shop]

-- the reference's Lean example checks ok through the tool, and the answer echoes the text
def leanExample : String := ((reference.splitOn "```lean\n")[1]!.splitOn "\n```")[0]!
def leanArgs (t : String) : Json := Json.mkObj [("lean", Json.str t)]
def lo := check (leanArgs leanExample)
#guard verdict lo == "ok"
#guard (field lo "lean").getStr?.toOption == some leanExample
-- the Lean example and the JSON example are the same protocol
#guard (field lo "diagram").compress == (field po "diagram").compress
#guard (field lo "callsText").compress == (field po "callsText").compress
-- a JSON protocol is answered with the same protocol as text, which reads back to the same diagram
#guard match (field po "lean").getStr? with
  | .ok t => (field (check (leanArgs t)) "diagram").compress == (field po "diagram").compress
  | .error _ => false

-- errors give the line and column, and nothing is guessed
def leanRejects (t : String) (needle : String) : Bool :=
  let r := check (leanArgs t)
  verdict r == "rejected" && (reason r).contains needle
#guard leanRejects "protocol P (A, B) {\n  X from A to C;\n}" "C is not one of the roles"
#guard leanRejects "protocol P (A, B) {\n  X from A to B\n}" "line 3, column 1: expected ';'"
#guard leanRejects "protocol P (A, B) {\n  X from A to B;\n" "line 3, column 1: unexpected end of input; expected '}'"
#guard leanRejects "/- never closed\nprotocol P (A) { }" "unterminated comment"
#guard leanRejects "protocol P (A, B) { X from A to B route \"open; }" "unterminated string literal"
#guard leanRejects "protocol P (A, B) { loop L { X from A to B; } continue L; }" "continue L is not inside loop L"
#guard leanRejects "protocol P (A, B) { loop L { continue L; X from A to B; } }" "must be the last statement"
#guard leanRejects "protocol P (A, B) { include Q A B; }" "no protocol Q is defined before this one"
#guard leanRejects "protocol Q (A) { X at A; }\nprotocol P (A, B) { include Q A B; }" "include Q needs 1 roles, not 2"
#guard leanRejects "protocol P (A, A) { }" "role names must be distinct"
#guard leanRejects "protocol P (A, B) { join 3 of { X from A to B; } and { Y from B to A; } }" "out of range"
-- text is never elaborated: Lean commands are not protocol syntax, so they are an error, not run
#guard leanRejects "#eval IO.Process.exit 1\nprotocol P (A) { X at A; }" "line 1, column 1: expected structure, protocol, require, system, deployment, requirements or implementation"
#guard leanRejects "protocol P (A, B) { X from A to B where (IO.Process.exit 1; }" "expected a where condition ending with ';'"
-- a where condition is text, shown as written
#guard ((field (diagram (leanArgs "structure X where n : Nat\nprotocol P (A, B) { p: X from A to B where p.n <  3   && true; }")) "svg").getStr?.toOption.getD "").contains "[p.n &lt; 3 &amp;&amp; true]"
-- names with spaces, comments everywhere
#guard verdict (check (leanArgs "protocol «Two Words» («The Client», Shop) { -- hello\n  /- a /- nested -/ comment -/\n  «Place Order» from «The Client» to Shop; }")) == "ok"
-- the limits hold for text too
#guard leanRejects ("protocol P (A, B) {" ++ String.join ((List.range 201).map fun _ => " X from A to B;") ++ " }") "more than 200 steps"
#guard leanRejects ("protocol P (" ++ ", ".intercalate ((List.range 13).map fun i => s!"R{i}") ++ ") { }") "at most 12 roles"

/-! ## session_conform -/

-- session_simulate's events, fed back unchanged, conform; the PlaceOrder stream has 20 sessions
def simOut := (simulate ((leanArgs leanExample).setObjVal! "instances" (toJson 20) |>.setObjVal! "seed" (toJson 4))).toOption.get!
def simEvents : Json := simOut.getObjValD "events"
def conformArgs (evs : Json) : Json := (leanArgs leanExample).setObjVal! "events" evs
#guard verdict (conform (conformArgs simEvents)) == "conforms"
#guard ((field (conform (conformArgs simEvents)) "reading").getStr?.toOption.getD "").contains "in 20 sessions follow the protocol"
-- a log in the documented shape, with string ids and from/to
def goodLog : String := r#"[
  {"id": "e1", "session": "s1", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e2", "session": "s1", "from": "Shop", "to": "Client", "label": "SoldOut", "cause": "e1"},
  {"id": "e3", "session": "s2", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e4", "session": "s2", "from": "Shop", "to": "Client", "label": "Quote", "cause": "e3"}]"#
#guard verdict (conform (conformArgs (parse! goodLog))) == "violates"
#guard (strs (field (conform (conformArgs (parse! goodLog))) "issues")).head? ==
  some "session s2, event e4: the session stops early; the protocol still expects Pay from Client to Shop"
#guard verdict (conform ((conformArgs (parse! goodLog)).setObjVal! "allowIncomplete" (toJson true))) == "conforms"
-- a bug in the implementation: the shop charges the bank before the client pays
def badLog : String := r#"[
  {"id": "e1", "session": "s1", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e2", "session": "s1", "from": "Shop", "to": "Client", "label": "Quote", "cause": "e1"},
  {"id": "e3", "session": "s1", "from": "Shop", "to": "Bank", "label": "Charge", "cause": "e2"}]"#
#guard (strs (field (conform (conformArgs (parse! badLog))) "issues")).head? ==
  some "session s1, event e3: Charge from Shop to Bank is not allowed here; the protocol allows Pay from Client to Shop"
-- malformed logs are rejected, not guessed
#guard (reason (conform (conformArgs (parse! r#"[{"id": "e1", "from": "Client", "to": "Shop"}]"#)))).contains "has no label"
#guard (reason (conform (conformArgs (Json.str "nope")))).contains "events must be an array"

/-! ## The worked example: examples/vibecode/lending

A protocol, the module session_skeleton generates from it (lending_protocol.py), a service built on
that module (lending.py), and two logs it wrote: the correct Desk conforms; the Desk with the bug
(it lends a returned copy on an approved hold, going around its typestate to do it) runs without
error on its own, and session_conform names the event where it breaks the protocol. Regenerate
with session_skeleton, then `python3 lending.py > log.json` and `--bug > bug-log.json`. -/

def lendingProtocol : String := include_str "../examples/vibecode/lending/Lending.protocol"
def lendingArgs (log : String) : Json := (leanArgs lendingProtocol).setObjVal! "events" (parse! log)
#guard verdict (check (leanArgs lendingProtocol)) == "ok"
-- the README's picture is the generated diagram of the current protocol, not a drawing. A copy may
-- carry a provenance manifest (C2PA content credentials, added when a file is delivered); that one
-- metadata element is set aside and everything drawn is compared exactly
def withoutProvenance (svg : String) : String :=
  let s := svg.replace " xmlns:c2pa=\"http://c2pa.org/manifest\"" ""
  match s.splitOn "<metadata>" with
  | [before, rest] => match rest.splitOn "</metadata>" with
    | [_, after] => before ++ after
    | _ => s
  | _ => s
#guard (field (diagram ((leanArgs lendingProtocol).setObjVal! "theme" (Json.str "dark"))) "svg").getStr?.toOption ==
  some (withoutProvenance (include_str "../examples/vibecode/lending/Lending.svg"))
-- negative: only the metadata goes; a change to the drawing still shows
#guard withoutProvenance "<svg xmlns:c2pa=\"http://c2pa.org/manifest\"><metadata>m</metadata><text>A</text></svg>" == "<svg><text>A</text></svg>"
#guard withoutProvenance "<svg><text>A</text></svg>" != "<svg><text>B</text></svg>"
#guard withoutProvenance "<svg><metadata>1</metadata><metadata>2</metadata></svg>" == "<svg><metadata>1</metadata><metadata>2</metadata></svg>"
#guard verdict (conform (lendingArgs (include_str "../examples/vibecode/lending/log.json"))) == "conforms"
#guard ((field (conform (lendingArgs (include_str "../examples/vibecode/lending/log.json"))) "reading").getStr?.toOption.getD "").contains
  "80 events in 20 sessions follow the protocol"
#guard verdict (conform (lendingArgs (include_str "../examples/vibecode/lending/bug-log.json"))) == "violates"
#guard strs (field (conform (lendingArgs (include_str "../examples/vibecode/lending/bug-log.json"))) "issues") ==
  [ "session 5, event 5.Desk.2: Lent from Desk to Member is not allowed here; the protocol allows Waitlisted from Desk to Member"
  , "session 12, event 12.Desk.2: Lent from Desk to Member is not allowed here; the protocol allows Waitlisted from Desk to Member" ]

-- the checked-in module is what session_skeleton generates from the current protocol
#guard (field (skeleton (leanArgs lendingProtocol)) "code").getStr?.toOption ==
  some (include_str "../examples/vibecode/lending/lending_protocol.py")

-- and the TypeScript module, which the example type-checks (npm run check)
#guard (field (skeleton ((leanArgs lendingProtocol).setObjVal! "language" (Json.str "typescript"))) "code").getStr?.toOption ==
  some (include_str "../examples/vibecode/lending/lending_protocol.ts")

/-! ## session_next -/

def walk (evs : String) : Except String Json := next ((leanArgs lendingProtocol).setObjVal! "events" (parse! evs))
def nextOf (r : Except String Json) : String := (field r "next").compress
-- from the start only the member may act
#guard verdict (next (leanArgs lendingProtocol)) == "running"
#guard nextOf (next (leanArgs lendingProtocol)) == "[{\"from\":\"Member\",\"label\":\"Borrow\",\"to\":\"Desk\"}]"
-- the steps are in the report, which goes into the text a model reads
#guard (field (next (leanArgs lendingProtocol)) "report").getStr?.toOption == some "- Borrow from Member to Desk"
-- after Borrow the Desk chooses, and both steps name the Borrow as their cause
#guard nextOf (walk r#"[{"id":"w1","from":"Member","to":"Desk","label":"Borrow"}]"#) ==
  "[{\"cause\":\"w1\",\"from\":\"Desk\",\"label\":\"Lent\",\"to\":\"Member\"},{\"cause\":\"w1\",\"from\":\"Desk\",\"label\":\"Hold\",\"to\":\"Librarian\"}]"
-- a whole session ends there
def fullWalk : String := r#"[{"id":"w1","from":"Member","to":"Desk","label":"Borrow"},
  {"id":"w2","from":"Desk","to":"Librarian","label":"Hold","cause":"w1"},
  {"id":"w3","from":"Librarian","to":"Desk","label":"Denied","cause":"w2"},
  {"id":"w4","from":"Desk","to":"Member","label":"Refused","cause":"w1"}]"#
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

/-! ## HTTP: every request gets a response -/

def httpCheck (t : String) (pairs : String) (extra : List (String × Json) := []) : Except String Json :=
  check (extra.foldl (fun j (k, v) => j.setObjVal! k v) ((leanArgs t).setObjVal! "mayCall" (parse! pairs)))
-- the first draft of two-factor login: the code's answers are caused by the login request, so the
-- request carrying the code is never answered
def loginDraft : String := "protocol Login (User, App) { p: Password from User to App; e: EnterCode from User to App; Welcome from App to User cause p; }"
#guard strs (field (httpCheck loginDraft "[[\"User\",\"App\"]]") "httpCuts") == ["EnterCode (e) from User to App never gets a response"]
-- a request made before a loop and answered after it is not reported by a run that goes round again
#guard strs (field (httpCheck "protocol P (C, S) { o: Order from C to S; loop W { choice { Busy at S; continue W; } or { Ready at S; } } Done from S to C cause o; }" "[[\"C\",\"S\"]]") "httpCuts") == []
-- notHttp: a text message is not an HTTP request, so it needs no response and no permission
def withText : String := "protocol L (User, App, Sms) { p: Password from User to App; s: Send from App to Sms; Sent from Sms to App cause s; Text from Sms to User; Ok from App to User cause p; }"
#guard strs (field (httpCheck withText "[[\"User\",\"App\"],[\"App\",\"Sms\"]]") "httpCuts") ==
  ["Text is a request from Sms to User, which Sms may not call", "Text from Sms to User never gets a response"]
#guard strs (field (httpCheck withText "[[\"User\",\"App\"],[\"App\",\"Sms\"]]" [("notHttp", parse! "[[\"Sms\",\"User\"]]")]) "httpCuts") == []
#guard reason (httpCheck withText "[[\"User\",\"App\"]]" [("notHttp", parse! "[\"Sms\"]")]) == "notHttp must be an array of [role, role] pairs"

/-! ## Diagram layout found by using the tools: captions and label room -/

def loginLoop : String := "protocol Login (User, App, Auth, Sms) { p: Password from User to App; c: CheckPassword from App to Auth cause p route \"POST /auth/password\"; s: SendCode from Auth to Sms; Text from Sms to User; loop Try { e: EnterCode from User to App; v: VerifyCode from App to Auth cause e; choice { Valid from Auth to App cause v; Welcome from App to User cause e; } or { Invalid from Auth to App cause v; TryAgain from App to User cause e; continue Try; } } }"
def loginSvg : String := ((field (diagram (leanArgs loginLoop)) "svg").getStr?.toOption).getD ""
-- a choice is captioned with the role that decides
#guard loginSvg.contains "[Auth decides]"
-- "c: CheckPassword · POST /auth/password" is 38 characters: lifelines move apart to fit it
#guard loginSvg.startsWith "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"1086\""
-- short labels keep the narrowest spacing
#guard ((field (diagram (leanArgs "protocol P (A, B) { Hi from A to B; }")) "svg").getStr?.toOption.getD "").startsWith "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"360\""

/-! ## Services: roles that take part only in nested sessions blocks -/

def loginProtocol : String := include_str "../examples/vibecode/login/Login.protocol"
def loginHttp : Except String Json := check ((leanArgs loginProtocol).setObjVal! "mayCall"
  (parse! "[[\"User\",\"App\"],[\"App\",\"Auth\"],[\"Auth\",\"Sms\"]]") |>.setObjVal! "notHttp" (parse! "[[\"Sms\",\"User\"]]"))
-- the two-factor login from the dogfooding session checks clean, HTTP included
#guard verdict loginHttp == "ok"
-- Sms serves its own sessions: it never sees the login's choices, so nothing asks it to tell them apart
def localOf (r : Except String Json) (role : String) : String :=
  (((field r "projections").getObjValD role).getObjValAs? String "local").toOption.getD ""
#guard localOf loginHttp "Sms" == "sessions {\n  receive SendCode from Auth;\n  send Queued to Auth;\n  send Text to User;\n}"
-- the roles of the login keep the sub-sessions where they happen
#guard (localOf loginHttp "Auth").contains "    sessions {\n      send SendCode to Sms;\n      receive Queued from Sms;\n    }"
-- without the nested blocks, the same Sms would have to follow the retry loop, and cannot
def loginInline : String := loginProtocol.replace "sessions { s: SendCode from Auth to Sms; Queued from Sms to Auth cause s status 202; Text from Sms to User; }" "s: SendCode from Auth to Sms; Queued from Sms to Auth cause s status 202; Text from Sms to User;"
#guard (strs (field (check (leanArgs loginInline)) "issues")).any (·.startsWith "Sms cannot tell which branch")
-- a service with two kinds of session tells them apart by the first message
def mailer : String := "protocol Accounts (User, App, Mail) { sessions { choice { Join from User to App; sessions { Welcome from App to Mail; } } or { Forgot from User to App; sessions { Reset from App to Mail; Link from Mail to User; } } } }"
#guard localOf (check (leanArgs mailer)) "Mail" == "sessions {\n  offer {\n    receive Welcome from App;\n  } or {\n    receive Reset from App;\n    send Link to User;\n  }\n}"
-- negative: two kinds that start alike cannot be told apart
#guard (strs (field (check (leanArgs (mailer.replace "Reset from App to Mail" "Welcome from App to Mail"))) "issues")).contains
  "Mail serves sessions that it cannot tell apart from their first message"
-- simulated logins with their text-message sessions conform, each sub-session checked against its block
def loginSim : Json := ((simulate ((leanArgs loginProtocol).setObjVal! "instances" (toJson 6) |>.setObjVal! "seed" (toJson 4))).toOption.get!).getObjValD "events"
#guard verdict (conform ((leanArgs loginProtocol).setObjVal! "events" loginSim)) == "conforms"
-- negative: a text-message session that skips the gateway's answer is reported
#guard verdict (conform ((leanArgs loginProtocol).setObjVal! "events" (parse! r#"[{"id":"t1","session":"sms1","from":"Auth","to":"Sms","label":"SendCode"},{"id":"t2","session":"sms1","from":"Sms","to":"User","label":"Text"}]"#))) == "violates"
-- a walk plays the text-message session in place: after CodeSent, Auth sends the code to Sms
def loginWalk : String := r#"[{"id":"w1","from":"User","to":"App","label":"Password"},
  {"id":"w2","from":"App","to":"Auth","label":"CheckPassword","cause":"w1"},
  {"id":"w3","from":"Auth","to":"App","label":"PasswordOk","cause":"w2"},
  {"id":"w4","from":"App","to":"User","label":"CodeSent","cause":"w1"}]"#
#guard (field (next ((leanArgs loginProtocol).setObjVal! "events" (parse! loginWalk))) "next").compress ==
  "[{\"from\":\"Auth\",\"label\":\"SendCode\",\"to\":\"Sms\"}]"
-- the generated service starts each of its sessions in the body's first state
#guard ((field (skeleton (leanArgs loginProtocol)) "code").getStr?.toOption.getD "").contains
  "def sms(session, transport, log=None, new_id=None):\n    \"\"\"Sms's start state in a new session.\"\"\"\n    return SmsS1("

/-! ## session_ctl: properties the structure does not show -/

def tripParallel : String := include_str "../examples/vibecode/trip/Trip-parallel.protocol"
def tripSequential : String := include_str "../examples/vibecode/trip/Trip.protocol"
def prop (t f : String) : Except String Json := ctl ((leanArgs t).setObjVal! "formula" (parse! f))
def neverChargeAfterNoSeat : String := r#"{"AG": {"implies": [{"on": "NoSeat"}, {"AG": {"not": {"on": "Charge"}}}]}}"#
def pathOf (r : Except String Json) : List String :=
  match (field r "evidence").getObjValD "path" with
  | .arr a => a.toList.filterMap fun n => (n.getObjValAs? String "message").toOption
  | _ => []
-- the parallel draft may charge after NoSeat: the counterexample runs to the Charge itself
#guard verdict (prop tripParallel neverChargeAfterNoSeat) == "disproved"
#guard pathOf (prop tripParallel neverChargeAfterNoSeat) == ["Book", "HoldSeat", "NoSeat", "HoldRoom", "RoomHeld", "Charge"]
-- and the same path is in the report, which goes into the text a model reads
#guard ((field (prop tripParallel neverChargeAfterNoSeat) "report").getStr?.toOption.getD "") ==
  "counterexample: Book -> HoldSeat -> NoSeat -> HoldRoom -> RoomHeld -> Charge"
-- a path that ends where the session ended says it stays there
#guard ((field (prop tripSequential r#"{"AF": {"on": "Charge"}}"#) "report").getStr?.toOption.getD "").endsWith "(and stays there)"
-- holding in sequence fixes it, every hold is confirmed or released, and every session ends
#guard verdict (prop tripSequential neverChargeAfterNoSeat) == "proved"
#guard verdict (prop tripSequential r#"{"AG": {"implies": [{"on": "SeatHeld"}, {"AF": {"or": [{"on": "SeatConfirmed"}, {"on": "SeatReleased"}]}}]}}"#) == "proved"
#guard verdict (prop tripSequential r#"{"AF": "stop"}"#) == "proved"
#guard verdict (check ((leanArgs tripSequential).setObjVal! "mayCall" (parse! "[[\"Traveler\",\"Agency\"],[\"Agency\",\"Flights\"],[\"Agency\",\"Hotels\"],[\"Agency\",\"Payments\"]]"))) == "ok"
-- negative: an unknown label is rejected, not answered
#guard (reason (prop tripSequential r#"{"never": {"on": "Teleport"}}"#)).contains "unknown message Teleport"
-- without a formula, session_ctl suggests properties built from the protocol, each decided
#guard verdict (ctl (leanArgs tripSequential)) == "suggested"

/-! ## session_openapi: a role's HTTP interface -/

def signIn : String := include_str "../examples/vibecode/signin/SignIn.protocol"
def api (t role : String) : Except String Json := openapi ((leanArgs t).setObjVal! "role" (Json.str role))
def opsOf (r : Except String Json) : List String :=
  match (field r "openapi").getObjValD "paths" with
  | .obj kvs => kvs.toList.flatMap fun (p, v) => match v with
    | .obj ms => ms.toList.map fun (m, _) => s!"{m} {p}"
    | _ => []
  | _ => []
-- the sign-in App serves two requests, start and callback, each its own session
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
def goApi : Json := match parseProtocol (Json.mkObj [("example", "goserver")]) with
  | .ok p => match p.global.openApi p.name "Server" p.types with | .ok (d, _) => d | .error _ => Json.null
  | .error _ => Json.null
def goReplies (path : String) : String :=
  ((((goApi.getObjValD "paths").getObjValD path).getObjValD "post").getObjValD "responses").getObjValD "200"
    |>.getObjValD "description" |>.getStr? |>.toOption.getD ""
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
def imgApi := "structure GetImage where\n  id : String\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200; }"
def imgParams (t : String) : String := ((((((field (api t "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get").getObjValD "parameters")).compress
#guard imgParams imgApi == "[{\"in\":\"path\",\"name\":\"id\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
#guard imgParams (imgApi.replace "id : String" "size : Nat") == "[{\"in\":\"query\",\"name\":\"size\",\"required\":true,\"schema\":{\"minimum\":0,\"type\":\"integer\"}},{\"in\":\"path\",\"name\":\"id\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
#guard LeanFM.Session.OpenApi.templateNames "/a/{x}/b/{y}" == ["x", "y"]
-- media: a body that is not JSON (selfhost.session.openapi); its fields travel as headers
def has (s part : String) : Bool := (s.splitOn part).length > 1
def pngApi := "structure GetImage where\n  id : String\nstructure Image where\n  id : Header String\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200 media \"image/png\"; }"
def pngOk := (((((field (api pngApi "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get").getObjValD "responses").getObjValD "200"
#guard (pngOk.getObjValD "content").compress == "{\"image/png\":{\"schema\":{\"contentMediaType\":\"image/png\",\"format\":\"binary\",\"type\":\"string\"}}}"
#guard (pngOk.getObjValD "headers").compress == "{\"Id\":{\"required\":true,\"schema\":{\"type\":\"string\"}}}"
-- wire constraints (selfhost.session.wire-constraints): header names, bounds everywhere, a body's size
#guard [LeanFM.Session.Types.headerName "cacheControl", LeanFM.Session.Types.headerName "xRequestId", LeanFM.Session.Types.headerName "xAPIKey", LeanFM.Session.Types.headerName "id", LeanFM.Session.Types.headerName "content_length"] ==
  ["Cache-Control", "X-Request-Id", "X-Api-Key", "Id", "Content-Length"]
def sized := "structure GetImage where\n  id : String\n  width : QueryParam Nat\n  wide : width <= 4096\nstructure Image where\n  contentLength : Header Nat\n  cacheControl : Header String\n  cached : cacheControl = \"max-age=3600\" or cacheControl = \"no-store\"\n  small : size <= 5000000\n  measured : contentLength = size\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200 media \"image/png\"; }"
def sizedGet := (((field (api sized "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get"
def sizedOk := (sizedGet.getObjValD "responses").getObjValD "200"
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
def wireApi := "structure GetImage where\n  id : String\n  width : QueryParam Nat\n  wide : width <= 4096\n  traceId : Header String\nstructure Image where\n  imageId : Header String\n  contentLength : Header Nat\n  cacheControl : Header String\n  cached : cacheControl = \"max-age=3600\" or cacheControl = \"no-store\"\n  small : size <= 5000000 and size > 0\n  measured : contentLength = size\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; i: Image from Server to Browser cause g status 200 media \"image/png\" where i.imageId = g.id; }"
def wireOp := (((field (api wireApi "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get"
def wireOk := (wireOp.getObjValD "responses").getObjValD "200"
#guard has (wireOp.getObjValD "parameters").compress "{\"in\":\"query\",\"name\":\"width\",\"required\":true,\"schema\":{\"maximum\":4096,\"minimum\":0,\"type\":\"integer\"}}"
#guard has (wireOp.getObjValD "parameters").compress "{\"in\":\"header\",\"name\":\"Trace-Id\""
#guard ((wireOk.getObjValD "headers").getObjValD "Cache-Control").compress == "{\"required\":true,\"schema\":{\"enum\":[\"max-age=3600\",\"no-store\"],\"type\":\"string\"}}"
#guard (((wireOk.getObjValD "content").getObjValD "image/png").getObjValD "schema").compress == "{\"contentMediaType\":\"image/png\",\"format\":\"binary\",\"maxLength\":5000000,\"minLength\":1,\"type\":\"string\"}"
-- a log's size is checked against the constraints; a constraint that holds passes
def wireLog (len size : String) : Json := (leanArgs wireApi).setObjVal! "events" (Json.arr #[
  Json.mkObj [("id", "a1"), ("from", "Browser"), ("to", "Server"), ("label", "GetImage"), ("fields", Json.mkObj [("id", "cat"), ("width", "100"), ("traceId", "t")])],
  Json.mkObj [("id", "a2"), ("from", "Server"), ("to", "Browser"), ("label", "Image"), ("cause", "a1"),
    ("fields", Json.mkObj [("imageId", "cat"), ("contentLength", Json.str len), ("cacheControl", "no-store"), ("size", Json.str size)])]])
#guard has (reason (conform (wireLog "48213" "48000")) ++ (field (conform (wireLog "48213" "48000")) "reading").compress) "Image.measured does not hold"
#guard ((conform (wireLog "48000" "48000")).toOption.bind fun j => (j.getObjValAs? String "verdict").toOption) == some "conforms"
-- generated code checks fields, never size
#guard !has ((match types (leanArgs wireApi) with | .ok j => (j.getObjValAs? String "leanModule").toOption.getD "" | .error e => e)) "v.size"
-- negative: size read by a message sent without a media type
#guard has (reason (api (wireApi.replace " media \"image/png\"" "") "Server")) "Image: its constraints read size, the length of a raw body, but Image is sent without a media type"
#guard LeanFM.Session.OpenApi.templateNames "/a/{}/b{" == []

/-! ## session_review: every check that applies, with an edit for each finding -/

def rev (t : String) : Except String Json := review (leanArgs t)
def kinds (r : Except String Json) : List String :=
  match field r "findings" with
  | .arr a => a.toList.filterMap (·.getObjValAs? String "kind" |>.toOption)
  | _ => []
def suggestions (r : Except String Json) : List String :=
  match field r "findings" with
  | .arr a => a.toList.filterMap (·.getObjValAs? String "suggestion" |>.toOption)
  | _ => []
-- every example reviews clean
#guard [lendingProtocol, loginProtocol, tripSequential, signIn].all (fun t => verdict (rev t) == "clean")
-- HTTP comes from routes, so the first login draft is caught with no flags, and the answer is written out
def draft : String := "protocol Login (User, App, Sms) { p: Password from User to App route \"POST /login\"; Text from Sms to User; e: EnterCode from User to App route \"POST /login/code\"; Welcome from App to User cause p status 200; }"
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

def compatOf (newer older : String) : Except String Json :=
  compat ((leanArgs newer).setObjVal! "old" (Json.str older))
def lendingV2 : String := include_str "../examples/vibecode/lending/Lending-v2.protocol"
-- renewing: the Desk and the Librarian can upgrade first; the Member must wait for the Desk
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
def noHolds : String := "protocol Lending (Member, Desk) { sessions { b: Borrow from Member to Desk; choice { l: Lent from Desk to Member cause b; r: Return from Member to Desk; Returned from Desk to Member cause r; } or { Refused from Desk to Member cause b; } } }"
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

/-! ## session_skeleton -/

def skel (t : String) : Except String Json := skeleton (leanArgs t)
def code (t : String) : String := ((field (skel t) "code").getStr?.toOption).getD ""
-- each state's methods are exactly the typestate's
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
#guard ((field (diagram (leanArgs lendingProtocol)) "svg").getStr?.toOption.getD "").contains "[Desk decides]"
#guard ((field (check (leanArgs lendingProtocol)) "projections").getObjValD "Member" |>.getObjValAs? String "local").toOption.map (·.contains "offer {") == some true
-- two messages alike with different ids or causes: the cause is passed, not guessed
#guard (code "protocol A (C, S) { a: Ask from C to S; Reply from S to C cause a; b: Ask from C to S; Reply from S to C cause b; }").contains
  "def send_reply(self, cause=None, body: Optional[Reply] = None):"
-- TypeScript: the same states, so a step a state does not allow is a missing method, a type error
def tsCode (t : String) : String :=
  ((field (skeleton ((leanArgs t).setObjVal! "language" (Json.str "typescript"))) "code").getStr?.toOption).getD ""
def tsClass (t c : String) : String := (((tsCode t).splitOn s!"export class {c} extends State \{")[1]?.getD "").splitOn "\n}\n" |>.head!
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
def hostile : String := "protocol I («a\"b», «x)\\nimport os») {\n  «Go\"\"\"!» from «a\"b» to «x)\\nimport os»;\n}"
-- a real line break inside «» never reaches the generator: the parser refuses it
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
def ordersProtocol : String := ((include_str "../examples/orders/Requirements.leanfm").splitOn "requirements {").headD ""
def ctlOver (f : String) : Except String Json := ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("formula", Json.str f)])
#guard verdict (ctlOver "(outcomes (on Receipt) (on PaymentDeclined) (on SoldOut))") == "proved"
#guard verdict (ctlOver "(or (AF (on Receipt)) (AF (on PaymentDeclined)) (AF (on SoldOut)))") == "disproved"
#guard verdict (ctlOver "(outcomes (on Receipt) (on PaymentDeclined))") == "disproved"
-- the other functions over PlaceOrder: its next steps, its responses and its order
#guard verdict (ctlOver "(follows (on CreateOrder) (on Quote) (on SoldOut))") == "proved"
#guard verdict (ctlOver "(follows (on Charge) (on Charged) (on Declined))") == "proved"
#guard verdict (ctlOver "(leadsTo (on Pay) (or (on Receipt) (on PaymentDeclined)))") == "proved"
#guard verdict (ctlOver "(precedes (on Quote) (on Pay))") == "proved"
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
def ruleRows : List Json := (((field (ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("faithful", Json.str "rules")])) "rules").getArr?).toOption.getD #[]).toList
-- faithful rules and suggestions write on and stop (selfhost.mcp.logic.on)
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
#guard (List.range 6 |>.drop 1 |>.map LeanFM.Session.Faithful.bitsFor) == [0, 1, 2, 2, 3]
def retryText := "protocol Retry (A, B) {\n  loop Try at most 3 {\n    q: Ask from A to B;\n    choice {\n      Ok from B to A cause q;\n    } or {\n      Busy from B to A cause q;\n      continue Try;\n    }\n  } otherwise {\n    GiveUp from A to B;\n  }\n}"
def bitsRows (text : String) : List (String × Nat × Nat) :=
  let r := ctl (Json.mkObj [("lean", Json.str text), ("faithful", Json.str "rules")])
  (((field r "bits").getArr?).toOption.getD #[]).toList.map fun j =>
    ((j.getObjValAs? String "label").toOption.getD "", (j.getObjValAs? Nat "typestates").toOption.getD 0, (j.getObjValAs? Nat "bits").toOption.getD 0)
def hiddenOf (text : String) : Nat :=
  ((field (ctl (Json.mkObj [("lean", Json.str text), ("faithful", Json.str "rules")])) "hiddenBits").getNat?).toOption.getD 99
#guard (bitsRows retryText).contains ("Ask", 3, 2) && (bitsRows retryText).contains ("Busy", 3, 2)
#guard (bitsRows retryText).all fun (n, _, b) => n == "Ask" || n == "Busy" || b == 0
#guard (bitsRows retryText).any (·.1 == "start") && (bitsRows retryText).any (·.1 == "GiveUp") && (bitsRows retryText).any (·.1 == "Ok")
#guard hiddenOf retryText == 2
#guard hiddenOf ordersProtocol == 0
#guard ((field (ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("faithful", Json.str "rules")])) "reading").getStr?.toOption.getD "").contains "no hidden state"

-- a proof that leans on a condition that never happens is vacuous, not proved (selfhost.mcp.logic.vacuity)
#guard verdict (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") == "vacuous"
#guard (reason (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") == "") &&
  (((field (ctlOver "(always (implies (and (on Quote) (on Pay)) (on Receipt)))") "reading").getStr?.toOption.getD "").startsWith "PlaceOrder: proved only because (Quote was just delivered and Pay was just delivered) never happens")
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
def pingText := "protocol PingPong (A, B) {\n  p: Ping from A to B;\n  Pong from B to A cause p;\n}"
def pingLog := "starting up\n{\"type\":\"leanFM\",\"id\":\"e1\",\"session\":\"s\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\",\"ts\":\"1000\"}\nsome warning\n{\"type\":\"leanFM\",\"id\":\"e2\",\"session\":\"s\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"e1\",\"ts\":\"2000\"}\n"
def logConform (log : String) : Except String Json := conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str log)])
#guard verdict (logConform pingLog) == "conforms"
#guard (field (logConform pingLog) "logOtherLines") == toJson (2 : Nat) && (field (logConform pingLog) "logEventLines") == toJson (2 : Nat)
-- the same two lines in the opposite order: order comes from the events, not the file
def reversedLog := String.intercalate "\n" ((pingLog.splitOn "\n").reverse)
#guard verdict (logConform reversedLog) == "conforms"
-- a line that begins with the tag but is not JSON is refused, naming its line
#guard ((reason (logConform "ok\nfine\n{\"type\":\"leanFM\",not json\n")).splitOn "line 3").length > 1
-- a payload that would pass the bound is cut and marked, the line staying under 4096 bytes
def bigLine := LeanFM.EventLog.line [("id", Json.str "x"), ("label", Json.str "Big")] (Json.str (String.ofList (List.replicate 9000 'a')))
#guard bigLine.utf8ByteSize < 4096 && (bigLine.splitOn "truncated").length > 1 && bigLine.startsWith "{\"type\":\"leanFM\","

-- a log of one JSON object per line: objects with type leanFM are events, wherever the marker stands; other JSON is ignored
def jsonlLog := "{\"level\":\"info\",\"msg\":\"up\"}\n{\"protocol\":\"PingPong\",\"type\":\"leanFM\",\"id\":\"e1\",\"session\":\"s\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"protocol\":\"PingPong\",\"id\":\"e2\",\"type\":\"leanFM\",\"session\":\"s\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"e1\"}\n"
#guard verdict (logConform jsonlLog) == "conforms" && (field (logConform jsonlLog) "logOtherLines") == toJson (1 : Nat)

-- a log of several protocols: each check takes its own protocol's events and counts the others
def twoProtocolLog := pingLog ++ "{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"z1\",\"session\":\"t\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n"
def namedPingLog := (pingLog.replace "{\"type\":\"leanFM\"," "{\"type\":\"leanFM\",\"protocol\":\"PingPong\",") ++ "{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"z1\",\"session\":\"t\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n"
#guard verdict (logConform namedPingLog) == "conforms" && field (logConform namedPingLog) "logOtherProtocolEvents" == toJson (1 : Nat)
-- none of the events is the main protocol's: never conforms over nothing (selfhost.session.event-log)
-- the last protocol of a text is its main one: Main here
def twoText := "protocol Side (C, D) {\n  Note from C to D;\n}\n\nprotocol Main (A, B) {\n  r: Req from A to B;\n  Ans from B to A cause r;\n}\n"
def sideLine (id s : String) := "{\"type\":\"leanFM\",\"protocol\":\"Side\",\"id\":\"" ++ id ++ "\",\"session\":\"" ++ s ++ "\",\"label\":\"Note\",\"from\":\"C\",\"to\":\"D\"}\n"
def twoConform (log : String) : Except String Json := conform (Json.mkObj [("lean", Json.str twoText), ("log", Json.str log)])
-- all of one protocol the text defines: that one is checked, and the answer says it was chosen
#guard verdict (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) == "conforms" &&
  field (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) "logProtocolChosen" == Json.str "Side" &&
  field (twoConform (sideLine "n1" "s1" ++ sideLine "n2" "s2")) "logEventLines" == toJson (2 : Nat)
-- several protocols, none the main one: refused, naming each and its count
def mixedLog := sideLine "n1" "s1" ++ (sideLine "n2" "s2").replace "\"Side\"" "\"Third\""
#guard ((reason (twoConform mixedLog)).splitOn "none of the log's 2 events is Main's; they are Side (1), Third (1); pass protocolName").length > 1
-- one protocol the text does not define: refused, naming it
#guard ((reason (twoConform ((sideLine "n1" "s1").replace "\"Side\"" "\"Elsewhere\""))).splitOn "their protocol Elsewhere is not defined in this text").length > 1
-- protocolName given: checked as asked, nothing chosen
#guard field (conform (Json.mkObj [("lean", Json.str twoText), ("protocolName", "Side"), ("log", Json.str (sideLine "n1" "s1"))])) "logProtocolChosen" == Json.null

-- logs are read by lines: a window, nextLine to poll from, and sessions cut by the window's start left out
def twoSessionLog := "{\"type\":\"leanFM\",\"id\":\"a1\",\"session\":\"s1\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"id\":\"b1\",\"session\":\"s2\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"id\":\"a2\",\"session\":\"s1\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"a1\"}\n{\"type\":\"leanFM\",\"id\":\"b2\",\"session\":\"s2\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"b1\"}\n"
def windowConform (fromLine : Nat) (count : Option Nat) : Except String Json :=
  conform (Json.mkObj ([("lean", Json.str pingText), ("log", Json.str twoSessionLog), ("fromLine", toJson fromLine)] ++
    (match count with | some c => [("lineCount", toJson c)] | none => [])))
#guard verdict (windowConform 1 none) == "conforms" && field (windowConform 1 none) "logLines" == toJson (4 : Nat)
#guard field (windowConform 1 (some 2)) "nextLine" == toJson (3 : Nat) && field (windowConform 1 (some 2)) "logEventLines" == toJson (2 : Nat)
-- from line 3: both Pongs answer Pings before the window, so both sessions began before it and are left out
#guard field (windowConform 3 none) "sessionsBeganBeforeWindow" == toJson (2 : Nat) && field (windowConform 3 none) "nextLine" == toJson (5 : Nat)
#guard ((reason (conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str twoSessionLog), ("fromLine", toJson (0 : Nat))]))).splitOn "fromLine").length > 1

/-! ## The guinea pig cage: examples/guinea-pigs (decision logic-signal)

The log written for the book's Section 5.6 follows the cage's protocol, and the book's four claims
over its measurements come out as the book says. -/

def cageProtocol : String := include_str "../examples/guinea-pigs/GuineaPigCage.leanfm"
def cageLog : String := include_str "../examples/guinea-pigs/cage.log"
def cageLines : Nat := (cageLog.splitOn "\n").filter (·.startsWith "{") |>.length
-- read as the server reads a log it holds (serverLog), so the 64 KiB bound on what a client sends
-- does not apply
def cageOrder : Except String Json :=
  conformLog (Json.mkObj [("lean", Json.str cageProtocol), ("allowIncomplete", Json.bool true),
    ("logWindow", Json.mkObj [("log", Json.str "cage"), ("fromLine", toJson (1 : Nat)), ("logLines", toJson cageLines),
      ("nextLine", toJson (cageLines + 1)), ("logFingerprint", Json.str "")])]) cageLog conformEvents
#guard (match cageOrder with | .ok j => j.getObjValD "verdict" == Json.str "conforms" | _ => false)
-- without allowIncomplete the devices, still running, are reported
#guard (match conformLog (Json.mkObj [("lean", Json.str cageProtocol),
    ("logWindow", Json.mkObj [("log", Json.str "cage"), ("fromLine", toJson (1 : Nat)), ("logLines", toJson cageLines),
      ("nextLine", toJson (cageLines + 1)), ("logFingerprint", Json.str "")])]) cageLog conformEvents with
  | .ok j => j.getObjValD "verdict" != Json.str "conforms" | _ => false)
def cageClaim (c : String) : String :=
  match LeanFM.Signal.check (Json.mkObj [("claim", Json.str c), ("log", Json.str cageLog)]) with
  | .ok j => match j.getObjValD "verdict" with | .str v => v | _ => "?"
  | .error e => e
#guard cageClaim "(always (and (above temp 18) (below temp 26)))" == "fails"
#guard cageClaim "(never (throughout 1800 (below water 100)))" == "holds"
#guard cageClaim "(always (implies (below food 20) (within 600 (on Dispense))))" == "fails"
#guard cageClaim "(always (within 7200 (above motion 0.3)))" == "fails"

-- a bounded loop is drawn folded, and checked expanded (selfhost.session.rec.bounded)
def tictactoe : String := include_str "../examples/sessions/TicTacToe.leanfm"
def tttSvg : String := match diagram (Json.mkObj [("lean", Json.str tictactoe)]) with
  | .ok j => (j.getObjValAs? String "svg").toOption.getD "" | .error _ => ""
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
