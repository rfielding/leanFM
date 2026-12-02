import LeanFM.SessionTools
import LeanFM.Session.SessionTests
import LeanFM.Signal

/-! The definitions the session tools' tests share (decision build-changed-tests: the tests are split
into parts that build in parallel; this module holds every definition, the parts hold the checks).
Tests for the MCP session tools (clause selfhost.mcp.session.tools). Built with the library, so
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
def race := call check (withProtocol r#"{"roles": ["Sender", "Receiver"], "steps": [
  {"loop": "Block", "steps": [
    {"msg": "Data", "id": "d", "from": "Sender", "to": "Receiver"},
    {"choice": [
      [{"event": "Timeout", "at": "Sender"}, {"continue": "Block"}],
      [{"msg": "Ack", "from": "Receiver", "to": "Sender", "cause": "d"}, {"continue": "Block"}]]}]}]}"#)
def hold := call check (withProtocol r#"{"roles": ["Client", "Shop", "Bank"], "steps": [
  {"msg": "Hold", "id": "h", "from": "Client", "to": "Bank"},
  {"msg": "Order", "id": "o", "from": "Client", "to": "Shop"},
  {"choice": [
    [{"msg": "Quote", "id": "q", "from": "Shop", "to": "Client", "cause": "o"},
     {"msg": "Pay", "id": "p", "from": "Client", "to": "Bank", "cause": "q"}],
    [{"msg": "SoldOut", "from": "Shop", "to": "Client", "cause": "o"}]]}]}"#)
def borrowed := call check (withProtocol r#"{"roles": ["Client", "Shop", "Bank"], "steps": [
  {"msg": "Order", "id": "o", "from": "Client", "to": "Shop"},
  {"msg": "Paid", "from": "Bank", "to": "Shop", "cause": "o"}]}"#)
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
def rejects (p : String) (needle : String) : Bool :=
  let r := call check (withProtocol p)
  verdict r == "rejected" && (reason r).contains needle
def manyRoles : String := "{\"roles\": [" ++ ",".intercalate ((List.range 13).map fun i => s!"\"R{i}\"") ++ "], \"steps\": []}"
def manySteps : String := "{\"roles\": [\"A\", \"B\"], \"steps\": [" ++
  ",".intercalate ((List.range 201).map fun _ => "{\"msg\": \"X\", \"from\": \"A\", \"to\": \"B\"}") ++ "]}"
def deep : Nat → String
  | 0 => "[]"
  | n + 1 => "[{\"parallel\": [" ++ deep n ++ "]}]"
def sim (extra : String) := call simulate (withProtocol placeOrder extra)
def goSim (seed : Nat) : String :=
  ((simulate (Json.mkObj [("example", "goserver"), ("instances", toJson (10 : Nat)), ("seed", toJson seed)])).toOption.map
    fun j => (j.getObjValD "events").compress).getD ""
def goEvents (seed : Nat) : Json :=
  ((simulate (Json.mkObj [("example", "goserver"), ("instances", toJson (10 : Nat)), ("seed", toJson seed)])).toOption.map
    (·.getObjValD "events")).getD Json.null
def goAnswer (s : Nat) : String := match conform (Json.mkObj [("example", "goserver"), ("events", goEvents s)]) with
  | .ok j => (j.getObjValAs? String "verdict").toOption.getD "?"
  | .error e => e
def goFits : List Nat := ((List.range 6).map (· + 1)).filter fun s => !(goAnswer s).startsWith "arguments exceed"
def ltText : String := "structure Ask where\n  n : Nat\n  deriving TypeName\nstructure Tell where\n  n : Nat\n  deriving TypeName\nprotocol Lt (A, B) {\n  q: Ask from A to B;\n  t: Tell from B to A cause q where t.n > q.n;\n}\n"
def big := sim r#", "seed": 3, "instances": 200, "maxEvents": 600, "spread": 400"#
def mcpApps : String := include_str "../../examples/sessions/McpAppsToolCall.json"
def mcpAppsCheck := call check (withProtocol mcpApps)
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

def leanExample : String := ((reference.splitOn "```lean\n")[1]!.splitOn "\n```")[0]!
def leanArgs (t : String) : Json := Json.mkObj [("lean", Json.str t)]
def lo := check (leanArgs leanExample)
def leanRejects (t : String) (needle : String) : Bool :=
  let r := check (leanArgs t)
  verdict r == "rejected" && (reason r).contains needle
/-! ## session_conform -/

-- session_simulate's events, fed back unchanged, conform; the PlaceOrder stream has 20 sessions
def simOut := (simulate ((leanArgs leanExample).setObjVal! "instances" (toJson 20) |>.setObjVal! "seed" (toJson 4))).toOption.get!
def simEvents : Json := simOut.getObjValD "events"
def conformArgs (evs : Json) : Json := (leanArgs leanExample).setObjVal! "events" evs
def goodLog : String := r#"[
  {"id": "e1", "session": "s1", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e2", "session": "s1", "from": "Shop", "to": "Client", "label": "SoldOut", "cause": "e1"},
  {"id": "e3", "session": "s2", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e4", "session": "s2", "from": "Shop", "to": "Client", "label": "Quote", "cause": "e3"}]"#
def badLog : String := r#"[
  {"id": "e1", "session": "s1", "from": "Client", "to": "Shop", "label": "CreateOrder"},
  {"id": "e2", "session": "s1", "from": "Shop", "to": "Client", "label": "Quote", "cause": "e1"},
  {"id": "e3", "session": "s1", "from": "Shop", "to": "Bank", "label": "Charge", "cause": "e2"}]"#
/-! ## The worked example: examples/vibecode/lending

A protocol, the module session_skeleton generates from it (lending_protocol.py), a service built on
that module (lending.py), and two logs it wrote: the correct Desk conforms; the Desk with the bug
(it lends a returned copy on an approved hold, going around its typestate to do it) runs without
error on its own, and session_conform names the event where it breaks the protocol. Regenerate
with session_skeleton, then `python3 lending.py > log.json` and `--bug > bug-log.json`. -/

def lendingProtocol : String := include_str "../../examples/vibecode/lending/Lending.protocol"
def lendingArgs (log : String) : Json := (leanArgs lendingProtocol).setObjVal! "events" (parse! log)
def withoutProvenance (svg : String) : String :=
  let s := svg.replace " xmlns:c2pa=\"http://c2pa.org/manifest\"" ""
  match s.splitOn "<metadata>" with
  | [before, rest] => match rest.splitOn "</metadata>" with
    | [_, after] => before ++ after
    | _ => s
  | _ => s
/-! ## session_next -/

def walk (evs : String) : Except String Json := next ((leanArgs lendingProtocol).setObjVal! "events" (parse! evs))
def nextOf (r : Except String Json) : String := (field r "next").compress
-- from the start only the member may act
def fullWalk : String := r#"[{"id":"w1","from":"Member","to":"Desk","label":"Borrow"},
  {"id":"w2","from":"Desk","to":"Librarian","label":"Hold","cause":"w1"},
  {"id":"w3","from":"Librarian","to":"Desk","label":"Denied","cause":"w2"},
  {"id":"w4","from":"Desk","to":"Member","label":"Refused","cause":"w1"}]"#
/-! ## HTTP: every request gets a response -/

def httpCheck (t : String) (pairs : String) (extra : List (String × Json) := []) : Except String Json :=
  check (extra.foldl (fun j (k, v) => j.setObjVal! k v) ((leanArgs t).setObjVal! "mayCall" (parse! pairs)))
-- the first draft of two-factor login: the code's answers are caused by the login request, so the
-- request carrying the code is never answered
def loginDraft : String := "protocol Login (User, App) { p: Password from User to App; e: EnterCode from User to App; Welcome from App to User cause p; }"
def withText : String := "protocol L (User, App, Sms) { p: Password from User to App; s: Send from App to Sms; Sent from Sms to App cause s; Text from Sms to User; Ok from App to User cause p; }"
/-! ## Diagram layout found by using the tools: captions and label room -/

def loginLoop : String := "protocol Login (User, App, Auth, Sms) { p: Password from User to App; c: CheckPassword from App to Auth cause p route \"POST /auth/password\"; s: SendCode from Auth to Sms; Text from Sms to User; loop Try { e: EnterCode from User to App; v: VerifyCode from App to Auth cause e; choice { Valid from Auth to App cause v; Welcome from App to User cause e; } or { Invalid from Auth to App cause v; TryAgain from App to User cause e; continue Try; } } }"
def loginSvg : String := ((field (diagram (leanArgs loginLoop)) "svg").getStr?.toOption).getD ""
-- a choice is captioned with the role that decides
/-! ## Services: roles that take part only in nested sessions blocks -/

def loginProtocol : String := include_str "../../examples/vibecode/login/Login.protocol"
def loginHttp : Except String Json := check ((leanArgs loginProtocol).setObjVal! "mayCall"
  (parse! "[[\"User\",\"App\"],[\"App\",\"Auth\"],[\"Auth\",\"Sms\"]]") |>.setObjVal! "notHttp" (parse! "[[\"Sms\",\"User\"]]"))
-- the two-factor login from the dogfooding session checks clean, HTTP included
def localOf (r : Except String Json) (role : String) : String :=
  (((field r "projections").getObjValD role).getObjValAs? String "local").toOption.getD ""
def loginInline : String := loginProtocol.replace "sessions { s: SendCode from Auth to Sms; Queued from Sms to Auth cause s status 202; Text from Sms to User; }" "s: SendCode from Auth to Sms; Queued from Sms to Auth cause s status 202; Text from Sms to User;"
def mailer : String := "protocol Accounts (User, App, Mail) { sessions { choice { Join from User to App; sessions { Welcome from App to Mail; } } or { Forgot from User to App; sessions { Reset from App to Mail; Link from Mail to User; } } } }"
def loginSim : Json := ((simulate ((leanArgs loginProtocol).setObjVal! "instances" (toJson 6) |>.setObjVal! "seed" (toJson 4))).toOption.get!).getObjValD "events"
def loginWalk : String := r#"[{"id":"w1","from":"User","to":"App","label":"Password"},
  {"id":"w2","from":"App","to":"Auth","label":"CheckPassword","cause":"w1"},
  {"id":"w3","from":"Auth","to":"App","label":"PasswordOk","cause":"w2"},
  {"id":"w4","from":"App","to":"User","label":"CodeSent","cause":"w1"}]"#
/-! ## session_ctl: properties the structure does not show -/

def tripParallel : String := include_str "../../examples/vibecode/trip/Trip-parallel.protocol"
def tripSequential : String := include_str "../../examples/vibecode/trip/Trip.protocol"
def prop (t f : String) : Except String Json := ctl ((leanArgs t).setObjVal! "formula" (parse! f))
def neverChargeAfterNoSeat : String := r#"{"AG": {"implies": [{"on": "NoSeat"}, {"AG": {"not": {"on": "Charge"}}}]}}"#
def pathOf (r : Except String Json) : List String :=
  match (field r "evidence").getObjValD "path" with
  | .arr a => a.toList.filterMap fun n => (n.getObjValAs? String "message").toOption
  | _ => []
-- the parallel draft may charge after NoSeat: the counterexample runs to the Charge itself
/-! ## session_openapi: a role's HTTP interface -/

def signIn : String := include_str "../../examples/vibecode/signin/SignIn.protocol"
def api (t role : String) : Except String Json := openapi ((leanArgs t).setObjVal! "role" (Json.str role))
def opsOf (r : Except String Json) : List String :=
  match (field r "openapi").getObjValD "paths" with
  | .obj kvs => kvs.toList.flatMap fun (p, v) => match v with
    | .obj ms => ms.toList.map fun (m, _) => s!"{m} {p}"
    | _ => []
  | _ => []
-- the sign-in App serves two requests, start and callback, each its own session
def goApi : Json := match parseProtocol (Json.mkObj [("example", "goserver")]) with
  | .ok p => match p.global.openApi p.name "Server" p.types with | .ok (d, _) => d | .error _ => Json.null
  | .error _ => Json.null
def goReplies (path : String) : String :=
  ((((goApi.getObjValD "paths").getObjValD path).getObjValD "post").getObjValD "responses").getObjValD "200"
    |>.getObjValD "description" |>.getStr? |>.toOption.getD ""
def imgApi := "structure GetImage where\n  id : String\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200; }"
def imgParams (t : String) : String := ((((((field (api t "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get").getObjValD "parameters")).compress
def has (s part : String) : Bool := (s.splitOn part).length > 1
def pngApi := "structure GetImage where\n  id : String\nstructure Image where\n  id : Header String\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200 media \"image/png\"; }"
def pngOk := (((((field (api pngApi "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get").getObjValD "responses").getObjValD "200"
def sized := "structure GetImage where\n  id : String\n  width : QueryParam Nat\n  wide : width <= 4096\nstructure Image where\n  contentLength : Header Nat\n  cacheControl : Header String\n  cached : cacheControl = \"max-age=3600\" or cacheControl = \"no-store\"\n  small : size <= 5000000\n  measured : contentLength = size\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; Image from Server to Browser cause g status 200 media \"image/png\"; }"
def sizedGet := (((field (api sized "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get"
def sizedOk := (sizedGet.getObjValD "responses").getObjValD "200"
def wireApi := "structure GetImage where\n  id : String\n  width : QueryParam Nat\n  wide : width <= 4096\n  traceId : Header String\nstructure Image where\n  imageId : Header String\n  contentLength : Header Nat\n  cacheControl : Header String\n  cached : cacheControl = \"max-age=3600\" or cacheControl = \"no-store\"\n  small : size <= 5000000 and size > 0\n  measured : contentLength = size\nprotocol Images (Browser, Server) { g: GetImage from Browser to Server route \"GET /images/{id}\"; i: Image from Server to Browser cause g status 200 media \"image/png\" where i.imageId = g.id; }"
def wireOp := (((field (api wireApi "Server") "openapi").getObjValD "paths").getObjValD "/images/{id}").getObjValD "get"
def wireOk := (wireOp.getObjValD "responses").getObjValD "200"
def wireLog (len size : String) : Json := (leanArgs wireApi).setObjVal! "events" (Json.arr #[
  Json.mkObj [("id", "a1"), ("from", "Browser"), ("to", "Server"), ("label", "GetImage"), ("fields", Json.mkObj [("id", "cat"), ("width", "100"), ("traceId", "t")])],
  Json.mkObj [("id", "a2"), ("from", "Server"), ("to", "Browser"), ("label", "Image"), ("cause", "a1"),
    ("fields", Json.mkObj [("imageId", "cat"), ("contentLength", Json.str len), ("cacheControl", "no-store"), ("size", Json.str size)])]])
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
def draft : String := "protocol Login (User, App, Sms) { p: Password from User to App route \"POST /login\"; Text from Sms to User; e: EnterCode from User to App route \"POST /login/code\"; Welcome from App to User cause p status 200; }"
/-! ## session_compat -/

def compatOf (newer older : String) : Except String Json :=
  compat ((leanArgs newer).setObjVal! "old" (Json.str older))
def lendingV2 : String := include_str "../../examples/vibecode/lending/Lending-v2.protocol"
-- renewing: the Desk and the Librarian can upgrade first; the Member must wait for the Desk
def noHolds : String := "protocol Lending (Member, Desk) { sessions { b: Borrow from Member to Desk; choice { l: Lent from Desk to Member cause b; r: Return from Member to Desk; Returned from Desk to Member cause r; } or { Refused from Desk to Member cause b; } } }"
/-! ## session_skeleton -/

def skel (t : String) : Except String Json := skeleton (leanArgs t)
def code (t : String) : String := ((field (skel t) "code").getStr?.toOption).getD ""
-- each state's methods are exactly the typestate's
def tsCode (t : String) : String :=
  ((field (skeleton ((leanArgs t).setObjVal! "language" (Json.str "typescript"))) "code").getStr?.toOption).getD ""
def tsClass (t c : String) : String := (((tsCode t).splitOn s!"export class {c} extends State \{")[1]?.getD "").splitOn "\n}\n" |>.head!
def hostile : String := "protocol I («a\"b», «x)\\nimport os») {\n  «Go\"\"\"!» from «a\"b» to «x)\\nimport os»;\n}"
-- a real line break inside «» never reaches the generator: the parser refuses it
def ordersProtocol : String := ((include_str "../../examples/orders/Requirements.leanfm").splitOn "requirements {").headD ""
def ctlOver (f : String) : Except String Json := ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("formula", Json.str f)])
def ruleRows : List Json := (((field (ctl (Json.mkObj [("lean", Json.str ordersProtocol), ("faithful", Json.str "rules")])) "rules").getArr?).toOption.getD #[]).toList
-- faithful rules and suggestions write on and stop (selfhost.mcp.logic.on)
def retryText := "protocol Retry (A, B) {\n  loop Try at most 3 {\n    q: Ask from A to B;\n    choice {\n      Ok from B to A cause q;\n    } or {\n      Busy from B to A cause q;\n      continue Try;\n    }\n  } otherwise {\n    GiveUp from A to B;\n  }\n}"
def bitsRows (text : String) : List (String × Nat × Nat) :=
  let r := ctl (Json.mkObj [("lean", Json.str text), ("faithful", Json.str "rules")])
  (((field r "bits").getArr?).toOption.getD #[]).toList.map fun j =>
    ((j.getObjValAs? String "label").toOption.getD "", (j.getObjValAs? Nat "typestates").toOption.getD 0, (j.getObjValAs? Nat "bits").toOption.getD 0)
def hiddenOf (text : String) : Nat :=
  ((field (ctl (Json.mkObj [("lean", Json.str text), ("faithful", Json.str "rules")])) "hiddenBits").getNat?).toOption.getD 99
def pingText := "protocol PingPong (A, B) {\n  p: Ping from A to B;\n  Pong from B to A cause p;\n}"
def pingLog := "starting up\n{\"type\":\"leanFM\",\"id\":\"e1\",\"session\":\"s\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\",\"ts\":\"1000\"}\nsome warning\n{\"type\":\"leanFM\",\"id\":\"e2\",\"session\":\"s\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"e1\",\"ts\":\"2000\"}\n"
def logConform (log : String) : Except String Json := conform (Json.mkObj [("lean", Json.str pingText), ("log", Json.str log)])
def reversedLog := String.intercalate "\n" ((pingLog.splitOn "\n").reverse)
def bigLine := LeanFM.EventLog.line [("id", Json.str "x"), ("label", Json.str "Big")] (Json.str (String.ofList (List.replicate 9000 'a')))
def jsonlLog := "{\"level\":\"info\",\"msg\":\"up\"}\n{\"protocol\":\"PingPong\",\"type\":\"leanFM\",\"id\":\"e1\",\"session\":\"s\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"protocol\":\"PingPong\",\"id\":\"e2\",\"type\":\"leanFM\",\"session\":\"s\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"e1\"}\n"
def twoProtocolLog := pingLog ++ "{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"z1\",\"session\":\"t\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n"
def namedPingLog := (pingLog.replace "{\"type\":\"leanFM\"," "{\"type\":\"leanFM\",\"protocol\":\"PingPong\",") ++ "{\"type\":\"leanFM\",\"protocol\":\"Other\",\"id\":\"z1\",\"session\":\"t\",\"label\":\"Hello\",\"from\":\"A\",\"to\":\"B\"}\n"
def twoText := "protocol Side (C, D) {\n  Note from C to D;\n}\n\nprotocol Main (A, B) {\n  r: Req from A to B;\n  Ans from B to A cause r;\n}\n"
def sideLine (id s : String) := "{\"type\":\"leanFM\",\"protocol\":\"Side\",\"id\":\"" ++ id ++ "\",\"session\":\"" ++ s ++ "\",\"label\":\"Note\",\"from\":\"C\",\"to\":\"D\"}\n"
def twoConform (log : String) : Except String Json := conform (Json.mkObj [("lean", Json.str twoText), ("log", Json.str log)])
-- all of one protocol the text defines: that one is checked, and the answer says it was chosen
def mixedLog := sideLine "n1" "s1" ++ (sideLine "n2" "s2").replace "\"Side\"" "\"Third\""
def twoSessionLog := "{\"type\":\"leanFM\",\"id\":\"a1\",\"session\":\"s1\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"id\":\"b1\",\"session\":\"s2\",\"label\":\"Ping\",\"from\":\"A\",\"to\":\"B\"}\n{\"type\":\"leanFM\",\"id\":\"a2\",\"session\":\"s1\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"a1\"}\n{\"type\":\"leanFM\",\"id\":\"b2\",\"session\":\"s2\",\"label\":\"Pong\",\"from\":\"B\",\"to\":\"A\",\"cause\":\"b1\"}\n"
def windowConform (fromLine : Nat) (count : Option Nat) : Except String Json :=
  conform (Json.mkObj ([("lean", Json.str pingText), ("log", Json.str twoSessionLog), ("fromLine", toJson fromLine)] ++
    (match count with | some c => [("lineCount", toJson c)] | none => [])))
/-! ## The guinea pig cage: examples/guinea-pigs (decision logic-signal)

The log written for the book's Section 5.6 follows the cage's protocol, and the book's four claims
over its measurements come out as the book says. -/

def cageProtocol : String := include_str "../../examples/guinea-pigs/GuineaPigCage.leanfm"
def cageLog : String := include_str "../../examples/guinea-pigs/cage.log"
def cageLines : Nat := (cageLog.splitOn "\n").filter (·.startsWith "{") |>.length
-- read as the server reads a log it holds (serverLog), so the 64 KiB bound on what a client sends
-- does not apply
def cageOrder : Except String Json :=
  conformLog (Json.mkObj [("lean", Json.str cageProtocol), ("allowIncomplete", Json.bool true),
    ("logWindow", Json.mkObj [("log", Json.str "cage"), ("fromLine", toJson (1 : Nat)), ("logLines", toJson cageLines),
      ("nextLine", toJson (cageLines + 1)), ("logFingerprint", Json.str "")])]) cageLog conformEvents
def cageClaim (c : String) : String :=
  match LeanFM.Signal.check (Json.mkObj [("claim", Json.str c), ("log", Json.str cageLog)]) with
  | .ok j => match j.getObjValD "verdict" with | .str v => v | _ => "?"
  | .error e => e
def tictactoe : String := include_str "../../examples/sessions/TicTacToe.leanfm"
def tttSvg : String := match diagram (Json.mkObj [("lean", Json.str tictactoe)]) with
  | .ok j => (j.getObjValAs? String "svg").toOption.getD "" | .error _ => ""
end LeanFM.SessionToolsTests
