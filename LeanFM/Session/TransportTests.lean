import LeanFM.SessionTools

/-!
Tests of transports under a deployment (selfhost.transport.plaintext, .declarations-agree, .reply,
.machine-boundary, .queue-broker). PlaceOrderDeployed's card number reaches the Bank over plain
HTTP, so both secret rules fail at Charge and session_review reports both with the path and link;
the Bank declared tls and reached over ingressHttps keeps both. A routed Pay after Quote is a request
to the Shop, not a reply. A link between machines without TLS is readable, internal ones included;
a link on one machine adds nothing, and a secret on it passes. A queue between machines carrying a
secret is a finding at its broker. Where the role list and the deployment disagree, it is reported
and identified is not taken from the role list. A deployment changes no state of the protocol.
-/

namespace LeanFM.Session.TransportTests
open Lean LeanFM.SessionTools

def placeOrder : String := include_str "../../examples/deployment/PlaceOrderDeployed.leanfm"

def call (tool : String) (args : List (String × Json)) : Json :=
  match LeanFM.SessionTools.run tool (Json.mkObj args) with
  | some (.ok j) => j
  | some (.error e) => Json.mkObj [("error", Json.str e)]
  | none => Json.null
def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def arr (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?).toOption.getD #[] |>.toList
def bool (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false
def verdict (text formula : String) : String := str (call "session_ctl" [("lean", Json.str text), ("formula", Json.str formula)]) "verdict"
def report (text formula : String) : String := str (call "session_ctl" [("lean", Json.str text), ("formula", Json.str formula)]) "report"
def review (text : String) : Json := call "session_review" [("lean", Json.str text)]
def deploy (text : String) : Json := call "session_deployment" [("lean", Json.str text)]
def linkOf (j : Json) (s d : String) : Json :=
  ((arr j "links").find? fun l => str l "from" == s && str l "to" == d).getD Json.null
def conds (l : Json) : List String := (arr l "conditions").filterMap (·.getStr?.toOption)
def kinds (j : Json) : List String := (arr j "findings").map (str · "kind")
def messages (j : Json) : List String := (arr j "findings").map (str · "message")

def identity := "(never (and (secret) (not (identified receiver))))"
def plaintext := "(never (and (secret) (onNet) (not (sealed))))"

-- PlaceOrderDeployed as written: both rules fail at Charge, the card number's step to the Bank
#guard verdict placeOrder identity == "disproved"
#guard report placeOrder identity == "counterexample: CreateOrder -> Quote -> Pay -> Charge"
#guard verdict placeOrder plaintext == "disproved"
#guard report placeOrder plaintext == "counterexample: CreateOrder -> Quote -> Pay -> Charge"
-- the atoms on their own: Pay crosses the network sealed, Charge crosses it plain
#guard verdict placeOrder "(always (implies (on Pay) (and (onNet) (sealed) (identified receiver))))" == "proved"
#guard verdict placeOrder "(always (implies (on Charge) (and (onNet) (not (sealed)))))" == "proved"
#guard verdict placeOrder "(possibly (and (secret) (onNet) (not (sealed))))" == "proved"
-- session_review reports both, with the path and the link that breaks the second
def r := review placeOrder
#guard str r "verdict" == "findings"
#guard kinds r == ["secret", "secret"]
#guard (messages r).any (·.contains "receiver its sender has not verified")
#guard (messages r).any fun m => m.contains "readable" && m.contains "Charge (card_secr) from Shop to Bank" && m.contains "ingressHttp"

-- reply (selfhost.transport.reply): Pay names a route, so it opens its own connection to the Shop,
-- which demands tls; with no route it would travel back on the Shop's Quote connection
#guard verdict placeOrder "(always (implies (on Pay) (identified receiver)))" == "proved"
def unrouted := placeOrder.replace "p: Pay from Client to Shop cause q route \"POST /pay\";" "p: Pay from Client to Shop cause q;"
#guard unrouted != placeOrder
#guard verdict unrouted "(always (implies (on Pay) (not (identified receiver))))" == "proved"
#guard report unrouted identity == "counterexample: CreateOrder -> Quote -> Pay"
-- a reply with a status and no route still travels back: Receipt comes from the verified Shop
#guard verdict placeOrder "(always (implies (on Receipt) (identified sender)))" == "proved"

-- declarations agree (selfhost.transport.declarations-agree): the Bank declared tls but reached
-- over ingressHttp is a disagreement, and identified is not taken from the role list
def bankTls := placeOrder.replace "(Client, Shop tls, Bank, Ledger)" "(Client, Shop tls, Bank tls, Ledger)"
#guard bankTls != placeOrder
#guard ((arr (deploy bankTls) "disagreements").map (str · "role")) == ["Bank"]
#guard str (deploy bankTls) "verdict" == "placed"
#guard verdict bankTls "(always (implies (on Charge) (not (identified receiver))))" == "proved"
#guard (kinds (review bankTls)).contains "transport"
-- and the other way: a role behind ingressHttps that the role list does not declare tls
def shopUndeclared := placeOrder.replace "(Client, Shop tls, Bank, Ledger)" "(Client, Shop, Bank, Ledger)"
#guard ((arr (deploy shopUndeclared) "disagreements").map (str · "role")) == ["Shop"]
#guard (arr (deploy placeOrder) "disagreements").isEmpty
-- the Bank declared tls and reached over ingressHttps keeps both rules: the review is clean
def fixed := bankTls.replace "Bank { ingress api : ingressHttp; }" "Bank { ingress api : ingressHttps; }"
#guard fixed != bankTls
#guard verdict fixed identity == "proved"
#guard verdict fixed plaintext == "proved"
#guard str (review fixed) "verdict" == "clean"

-- machine boundary (selfhost.transport.machine-boundary): the internal queue from m1 to m2 is
-- readable and rests at a broker; on one machine through a local interface it adds nothing
def ledger := linkOf (deploy placeOrder) "Shop" "Ledger"
#guard bool ledger "onNet" && !bool ledger "sealed"
#guard conds ledger == ["readable"]
#guard str ledger "broker" == "us.Ledger.internal.q.broker"
def oneMachine := placeOrder.replace "machine m1 { Shop { ingress web : ingressHttps; } }\n    machine m2 { Ledger { internal q : queue; } }"
  "machine m1 { Shop { ingress web : ingressHttps; } Ledger { local q : queue; } }"
#guard oneMachine != placeOrder
def local_ := linkOf (deploy oneMachine) "Shop" "Ledger"
#guard !bool local_ "onNet" && conds local_ == [] && (local_.getObjValD "broker") == Json.null

-- a secret on one machine passes the plaintext rule whatever the interface, and crossing machines
-- through the queue it is a finding at the broker (selfhost.transport.queue-broker)
def secretRecord (text : String) : String :=
  text.replace "structure Record where\n  amount : Nat" "structure Record where\n  amount : Nat\n  card_secr : String"
#guard secretRecord placeOrder != placeOrder
#guard verdict (secretRecord fixed) plaintext == "disproved"
#guard (messages (review (secretRecord fixed))).any fun m => m.contains "rests at the broker us.Ledger.internal.q.broker"
def fixedOneMachine := fixed.replace "machine m1 { Shop { ingress web : ingressHttps; } }\n    machine m2 { Ledger { internal q : queue; } }"
  "machine m1 { Shop { ingress web : ingressHttps; } Ledger { local q : queue; } }"
#guard fixedOneMachine != fixed
#guard verdict (secretRecord fixedOneMachine) plaintext == "proved"
#guard verdict (secretRecord fixedOneMachine) "(always (implies (on Record) (and (not (onNet)) (not (sealed)))))" == "proved"
#guard str (review (secretRecord fixedOneMachine)) "verdict" == "clean"
-- on one machine the host verifies both roles, so the identity rule holds there too
#guard verdict (secretRecord fixedOneMachine) "(always (implies (on Record) (and (identified receiver) (identified sender))))" == "proved"

-- a deployment changes no state: the same graph and the same verdict with and without it
def undeployed := (placeOrder.splitOn "-- The Bank outside").head!
#guard undeployed.length < placeOrder.length
#guard str (call "session_check" [("lean", Json.str undeployed)]) "states" == str (call "session_check" [("lean", Json.str placeOrder)]) "states"
#guard verdict undeployed "(precedes (on Charge) (on Receipt))" == verdict placeOrder "(precedes (on Charge) (on Receipt))"
-- without a deployment both link atoms are false everywhere, and the review says nothing of secrets
#guard verdict undeployed "(never (or (onNet) (sealed)))" == "proved"
#guard !((kinds (review undeployed)).contains "secret")

-- the atoms' forms: bare and JSON accepted, an argument refused
#guard verdict placeOrder "(possibly onNet)" == "proved"
#guard str (call "session_ctl" [("lean", Json.str placeOrder), ("formula", Json.mkObj [("possibly", Json.str "sealed")])]) "verdict" == "proved"
#guard (str (call "session_ctl" [("lean", Json.str placeOrder), ("formula", Json.str "(onNet Shop)")]) "error").contains "onNet takes nothing"

end LeanFM.Session.TransportTests
