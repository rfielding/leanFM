import LeanFM.Session.ActorView
import LeanFM.Session.Dataset
import LeanFM.SessionTools
import LeanFM.SessionTools.All
import LeanFM.SessionTools.ProtocolView
import LeanFM.Session.Load
import LeanFM.Session.Deadlines

/-! Tests for selfhost.session.actor and selfhost.session.dataset (decision session-explorer): one
role's view keeps exactly that role's steps and the whole protocol's payload numbers; a dataset's
walks all conform, end or are counted as not ended, are bounded, and a probability layer's weights
show up in the frequencies. -/
namespace LeanFM.Session.ExploreTests
open Lean LeanFM LeanFM.Session LeanFM.SessionTools

deriving instance Inhabited for LeanFM.SessionTools.Protocol

def shopText : String := "protocol Shop (Client, Shop, Bank) {
  o: Order from Client to Shop route \"POST /orders\";
  choice {
    c: Charge from Shop to Bank route \"POST /charges\";
    choice {
      Paid from Bank to Shop cause c status 200;
      Confirmed from Shop to Client cause o status 201;
    } or {
      Declined from Bank to Shop cause c status 402;
      Rejected from Shop to Client cause o status 402;
    }
  } or {
    OutOfStock from Shop to Client cause o status 409;
  }
}"

def args (text : String) (extra : List (String × Json) := []) : Json := Json.mkObj ([("lean", Json.str text)] ++ extra)
def shop : Protocol := (parseProtocol (args shopText)).toOption.get!
def labelsOf (g : Global String) : List String := g.messages.map (·.label)
def str (r : Except String Json) (k : String) : String :=
  match r with | .ok j => (j.getObjValAs? String k).toOption.getD "" | .error e => "error: " ++ e
def nat (r : Except String Json) (k : String) : Nat :=
  match r with | .ok j => (j.getObjValAs? Nat k).toOption.getD 0 | .error _ => 0
def refused (r : Except String Json) (needle : String) : Bool :=
  match r with | .error e => (e.splitOn needle).length > 1 | .ok _ => false

/-! ## One role's view -/

-- the role's steps, exactly: every message it sends or receives, and no other
#guard labelsOf (shop.global.restrict "Bank") == ["Charge", "Paid", "Declined"]
#guard labelsOf (shop.global.restrict "Client") == ["Order", "Confirmed", "Rejected", "OutOfStock"]
#guard shop.roles.all fun r => (shop.global.restrict r).messages.all fun i => i.src == r || i.dst == r
#guard shop.roles.all fun r =>
  (shop.global.messages.filter fun i => i.src == r || i.dst == r).map (·.label) == labelsOf (shop.global.restrict r)
-- lifelines: the role and its peers, in the protocol's order
#guard ActorView.lanes shop.roles "Bank" shop.global == ["Shop", "Bank"]
#guard ActorView.lanes shop.roles "Shop" shop.global == ["Client", "Shop", "Bank"]
-- a frame the role sees nothing of is dropped; a choice keeps an empty branch for "nothing here"
#guard match shop.global.restrict "Bank" with
  | .choice [.msg _ _, .done] _ => true
  | _ => false

-- directions, peers and routes, with the payload numbers the proto file uses
#guard (ActorView.rows shop.global "Bank").map (fun r => (r.label, r.direction, r.peer, r.field)) ==
  [("Charge", "receives", "Shop", some 17), ("Paid", "sends", "Shop", some 18), ("Declined", "sends", "Shop", some 20)]
#guard (ActorView.serves (ActorView.rows shop.global "Shop")).map (·.route) == [some "POST /orders"]
#guard (ActorView.calls (ActorView.rows shop.global "Shop")).map (·.route) == [some "POST /charges"]
#guard match Session.Types.proto shop.types (labelsOf shop.global).eraseDups "shop" with
  | .ok t => (t.splitOn "Charge charge = 17;").length == 2 && (t.splitOn "Declined declined = 20;").length == 2
  | .error _ => false

-- the tool
#guard str (actor (args shopText [("role", "Bank")])) "verdict" == "projected"
#guard str (actor (args shopText [("role", "Shop")])) "reading" ==
  "Shop as Shop sees it: sends 4 messages, receives 3; serves 1 route, calls 1 route; peers: Client, Bank"
#guard match actor (args shopText [("role", "Shop")]) with
  | .ok j => match j.getObjValAs? String "openapiYaml" with
    | .ok y => (y.splitOn "/orders").length > 1 && (y.splitOn "/charges").length == 1
    | .error _ => false
  | .error _ => false
-- never: a role the protocol does not have, or no role
#guard refused (actor (args shopText [("role", "Mallory")])) "Mallory is not a role of Shop"
#guard refused (actor (args shopText)) "role is required"

/-! ## Datasets -/

def walks (text : String) (n : Nat) (seed : Nat := 1) : Array Dataset.Run :=
  match parseProtocol (args text) with
  | .ok p => (Dataset.walkMany p.global seed n).toOption.getD #[]
  | .error _ => #[]

-- every walk is a session the protocol allows, from start to end (conformance by construction)
#guard (walks shopText 300).size == 300
#guard (walks shopText 300).all (·.ended)
#guard ((walks shopText 300).toList.zipIdx.all fun (r, i) =>
  (shop.global.conforms (r.log (toString i))).all (·.problem.isNone))
-- the same seed gives the same dataset; another seed another one
#guard (walks shopText 50).toList.map Dataset.pathKey == (walks shopText 50).toList.map Dataset.pathKey
#guard (walks shopText 50 1).toList.map Dataset.pathKey != (walks shopText 50 2).toList.map Dataset.pathKey

def shopData : Except String Json := dataset (args shopText [("sessions", toJson (2000 : Nat))])
#guard str shopData "verdict" == "generated"
#guard nat shopData "sessions" == 2000 && nat shopData "ended" == 2000 && nat shopData "distinctPaths" == 3
#guard str shopData "basis" == "walk"
-- an unweighted protocol's frequencies are said to describe the walker, never the system
#guard ((str shopData "reading").splitOn "these frequencies describe the walker, not the system").length == 2

-- never: a session reported ended when it was cut at the event limit
def forever : String := "protocol Forever (A, B) { loop L { Ping from A to B; continue L; } }"
#guard (walks forever 2).all fun r => r.truncated && !r.ended && r.steps.size == Dataset.maxSessionEvents
#guard ((str (dataset (args forever [("sessions", toJson (3 : Nat))])) "reading").splitOn "3 did not end").length == 2
-- never: an unbounded request (sessions, or events in all)
#guard refused (dataset (args shopText [("sessions", toJson (0 : Nat))])) "sessions must be 1 to 10000"
#guard refused (dataset (args shopText [("sessions", toJson (10001 : Nat))])) "sessions is at most 10000"
-- the event bound refuses rather than truncates (the tool's 1000000 is checked in MCPTests, compiled)
#guard match parseProtocol (args forever) with
  | .ok p => match Dataset.walkCounts p.global 1 3 (bound := 1000) with
    | .error e => (e.splitOn "would exceed 1000 events after 1 sessions").length == 2
    | .ok _ => false
  | .error _ => false
-- counting as the sessions are made gives the same summary as counting them afterwards
#guard match parseProtocol (args shopText) with
  | .ok p => match Dataset.walkCounts p.global 1 200 with
    | .ok a => a.summary "steps" == Dataset.summary (walks shopText 200) "steps"
    | .error _ => false
  | .error _ => false
-- a protocol whose parallel branches interleave says its paths are orders, not outcomes
-- three branches of three messages: 9!/(3!^3) = 1680 orders, so 12 sessions all but surely differ
def interleave : String := "protocol I (A, B, C, D) { parallel { A1 from A to D; A2 from A to D; A3 from A to D; } and { B1 from B to D; B2 from B to D; B3 from B to D; } and { C1 from C to D; C2 from C to D; C3 from C to D; } }"
#guard ((str (dataset (args interleave [("sessions", toJson (12 : Nat))])) "reading").splitOn "parallel branches interleave").length == 2
-- never: a dataset of a protocol with issues
#guard refused (dataset (args "protocol Bad (A, B, C) { choice { X from A to B; } or { Y from C to B; } }")) "fix protocol issues"

/-! ## A probability layer's weights show in the frequencies -/

def coin : String := "protocol Coin (A, B) {
  Flip from A to B;
  choice at B using declared(\"coin\") {
    probability 1/2:
      Heads from B to A;
  } or {
    probability 1/2:
      Tails from B to A;
  }
}"

def tosses : String := "protocol Tosses (A, B) {
  loop Toss {
    Flip from A to B;
    choice at B using declared(\"coin\") {
      probability 1/2:
        Heads from B to A;
        continue Toss;
    } or {
      probability 1/2:
        Tails from B to A;
    }
  }
}"

def countOf (r : Except String Json) (message : String) : Nat :=
  match r with
  | .ok j => match j.getObjValD "messages" with
    | .arr a => (a.toList.find? fun m => (m.getObjValAs? String "message").toOption == some message).bind
        (fun m => (m.getObjValAs? Nat "count").toOption) |>.getD 0
    | _ => 0
  | .error _ => 0

-- 4000 fair tosses: heads within four standard deviations (about 32) of 2000
def coinData : Except String Json := dataset (args coin [("sessions", toJson (4000 : Nat))])
#guard str coinData "basis" == "weighted"
#guard let h := countOf coinData "Heads from B to A"; 1872 <= h && h <= 2128
-- a geometric loop: one Tails per session, and heads per session averaging 1 (sd of the total about 89)
def tossData : Except String Json := dataset (args tosses [("sessions", toJson (4000 : Nat))])
#guard countOf tossData "Tails from B to A" == 4000
#guard let h := countOf tossData "Heads from B to A"; 3640 <= h && h <= 4360

-- the sampler itself: a fair choice drawn 20000 times in a row is fair and does not alternate
-- (a ticket from an LCG's low bits would alternate, so a 1/2 choice repeated would never repeat)
def draws : List Nat := Id.run do
  let mut s := 7
  let mut out : Array Nat := #[]
  for _ in [0:20000] do
    match Generative.choose [Overlay.Q.mk 1 2, Overlay.Q.mk 1 2] s with
    | .ok (i, s') => out := out.push i; s := s'
    | .error _ => pure ()
  return out.toList
#guard draws.length == 20000
#guard let z := (draws.filter (· == 0)).length; 9717 <= z && z <= 10283
#guard let same := ((draws.zip draws.tail).filter fun (a, b) => a == b).length; 9717 <= same && same <= 10283


/-! Each tree node carries the lines it comes from (selfhost.session.explorer): a block from its keyword
to its closing brace, each branch its own braces, each message its own line in order. -/
def linesText : String := "protocol Shop (Client, Shop, Bank) {
  o: Order from Client to Shop;
  choice {
    c: Charge from Shop to Bank;
    choice {
      Paid from Bank to Shop cause c;
      Done from Shop to Client cause o;
    } or {
      Declined from Bank to Shop cause c;
      Done from Shop to Client cause o;
    }
  } or {
    loop Wait {
      Busy from Shop to Client;
      choice {
        Retry from Client to Shop;
        continue Wait;
      } or {
        GiveUp from Client to Shop;
      }
    }
  }
}"
def linesNodes : List (String × Option Nat × Option Nat) :=
  match parseProtocol (args linesText) with
  | .ok p => let (ns, _, _) := Outline.tree linesText p.name p.global []
             ns.toList.map fun n => (n.label, n.first, n.last)
  | .error _ => []
def linesOf (label : String) : List (Option Nat × Option Nat) := (linesNodes.filter (·.1 == label)).map (·.2)
#guard linesOf "Shop decides: choice of 2" == [(some 3, some 22)]
-- a block's keyword line, separators and closing brace are its own: branch 1 starts after choice {,
-- branch 2 after } or {, and the closing } is no branch's (selfhost.mcp.protocol-view)
#guard (linesNodes.filter (·.1 == "branch 1")).head?.map (·.2) == some (some 4, some 11)
#guard (linesNodes.filter (·.1 == "branch 2")).head?.map (·.2) == some (some 9, some 10)
#guard (linesNodes.filter (·.1 == "branch 2")).map (·.2) == [(some 9, some 10), (some 13, some 21), (some 19, some 19)]
#guard linesOf "Bank decides: choice of 2" == [(some 5, some 11)]
#guard linesOf "loop Wait" == [(some 13, some 21)]
#guard linesOf "Order: Client -> Shop" == [(some 2, some 2)]
-- two uses of Done: each its own line
#guard linesOf "Done: Shop -> Client" == [(some 7, some 7), (some 10, some 10)]
#guard linesOf "GiveUp: Client -> Shop" == [(some 19, some 19)]
-- a statement continued over lines holds them up to its semicolon; one in a string or after -- is no end
def contText : String := "protocol P (S, T) {
  q: Ask from S to T route \"POST /a;b\" -- not; here
     handled by X.onAsk;
  a: Answer from T to S cause q
     status 200;
  Done at S;
}"
def contOf (label : String) : List (Option Nat × Option Nat) :=
  match parseProtocol (args contText) with
  | .ok p => let (ns, _, _) := Outline.tree contText p.name p.global []
             (ns.toList.filter (·.label == label)).map fun n => (n.first, n.last)
  | .error _ => []
#guard contOf "Ask: S -> T" == [(some 2, some 3)]
#guard contOf "Answer: T -> S" == [(some 4, some 5)]
#guard contOf "Done at S" == [(some 6, some 6)]

-- possible should mean handled: the view's answer names B, which no requirement names, and its line
def handledText : String := "protocol P (S, T) {
  A from S to T;
  choice {
    B from T to S;
  } or {
    C from T to S;
  }
}

requirements {
  AThenC \"A can lead to C\" => P satisfies (leadsTo (on A) (on C));
}"
#guard match protocolView (Json.mkObj [("lean", Json.str handledText)]) with
  | .ok j => (j.getObjValD "unhandled").getObjValD "labels" == toJson ["B"] && (j.getObjValD "unhandled").getObjValD "lines" == toJson [4] &&
    (((j.getObjValD "unhandled").getObjValD "questions").getArrVal? 0).toOption.any fun q =>
      q.getObjValD "label" == Json.str "B" && q.getObjValD "line" == toJson (4 : Nat) &&
      ((q.getObjValAs? String "question").toOption.getD "").startsWith "The protocol allows B, and no requirement says what follows it."
  | .error _ => false
-- B may end the conversation, so nothing is offered: the question says so and asks
#guard match protocolView (Json.mkObj [("lean", Json.str handledText)]) with
  | .ok j => (((j.getObjValD "unhandled").getObjValD "questions").getArrVal? 0).toOption.any fun q =>
      ((q.getObjValAs? String "question").toOption.getD "").endsWith "The protocol may stop after it. What must?" && q.getObjValD "ears" == Json.null
  | .error _ => false
-- what the protocol says follows an unnamed label is offered as EARS, read back to the CTL it means, proved
def offerText : String := "protocol P (S, T) {
  A from S to T;
  choice {
    B from T to S;
    D from S to T;
  } or {
    C from T to S;
  }
}

requirements {
  AThenC \"A can lead to C\" => P satisfies (leadsTo (on A) (on C));
}"
#guard match protocolView (Json.mkObj [("lean", Json.str offerText)]) with
  | .ok j => (((j.getObjValD "unhandled").getObjValD "questions").getArr?.toOption.getD #[]).any fun q =>
      q.getObjValD "label" == Json.str "B" && q.getObjValD "ears" == Json.str "WHEN `B` is sent THE SYSTEM SHALL send `D` next" &&
      q.getObjValD "formula" == Json.str "(stronglyImplies (on B) (allNext (on D)))" && q.getObjValD "verdict" == Json.str "proved"
  | .error _ => false
-- negative: D ends the conversation; no offer is made for it
#guard match protocolView (Json.mkObj [("lean", Json.str offerText)]) with
  | .ok j => (((j.getObjValD "unhandled").getObjValD "questions").getArr?.toOption.getD #[]).any fun q =>
      q.getObjValD "label" == Json.str "D" && q.getObjValD "ears" == Json.null
  | .error _ => false
-- what follows may come from an included protocol: the offer names it, and its CTL reads back the same
def includedText : String := "protocol Q (S, T) {\n  R from T to S;\n}\nprotocol P (S, T) {\n  A from S to T;\n  include Q S T;\n}\n"
#guard match parseProtocol (Json.mkObj [("lean", Json.str includedText), ("protocolName", "P")]) with
  | .ok p => (offersOf p ["A"]).map (·.2.2) == [some ("WHEN `A` is sent THE SYSTEM SHALL send `R` next", "(stronglyImplies (on A) (allNext (on R)))")]
  | .error _ => false
-- several labels answered together (one state graph, one batch of formulas) get what each alone gets,
-- in order: R follows A, and nothing follows R, which ends the conversation, so it has no offer
#guard match parseProtocol (Json.mkObj [("lean", Json.str includedText), ("protocolName", "P")]) with
  | .ok p => offersOf p ["R", "A"] == [("R", ([], true), none),
      ("A", (["R"], false), some ("WHEN `A` is sent THE SYSTEM SHALL send `R` next", "(stronglyImplies (on A) (allNext (on R)))"))]
  | .error _ => false
-- in a run, the unnamed labels it took: a simulated run of handledText takes B in some session
#guard match protocolView (Json.mkObj [("lean", Json.str handledText), ("source", "simulated"), ("sessions", toJson (20 : Nat))]) with
  | .ok j => (j.getObjValD "unhandled").getObjValD "taken" == toJson ["B"] && (j.getObjValD "unhandled").getObjValD "takenLines" == toJson [4]
  | .error _ => false
#guard match protocolView (Json.mkObj [("lean", Json.str handledText)]) with
  | .ok j => (j.getObjValD "unhandled").getObjValD "taken" == toJson ([] : List String)
  | .error _ => false
-- a protocol no formula speaks of has no marks
#guard match protocolView (Json.mkObj [("example", "ride")]) with
  | .ok j => j.getObjValD "unhandled" == Json.null
  | .error _ => false

/-! A node drawn alone (selfhost.mcp.protocol-view): Ride's first choice is drawn without the
Request before it, with the roles it uses in the protocol's order; a message node draws one
message; a node past the end is refused naming the count; node 0 draws the whole protocol. -/
def rideNode (k : Nat) : Except String Json := explore (Json.mkObj [("example", "ride"), ("node", toJson k)])
def rideStr (k : Nat) (field : String) : String := match rideNode k with
  | .ok j => (j.getObjValAs? String field).toOption.getD ""
  | .error e => e
def rideRoles (k : Nat) : List String := match rideNode k with
  | .ok j => ((j.getObjValD "roles").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  | .error _ => []
-- node 4 is the Driver's choice, node 1 the Request, as the outline numbers them
#guard rideStr 4 "kind" == "choice"
#guard (rideStr 4 "svg").contains "Accept" && (rideStr 4 "svg").contains "Decline" && !(rideStr 4 "svg").contains "Request"
#guard rideRoles 4 == ["Rider", "Platform", "Driver"]
#guard rideStr 1 "kind" == "message" && rideRoles 1 == ["Rider", "Platform"]
#guard (rideStr 1 "svg").contains "Request" && !(rideStr 1 "svg").contains "Offer"
#guard (rideStr 1 "reading").startsWith "Request: Rider -> Platform: 1 message"
#guard match rideNode 999 with | .error e => e.contains "it has 35 nodes" | .ok _ => false
#guard (rideStr 0 "svg").contains "Request" && (rideStr 0 "svg").contains "Payout"
-- protocol_view answers the outline and node 0's drawing in one answer
#guard match protocolView (Json.mkObj [("example", "ride")]) with
  | .ok j => (j.getObjValAs? String "tool").toOption == some "protocol_view" &&
      ((j.getObjValD "tree").getArr?.toOption.map (·.size)) == some 35 &&
      ((j.getObjValD "drawing").getObjValAs? Nat "node").toOption == some 0
  | .error _ => false

-- a simulated run: only the Driver choice's events, each at its statement's line (Accept on 15,
-- Decline on 40), fewer than the run's; outline false answers no tree
def rideRun (k : Nat) (extra : List (String × Json) := []) : Json :=
  match protocolView (Json.mkObj (([("example", Json.str "ride"), ("node", toJson k), ("source", Json.str "simulated"), ("outline", Json.bool false)] : List (String × Json)) ++ extra)) with
  | .ok j => j | .error e => Json.str e
def runOf (j : Json) : Json := (j.getObjValD "drawing").getObjValD "run"
def runLabels (j : Json) : List (String × Nat) :=
  (((runOf j).getObjValD "events").getArr?.toOption.getD #[]).toList.filterMap fun e =>
    match e.getObjValAs? String "label", e.getObjValAs? Nat "line" with
    | .ok l, .ok n => some (l, n) | _, _ => none
#guard (rideRun 4).getObjValD "tree" == Json.null
#guard (runLabels (rideRun 4)).all fun (l, n) => (l, n) ∈ [("Accept", 15), ("Assigned", 16), ("Wait", 19), ("Go", 20), ("Pickup", 21),
  ("Short", 24), ("Fare", 25), ("Payout", 26), ("Long", 29), ("Cancel", 35), ("CancelFee", 36), ("Decline", 40), ("Searching", 41)]
#guard !(runLabels (rideRun 4)).isEmpty && !((runLabels (rideRun 4)).any (·.1 == "Request"))
#guard ((runOf (rideRun 4)).getObjValAs? Nat "inPart").toOption.getD 0 < ((runOf (rideRun 4)).getObjValAs? Nat "total").toOption.getD 0
#guard (runLabels (rideRun 1)) == [("Request", 10)]
-- nothing takes time: the load says so and how to give service times, not a row of zeros; with a
-- service time it is timed (selfhost.session.load)
def loadOf (j : Json) : Json := (runOf j).getObjValD "load"
#guard (loadOf (rideRun 0)).getObjValD "timed" == Json.bool false &&
  (((loadOf (rideRun 0)).getObjValAs? String "reading").toOption.getD "").contains "nothing takes time in this run, so it has no load to show; give service times"
-- LeanFM's own protocol has no declared delays: no time passes, so no timeline, and its eventuallies collapse
def ownText : String := include_str "../LLMGenerated/LeanFM.leanfm"
def ownRun : Json := match protocolView (Json.mkObj [("lean", Json.str ownText), ("source", "simulated"), ("outline", Json.bool false)]) with
  | .ok j => j | .error e => Json.str e
#guard ((loadOf ownRun).getObjValD "timeline").getObjValD "svg" == Json.null &&
  ((((loadOf ownRun).getObjValD "timeline").getObjValAs? String "reading").toOption.getD "").startsWith "no time passes in this run"
#guard ((runOf ownRun).getObjValD "deadlines").getObjValD "untimed" == Json.bool true
-- a recorded run with no log to read says so in place of the run; the drawing is still answered
def noLog : Json := match protocolViewWith (Json.mkObj [("lean", Json.str ownText), ("source", "actual"), ("serverLog", "missing"), ("outline", Json.bool false)]) none with
  | .ok (j, _) => j.getObjValD "drawing"
  | .error e => Json.str e
#guard (((noLog.getObjValD "run").getObjValAs? String "unread").toOption.getD "").startsWith "no recorded run to show"
#guard ((noLog.getObjValAs? String "svg").toOption.getD "").startsWith "<svg"
-- a recorded run holds every event of its log, not the first ones an answer to a client is cut to
def manyLog : String := String.join ((List.range 40).map fun i =>
  s!"\{\"type\":\"leanFM\",\"id\":\"p{i}\",\"session\":\"s{i}\",\"label\":\"M\",\"from\":\"A\",\"to\":\"B\",\"ts\":\"{i * 1000}\"}\n")
def manyRun : Json := match protocolViewWith (Json.mkObj [("lean", Json.str "protocol P (A, B) { M from A to B; }"), ("source", "actual"),
    ("log", Json.str manyLog), ("outline", Json.bool false), ("limits", Json.mkObj [("resultChars", toJson (1500 : Nat))])]) none with
  | .ok (j, _) => (j.getObjValD "drawing").getObjValD "run"
  | .error e => Json.str e
#guard manyRun.getObjValD "total" == toJson (40 : Nat)
-- a recorded run's measured timeline: an answer whose cause one writer wrote is a bar on its sender's row
def mtEvs : Array Deadlines.Ev := #[
  { index := 1, id := 1, label := "Ask", cause := none, time := some 0, writer := "w", session := "s" },
  { index := 2, id := 2, label := "Answer", cause := some 1, time := some 5, writer := "w", session := "s" },
  { index := 3, id := 3, label := "Other", cause := some 1, time := some 7, writer := "x", session := "s" }]
def mtPart (ids : List Nat) : List Json := ids.map fun i => Json.mkObj [("id", toJson i), ("src", "B"), ("session", "s")]
#guard (measuredTimelineJson (Json.mkObj []) (mtPart [2, 3]) mtEvs).getObjValD "bars" == toJson (1 : Nat)
#guard (((measuredTimelineJson (Json.mkObj []) (mtPart [2, 3]) mtEvs).getObjValAs? String "svg").toOption.getD "").startsWith "<svg"
-- negative: a latency across two writers' clocks is never drawn
#guard (measuredTimelineJson (Json.mkObj []) (mtPart [3]) mtEvs).getObjValD "svg" == Json.null
#guard (((measuredTimelineJson (Json.mkObj []) (mtPart [3]) mtEvs).getObjValAs? String "reading").toOption.getD "").startsWith "no answer in the part"
-- a log that names no writer is one writer's, as the deadlines count it
def mtNoWriter : Array Deadlines.Ev := mtEvs.map fun e => { e with writer := "" }
#guard (measuredTimelineJson (Json.mkObj []) (mtPart [2, 3]) mtNoWriter).getObjValD "bars" == toJson (2 : Nat)
-- negative: a recorded log's latencies are measured, so its deadline rows stay even when no simulation expects one
#guard !deadlinesUntimed "actual" ["no expected deadline: nothing on its path takes time in the simulated run; give service times"]
#guard deadlinesUntimed "simulated" ["no expected deadline: nothing on its path takes time in the simulated run; give service times", "no occurrence in a simulated run to expect a deadline from"]
#guard !deadlinesUntimed "simulated" ["no expected deadline: nothing on its path takes time in the simulated run; give service times", "declared by obligation O"]
-- negative: the ride's declared delays pass time, so it keeps its timeline
#guard (((loadOf (rideRun 0)).getObjValD "timeline").getObjValAs? String "svg").toOption.any (·.startsWith "<svg")
#guard (loadOf (rideRun 0 [("service", Json.mkObj [("Request", Json.str "20 ms")])])).getObjValD "timed" == Json.bool true &&
  (((loadOf (rideRun 0 [("service", Json.mkObj [("Request", Json.str "20 ms")])])).getObjValAs? String "reading").toOption.getD "").contains "throughput"
#guard match protocolView (Json.mkObj [("example", "ride"), ("source", "dreamt")]) with
  | .error e => e.contains "possible, simulated or actual" | .ok _ => false
#guard match protocolView (Json.mkObj [("example", "ride"), ("source", "actual")]) with
  | .error e => e.contains "serverLog" | .ok _ => false

/-! A run's performance (selfhost.session.load): two sessions of one message each, served by S in
100 ms on average. -/
def twoEvs : Array Load.Ev := #[{ id := 1, session := 1, prior := [], time := 0, role := "S", label := "A" },
  { id := 2, session := 2, prior := [], time := 0, role := "S", label := "A" }]
def twoRun (cap : Nat) (rate : Option Float) : Load.Result :=
  Load.run twoEvs ["S"] { capacity := [("S", cap)], service := [("A", 100)], rate, seed := 7 }
#guard (twoRun 0 none).capacity == 10 && (twoRun 0 none).limiting == "S" && (twoRun 0 none).rate == 8
#guard (twoRun 0 none).done.size == 2 && (twoRun 0 none).done.all fun d => d.finish ≥ d.ready
-- both arrive at once: with capacity 0 the second sender is blocked, with 1 it waits in the queue
#guard ((twoRun 0 (some 1e9)).done.any fun d => d.blocked > 0) && ((twoRun 0 (some 1e9)).done.all fun d => d.wait == 0)
#guard ((twoRun 1 (some 1e9)).done.any fun d => d.wait > 0) && ((twoRun 1 (some 1e9)).done.all fun d => d.blocked == 0)
-- the load curve: 8 points, latency climbing past the capacity; none when nothing takes time
#guard let pts := Load.curve twoEvs ["S"] { capacity := [("S", 1)], service := [("A", 100)], rate := none, seed := 7 } 10
  pts.length == 8 && (pts.getLast?.map (·.2.2)).getD 0 ≥ (pts.head?.map (·.2.2)).getD 0
-- the timeline: a bar per served event, each finishing after it starts, whole sessions up to a bound
#guard (Load.timeline twoEvs (twoRun 1 (some 1e9)).done).1.size == 2 && (Load.timeline twoEvs (twoRun 1 (some 1e9)).done).2 == 2
#guard (Load.timeline twoEvs (twoRun 1 (some 1e9)).done).1.all fun b => b.finish ≥ b.start && b.start ≥ b.ready
#guard (Load.timeline twoEvs (twoRun 1 (some 1e9)).done 1).2 == 1 && (Load.timeline twoEvs (twoRun 1 (some 1e9)).done 0).1.isEmpty
#guard Load.durationMs? "20 ms" == some 20 && Load.durationMs? "1.5 seconds" == some 1500 && Load.durationMs? "2 minutes" == some 120000
#guard Load.durationMs? "-1 ms" == none && Load.durationMs? "ms" == none && Load.durationMs? "1.2.3 ms" == none
#guard Load.sig3 0.0603 == "0.0603" && Load.sig3 1.18 == "1.18" && Load.sig3 947 == "947"
#guard Load.sig3 (-18.6) == "-18.6" && Load.sig3 0 == "0"
-- ride with service times: 100 sessions, Platform limits, the parameters echoed, events timed
def rideLoad : Json := rideRun 0 [("service", Json.mkObj [("Request", "400 ms"), ("Wait", "300 ms"), ("Fare", "200 ms")])]
-- its checks, the run simulated once for all of them, each failure named: the reading, Platform
-- limiting, the parameters echoed and events timed; the measured run's probabilities; the money it
-- moves per session (nets sum to zero, the Platform keeps the difference); its minutes of declared
-- delay leave the timeline mostly idle, stretches shortened with breaks; the load curve under service
-- times; deadlines proposed from the run, and never late by its own measure
#eval show IO Unit from do
  let r := runOf rideLoad
  let checks : List (String × Bool) := [
    ("reading: 100 sessions",
     (((r.getObjValD "load").getObjValAs? String "reading").toOption.any (·.startsWith "100 sessions"))),
    ("capacity: limited by Platform",
     (((r.getObjValD "load").getObjValAs? String "capacity").toOption.any (·.endsWith "limited by Platform"))),
    ("parameters echo the service time",
     (((((r.getObjValD "load").getObjValD "parameters").getObjValD "service").getObjValAs? String "Request").toOption == some "400.0 ms")),
    ("timeline drawn with sessions and Platform",
     ((((r.getObjValD "load").getObjValD "timeline").getObjValAs? String "svg").toOption.any fun svg =>
      svg.startsWith "<svg" && (svg.splitOn "<title>session 1 ").length > 1 && (svg.splitOn ">Platform</text>").length > 1)),
    ("timeline bars bounded",
     ((((r.getObjValD "load").getObjValD "timeline").getObjValAs? Nat "bars").toOption.any (fun n => n > 0 && n ≤ 200))),
    ("events timed and blocked",
     (((r.getObjValD "events").getArrVal? 0).toOption.any fun e => (e.getObjVal? "at").isOk && (e.getObjVal? "blocked").isOk)),
    ("probabilities: each branch equally likely",
     ((((r.getObjValD "load").getObjValD "parameters").getObjValAs? String "probabilities").toOption == some "each branch of a choice equally likely")),
    ("money: nets sum to zero, the Platform keeps the difference",
     (let nets := (((r.getObjValD "load").getObjValD "money").getObjValD "nets").getArr?.toOption.getD #[]
      let of (x : String) : Float := ((nets.find? fun n => n.getObjValD "role" == Json.str x).bind fun n => (n.getObjValD "perSession").getNum?.toOption.map (·.toFloat)).getD 0
      nets.size == 3 && of "Platform" > 0 && of "Rider" < 0 && (of "Platform" + of "Rider" + of "Driver").abs < 0.001)),
    ("money reading names Rider and Platform",
     ((((r.getObjValD "load").getObjValD "money").getObjValAs? String "reading").toOption.any fun t =>
      (t.splitOn "Rider -").length > 1 && (t.splitOn "Platform +").length > 1)),
    ("idle stretches shortened, with breaks",
     (let tl := (r.getObjValD "load").getObjValD "timeline"
      (tl.getObjValAs? Nat "shortened").toOption.any (· > 0) && (((tl.getObjValAs? String "svg").toOption.getD "").splitOn "class=\"gapbreak\"").length > 1)),
    ("load curve of 8 points",
     ((((r.getObjValD "load").getObjValD "curve").getObjValD "points").getArr?.toOption.map (·.size) == some 8)),
    ("load curve drawn",
     (((r.getObjValD "load").getObjValD "curve").getObjValAs? String "svg").toOption.any (·.startsWith "<svg")),
    ("Offer to Accept: a proposed deadline, nothing counted late",
     ((((r.getObjValD "deadlines").getObjValD "pairs").getArr?.toOption.getD #[]).find? fun x =>
        (x.getObjValAs? String "cause").toOption == some "Offer" && (x.getObjValAs? String "answer").toOption == some "Accept").any fun x =>
      ((x.getObjValAs? String "deadlineFrom").toOption.getD "").startsWith "proposed: the 95th percentile of this run (100 simulated sessions" &&
      (x.getObjVal? "proposed").isOk && !(x.getObjVal? "lateCount").isOk && !(x.getObjVal? "deadline").isOk),
    ("never late by its own measure",
     (((r.getObjValD "deadlines").getObjValAs? String "reading").toOption.any (·.endsWith "; 0 occurrences past their deadline")))
  ]
  for (name, ok) in checks do
    unless ok do throw (IO.userError s!"rideLoad: {name} failed")
#guard [("service", Json.mkObj [("Nope", "1 ms")]), ("service", Json.mkObj [("Request", "-1 ms")]), ("capacity", Json.mkObj [("Ghost", toJson (1 : Nat))]), ("rate", toJson (0 : Nat))].all fun kv =>
  match protocolView (Json.mkObj [("example", "ride"), ("source", "simulated"), ("outline", Json.bool false), kv]) with
  | .error _ => true | .ok _ => false

-- measured branch weights (selfhost.session.load): a choice takes the branch the log took more often
def abG : Global String := .sessions (.choice [.msg { src := "X", dst := "Y", label := "A" } .done, .msg { src := "X", dst := "Y", label := "B" } .done] .done) .done
def weightedCount (w : List (String × Nat)) (l : String) : Nat := ((abG.simulate 3 200 40 4 10000 w).filter (·.label == l)).size
#guard weightedCount [("A", 99)] "A" > 150 && weightedCount [("A", 99)] "B" > 0
#guard weightedCount [] "A" > 60 && weightedCount [] "B" > 60
#guard Sim.firstLabel (.box "P" (.loop "L" (.msg { src := "X", dst := "Y", label := "A" } .done)) .done : Global String) == some "A"

#guard (((runOf (rideRun 0 [("sessions", toJson (20 : Nat))])).getObjValD "load").getObjValD "curve") == Json.null
/-! Deadline expectations (selfhost.session.deadlines). -/
def dEvs : Array Deadlines.Ev := #[
  { index := 1, id := 1, label := "Req", cause := none, time := some 0, writer := "w" },
  { index := 2, id := 2, label := "Resp", cause := some 1, time := some 30, writer := "w" },
  { index := 3, id := 3, label := "Req", cause := none, time := some 100, writer := "w" },
  { index := 4, id := 4, label := "Resp", cause := some 3, time := some 150, writer := "other" }]
#guard (Deadlines.pairs dEvs).size == 1 && (Deadlines.pairs dEvs)[0]!.occs.size == 1 && (Deadlines.pairs dEvs)[0]!.unmeasured == 1
#guard ((Deadlines.pairs dEvs)[0]!.occs[0]!).ms == 30 && (Deadlines.stats (Deadlines.pairs dEvs)[0]!).any (·.p95 == 30)
#guard (Deadlines.late (Deadlines.pairs dEvs)[0]! 20).size == 1 && (Deadlines.late (Deadlines.pairs dEvs)[0]! 30).size == 0
def fastText : String := "protocol P (A, B) {
  r: Req from A to B;
  clock c = time(r);
  obligation Fast on B {
    trigger c;
    require Resp within 5 ms;
    on breach record Slow;
  }
  Resp from B to A cause r;
}"
#guard match Text.parse fastText none with
  | .ok parsed => Deadlines.declared parsed.body == [{ name := "Fast", cause := "Req", answer := "Resp", withinMs := 5 }]
  | .error _ => false
def fastRun : Json := match protocolView (Json.mkObj [("lean", Json.str fastText), ("node", toJson (0 : Nat)), ("source", "simulated"), ("outline", Json.bool false),
    ("service", Json.mkObj [("Req", "20 ms")]), ("sessions", toJson (50 : Nat))]) with
  | .ok j => j | .error e => Json.str e
def fastPair : Json := ((((runOf fastRun).getObjValD "deadlines").getObjValD "pairs").getArrVal? 0).toOption.getD Json.null
#guard (fastPair.getObjValAs? String "deadlineFrom").toOption == some "declared by obligation Fast"
#guard (fastPair.getObjValAs? String "deadline").toOption == some "5.0 ms" && (fastPair.getObjValAs? Nat "lateCount").toOption.any (· > 0)

-- a requirement's leads-to is an eventually too: read from its s-expression, answered by the first
-- answer after it in the same session
#guard Deadlines.leadsTo? "(leadsTo (on Load) (or (on Drawn) (on Refused)))" == some ("Load", ["Drawn", "Refused"])
#guard Deadlines.leadsTo? "(leadsTo (on Pay) (on Charge))" == some ("Pay", ["Charge"])
#guard Deadlines.leadsTo? "(always (on Pay))" == none && Deadlines.leadsTo? "(leadsTo (on Pay) (and (on A) (on B)))" == none
def fEvs : Array Deadlines.Ev := #[
  { index := 1, id := 1, label := "Load", cause := none, time := some 0, session := "1" },
  { index := 2, id := 2, label := "Load", cause := none, time := some 5, session := "2" },
  { index := 3, id := 3, label := "Drawn", cause := none, time := some 40, session := "2" },
  { index := 4, id := 4, label := "Refused", cause := none, time := some 70, session := "1" }]
#guard (Deadlines.follows fEvs "Load" ["Drawn", "Refused"]).occs.toList.map (fun o => (o.causeAt, o.answerAt, o.ms)) == [(1, 4, 70), (2, 3, 35)]
def reqText : String := fastText ++ "
requirements {
  Answered \"Every request is answered\" => P satisfies (leadsTo (on Req) (on Resp));
}"
def reqRun : Json := match protocolView (Json.mkObj [("lean", Json.str reqText), ("node", toJson (0 : Nat)), ("source", "simulated"), ("outline", Json.bool false),
    ("service", Json.mkObj [("Resp", "20 ms")]), ("sessions", toJson (50 : Nat))]) with
  | .ok j => j | .error e => Json.str e
#guard ((((runOf reqRun).getObjValD "deadlines").getObjValD "pairs").getArr?.toOption.getD #[]).any fun x =>
  (x.getObjVal? "requirement").isOk && (x.getObjValAs? String "answer").toOption == some "Resp" && (x.getObjValAs? Nat "count").toOption == some 50

-- a run under load: N conversations, a sessions block inside each run once, inline, in its own
-- conversation (selfhost.session.load)
def innerText : String := "protocol Q (A, B, D) {
  r: Req from A to B;
  sessions { x: Read from B to D; Got from D to B cause x; }
  Resp from B to A cause r;
}"
def innerEvs : List Json := match simulateFull (Json.mkObj [("lean", Json.str innerText), ("instances", toJson (5 : Nat)), ("conversations", Json.bool true)]) with
  | .ok j => ((j.getObjValD "events").getArr?.toOption.getD #[]).toList
  | .error _ => []
def sessOf (e : Json) : String := (e.getObjValD "session").compress
#guard (innerEvs.map sessOf).eraseDups.length == 5 && innerEvs.length == 20
#guard (innerEvs.map sessOf).eraseDups.all fun s => ((innerEvs.filter (sessOf · == s)).map fun e => (e.getObjValAs? String "label").toOption.getD "") == ["Req", "Read", "Got", "Resp"]

-- nothing takes time: a 0 ms expectation is no deadline, and nothing is late
def idleRun : Json := rideRun 0 [("sessions", toJson (20 : Nat))]
#guard ((((runOf idleRun).getObjValD "deadlines").getObjValD "pairs").getArr?.toOption.getD #[]).all fun x =>
  (x.getObjValAs? String "deadline").toOption != some "0.0 ms"

-- service times measured from a log: the receiver's answer after its cause, on one writer's clock
def logEv (id : Nat) (label src dst : String) (cause : Option Nat) (ns : Nat) (writer : String := "w") : Json :=
  Json.mkObj ([("id", toJson id), ("label", Json.str label), ("src", Json.str src), ("dst", Json.str dst), ("session", "s"),
    ("sentAt", Json.str (toString ns)), ("writer", Json.str writer)] ++ (cause.map fun c => [("cause", toJson c)]).getD [])
def measuredLog : List Json := [
  logEv 1 "Read" "Server" "Disk" none 0, logEv 2 "Got" "Disk" "Server" (some 1) 10000000,
  logEv 3 "Read" "Server" "Disk" none 50000000, logEv 4 "Got" "Disk" "Server" (some 3) 80000000,
  logEv 5 "Read" "Server" "Disk" none 100000000, logEv 6 "Got" "Disk" "Server" (some 5) 120000000,
  logEv 7 "Read" "Server" "Disk" none 200000000, logEv 8 "Got" "Disk" "Server" (some 7) 900000000 "other",
  logEv 9 "Ask" "A" "Server" none 0, logEv 10 "Note" "Disk" "A" (some 9) 5000000]
#guard measureService measuredLog == [("Read", 20, 3)]
#guard match protocolView (Json.mkObj [("example", "ride"), ("source", "simulated"), ("measured", Json.bool true)]) with
  | .error e => e.contains "serverLog" | .ok _ => false

/-! Numbered diagrams (selfhost.mcp.diagrams): a part's label path finds it again after an edit. -/
def rideText : String := match explore (Json.mkObj [("example", "ride")]) with
  | .ok j => (j.getObjValAs? String "lean").toOption.getD "" | .error _ => ""
def rideEntry : Json := match explore (Json.mkObj [("example", "ride"), ("node", toJson (4 : Nat))]) with
  | .ok j => Json.mkObj [("n", toJson (22 : Nat)), ("node", toJson (4 : Nat)), ("path", j.getObjValD "path"),
      ("first", j.getObjValD "first"), ("last", j.getObjValD "last"), ("textHash", j.getObjValD "textHash")]
  | .error _ => Json.null
#guard (rideEntry.getObjValD "path") == Json.arr #["Ride", "loop Dispatch", "Driver decides: choice of 2"]
-- the same text: found where it was, unchanged
#guard match diagramAt (Json.mkObj [("lean", Json.str rideText)]) rideEntry with
  | .ok j => j.getObjValD "changed" == Json.bool false && j.getObjValD "node" == toJson (4 : Nat)
  | .error _ => false
-- two lines added above the protocol: found again by its path, two lines lower, the change said
#guard match diagramAt (Json.mkObj [("lean", Json.str ("-- a note\n-- another\n" ++ rideText))]) rideEntry with
  | .ok j => j.getObjValD "changed" == Json.bool true &&
      ((j.getObjValD "drawing").getObjValAs? Nat "first").toOption == some 15 &&
      ((j.getObjValAs? String "reading").toOption.getD "").contains "lines 13 to 43 then, lines 15 to 45 now"
  | .error _ => false
-- the choice taken out: said, naming the path
#guard match diagramAt (Json.mkObj [("lean", Json.str "protocol Ride (Rider, Platform, Driver) {\n  loop Dispatch {\n    Offer from Platform to Driver;\n    continue Dispatch;\n  }\n}\n")]) rideEntry with
  | .error e => e.contains "Ride › loop Dispatch › Driver decides: choice of 2" && e.contains "no longer has"
  | .ok _ => false

-- the log's own arrival rate: sessions less one over the time between the first and last starts
def startEv (id : Nat) (sess : String) (ns : Nat) : Json :=
  Json.mkObj [("id", toJson id), ("label", "Req"), ("src", "A"), ("dst", "B"), ("session", Json.str sess), ("sentAt", Json.str (toString ns))]
#guard (measureRate [startEv 1 "s1" 0, startEv 2 "s2" 1000000000, startEv 3 "s1" 1500000000, startEv 4 "s3" 3000000000]).map
    (fun (r, n, span) => (decide (r > 0.66 && r < 0.67), n, span)) == some (true, 3, 3)
#guard measureRate [startEv 1 "s1" 0, startEv 2 "s1" 1000000000] == none

end LeanFM.Session.ExploreTests
