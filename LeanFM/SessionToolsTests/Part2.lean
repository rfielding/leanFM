import LeanFM.SessionToolsTests.Common

/-! Part 2 of the session tools' checks (clause selfhost.mcp.session.tools); the definitions are in
Common, and LeanFM.SessionToolsTests imports every part, so the parts build in parallel. -/

namespace LeanFM.SessionToolsTests
open Lean LeanFM.SessionTools

/-! ## Lean protocol text (the main input) -/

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
  accept {
    g: Get from Client to Shop;
       Page from Shop to Client cause g;
  }
}" (Serve Role.client Role.shop) [.client, .shop]

-- the reference's Lean example checks ok through the tool, and the answer echoes the text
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

/-! ## Services: roles that take part only in nested accept blocks -/

#guard verdict loginHttp == "ok"
-- Sms serves its own sessions: it never sees the login's choices, so nothing asks it to tell them apart
#guard localOf loginHttp "Sms" == "accept {\n  receive SendCode from Auth;\n  send Queued to Auth;\n  send Text to User;\n}"
-- the roles of the login keep the sub-sessions where they happen
#guard (localOf loginHttp "Auth").contains "    accept {\n      send SendCode to Sms;\n      receive Queued from Sms;\n    }"
-- without the nested blocks, the same Sms would have to follow the retry loop, and cannot
#guard (strs (field (check (leanArgs loginInline)) "issues")).any (·.startsWith "Sms cannot tell which branch")
-- a service with two kinds of session tells them apart by the first message
#guard localOf (check (leanArgs mailer)) "Mail" == "accept {\n  offer {\n    receive Welcome from App;\n  } or {\n    receive Reset from App;\n    send Link to User;\n  }\n}"
-- negative: two kinds that start alike cannot be told apart
#guard (strs (field (check (leanArgs (mailer.replace "Reset from App to Mail" "Welcome from App to Mail"))) "issues")).contains
  "Mail serves sessions that it cannot tell apart from their first message"
-- simulated logins with their text-message sessions conform, each sub-session checked against its block
#guard verdict (conform ((leanArgs loginProtocol).setObjVal! "events" loginSim)) == "conforms"
-- negative: a text-message session that skips the gateway's answer is reported
#guard verdict (conform ((leanArgs loginProtocol).setObjVal! "events" (parse! r#"[{"id":"t1","session":"sms1","from":"Auth","to":"Sms","label":"SendCode"},{"id":"t2","session":"sms1","from":"Sms","to":"User","label":"Text"}]"#))) == "violates"
-- a walk plays the text-message session in place: after CodeSent, Auth sends the code to Sms
#guard (field (next ((leanArgs loginProtocol).setObjVal! "events" (parse! loginWalk))) "next").compress ==
  "[{\"from\":\"Auth\",\"label\":\"SendCode\",\"to\":\"Sms\"}]"
-- the generated service starts each of its sessions in the body's first state
#guard ((field (skeleton (leanArgs loginProtocol)) "code").getStr?.toOption.getD "").contains
  "def sms(session, transport, log=None, new_id=None):\n    \"\"\"Sms's start state in a new session.\"\"\"\n    return SmsS1("

/-! ## session_ctl: properties the structure does not show -/

#guard verdict (prop tripParallel neverChargeAfterNoSeat) == "disproved"
#guard pathOf (prop tripParallel neverChargeAfterNoSeat) == ["Book", "HoldSeat", "NoSeat", "HoldRoom", "RoomHeld", "Charge"]
-- and the same path is in the report, which goes into the text a model reads
#guard ((field (prop tripParallel neverChargeAfterNoSeat) "report").getStr?.toOption.getD "") ==
  "counterexample: Book -> HoldSeat -> NoSeat -> HoldRoom -> RoomHeld -> Charge"
-- a path that ends where the session ended says it stays there
#guard ((field (prop tripSequential r#"{"AF": {"on": "Charge"}}"#) "report").getStr?.toOption.getD "").endsWith "(and stays there)"
-- a path that comes round again names the message that comes next, whether it loops to its start or not
#guard ((field (prop "protocol L (A, B) { loop R { X from A to B; Y from B to A; Z from A to B; continue R; } }" r#"{"AF": "stop"}"#) "report").getStr?.toOption.getD "") ==
  "counterexample: X -> Y -> Z (then repeats from X)"
#guard ((field (prop "protocol L (A, B) { W from A to B; loop R { X from A to B; Y from B to A; Z from A to B; continue R; } }" r#"{"AF": "stop"}"#) "report").getStr?.toOption.getD "") ==
  "counterexample: W -> X -> Y -> Z (then repeats from X)"
-- holding in sequence fixes it, every hold is confirmed or released, and every session ends
#guard verdict (prop tripSequential neverChargeAfterNoSeat) == "proved"
#guard verdict (prop tripSequential r#"{"AG": {"implies": [{"on": "SeatHeld"}, {"AF": {"or": [{"on": "SeatConfirmed"}, {"on": "SeatReleased"}]}}]}}"#) == "proved"
#guard verdict (prop tripSequential r#"{"AF": "stop"}"#) == "proved"
#guard verdict (check ((leanArgs tripSequential).setObjVal! "mayCall" (parse! "[[\"Traveler\",\"Agency\"],[\"Agency\",\"Flights\"],[\"Agency\",\"Hotels\"],[\"Agency\",\"Payments\"]]"))) == "ok"
-- negative: an unknown label is rejected, not answered
#guard (reason (prop tripSequential r#"{"never": {"on": "Teleport"}}"#)).contains "unknown message Teleport"
-- without a formula, session_ctl suggests properties built from the protocol, each decided
#guard verdict (ctl (leanArgs tripSequential)) == "suggested"

end LeanFM.SessionToolsTests
