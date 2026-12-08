import LeanFM.Session
import LeanFM.SessionTools

/-! Tests for handler bindings (selfhost.session.handler-binding, decision session-handler-binding):
a received message names the total Lean function its receiving role handles it with, and the
protocol's elaboration checks the function's type against the message and its replies. -/

namespace LeanFM.Session.HandlerTests

structure Cart where n : Nat
structure In where item : String
inductive Reply | accepted | refused
def onOrder (c : Cart) (m : In) : Cart × Reply :=
  if m.item == "" then (c, .refused) else ({ n := c.n + 1 }, .accepted)
def noReply (c : Cart) (_ : In) : Cart := c
def notStructure (c : Cart) (_ : Nat) : Cart × Reply := (c, .refused)
structure Bad where qty : String
def wrongType (c : Cart) (_ : Bad) : Cart × Reply := (c, .refused)
structure Extra where
  item : String
  colour : String
def missingField (c : Cart) (_ : Extra) : Cart × Reply := (c, .refused)
inductive Odd | maybe
def oddReply (c : Cart) (_ : In) : Cart × Odd := (c, .maybe)
def otherState (_ : Cart) (_ : In) : Nat × Reply := (0, .refused)
def threeArgs (c : Cart) (_ : In) (_ : Nat) : Cart × Reply := (c, .refused)
def onPing (c : Cart) (_ : In) : Cart := c

structure Order where
  item : String
  qty : Nat
structure OrderAccepted where ok : Bool
structure OrderRefused where why : String
structure Ping where item : String

-- a handler with a reply for each answer the protocol allows is checked when the protocol elaborates
protocol Good (C, S) {
  o: Order from C to S handled by onOrder;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

-- a message nothing answers takes a handler that gives the next state only
protocol Note (C, S) {
  Ping from C to S handled by onPing;
}

-- the binding is part of the global type every tool reads
#guard match Good "C" "S" with
  | .msg i _ => i.handler == some "onOrder"
  | _ => false

-- every binding so far resolved and passed
/-- info: handlers: 2 bound, all checked -/
#guard_msgs in #check_handlers

/-- error: Bad1: Order handled by noReply: the protocol answers Order with OrderAccepted, OrderRefused, but the handler gives no reply -/
#guard_msgs in protocol Bad1 (C, S) {
  o: Order from C to S handled by noReply;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad2: Order handled by notStructure: its message argument Nat is not a structure -/
#guard_msgs in protocol Bad2 (C, S) {
  o: Order from C to S handled by notStructure;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad3: Order handled by wrongType: it reads qty as String, but Order carries it as Nat -/
#guard_msgs in protocol Bad3 (C, S) {
  o: Order from C to S handled by wrongType;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad4: Order handled by missingField: it reads colour, which Order does not carry -/
#guard_msgs in protocol Bad4 (C, S) {
  o: Order from C to S handled by missingField;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad5: Order handled by oddReply: its reply Maybe ends 0 of the names of the replies the protocol allows (OrderAccepted, OrderRefused); each reply constructor ends exactly one -/
#guard_msgs in protocol Bad5 (C, S) {
  o: Order from C to S handled by oddReply;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad6: Order handled by otherState: it returns Nat as the next state, not the state it takes (Cart) -/
#guard_msgs in protocol Bad6 (C, S) {
  o: Order from C to S handled by otherState;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad7: Order handled by threeArgs: a handler takes the role's state and the message, two explicit arguments; it takes 3 -/
#guard_msgs in protocol Bad7 (C, S) {
  o: Order from C to S handled by threeArgs;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad8: Ping handled by onOrder: it gives a reply (Reply), but the protocol answers Ping with no message -/
#guard_msgs in protocol Bad8 (C, S) {
  Ping from C to S handled by onOrder;
}

-- outgoing messages: a message the handling role sends because of the bound one to a role other
-- than its sender is outgoing, given as a list after the reply, or alone when nothing answers
structure Shipped where item : String
inductive Out | shipped
inductive Lost | lost
def onShip (c : Cart) (m : In) : Cart × Reply × List Out :=
  if m.item == "" then (c, .refused, []) else ({ n := c.n + 1 }, .accepted, [.shipped])
def onShipOnly (c : Cart) (_ : In) : Cart × List Out := (c, [.shipped])
def lostOut (c : Cart) (_ : In) : Cart × Reply × List Lost := (c, .refused, [])

protocol Fan (C, S, W) {
  o: Order from C to S handled by onShip;
  choice { OrderAccepted from S to C cause o; Shipped from S to W cause o; } or { OrderRefused from S to C cause o; }
}
protocol FanOnly (C, S, W) {
  o: Order from C to S handled by onShipOnly;
  Shipped from S to W cause o;
}

/-- error: Bad9: Order handled by onOrder: the protocol has Order cause Shipped to other roles, but the handler sends no outgoing messages -/
#guard_msgs in protocol Bad9 (C, S, W) {
  o: Order from C to S handled by onOrder;
  choice { OrderAccepted from S to C cause o; Shipped from S to W cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad10: Order handled by onShip: it sends outgoing messages (Out), but the protocol has Order cause none to another role -/
#guard_msgs in protocol Bad10 (C, S) {
  o: Order from C to S handled by onShip;
  choice { OrderAccepted from S to C cause o; } or { OrderRefused from S to C cause o; }
}

/-- error: Bad11: Order handled by lostOut: its outgoing Lost ends 0 of the names of the outgoing messages the protocol allows (Shipped); each outgoing constructor ends exactly one -/
#guard_msgs in protocol Bad11 (C, S, W) {
  o: Order from C to S handled by lostOut;
  choice { OrderAccepted from S to C cause o; Shipped from S to W cause o; } or { OrderRefused from S to C cause o; }
}

-- the text form reads the binding and writes it back
def text : String := "protocol T (C, S) {\n  o: Order from C to S handled by Shop.onOrder;\n  OrderAccepted from S to C cause o;\n}"
#guard match Text.parse text with
  | .ok p => (Text.writeStmts "" p.body).any (·.endsWith "handled by Shop.onOrder;") &&
    (match p.global with | .msg i _ => i.handler == some "Shop.onOrder" | _ => false)
  | .error _ => false

end LeanFM.Session.HandlerTests

-- a binding whose function is not defined before the protocol is refused by #check_handlers
namespace LeanFM.Session.HandlerTests.Late
structure Order where item : String
protocol Late (C, S) { Order from C to S handled by notYetDefined; }
/-- error: Late: Order handled by notYetDefined: no such function is defined before the protocol -/
#guard_msgs in #check_handlers
end LeanFM.Session.HandlerTests.Late
