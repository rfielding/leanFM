import TlaExamples.Model

/-! Transliterated from specifications/tcp of github.com/tlaplus/Examples (MIT licence):
tcp.tla as MCtcp.tla instantiates it (Peers == {A, B}, 0 and 1 here; Init <- MCInit). The
ACTION_CONSTRAINT SingleActiveOpen forbids every ACTIVE_OPEN, PASSIVE_OPEN and SEND step (no other
action's step satisfies one of those). Those three actions mark their successors `forbidden`, and the
constraint drops a forbidden state, so they are not explored but still count as enabled when TLC
checks for deadlock. -/

namespace TlaExamples.Tcp
open LeanFM.Inductive

structure St where
  tcb : List Bool
  connstate : List String
  network : List (List String)
  /-- Set only by a step SingleActiveOpen forbids. -/
  forbidden : Bool := false

def peers : List Nat := [0, 1]

/-- Each (local, remote) pair of distinct peers. -/
def pairs : List (Nat × Nat) := [(0, 1), (1, 0)]

def append (s : St) (p : Nat) (m : String) : List (List String) := s.network.set p (s.network[p]! ++ [m])
def prefixed (s : St) (p : Nat) (ms : List String) : Bool := ms.isPrefixOf s.network[p]!
def setCs (s : St) (p : Nat) (c : String) : List String := s.connstate.set p c

/-- Receive `m` at `l` (dropping it), answer `ans` to `r` if given, and move `l` to `c`. -/
def recv (s : St) (l r : Nat) (m : String) (ans : Option String) (c : String) : List St :=
  if prefixed s l [m] then
    let net := s.network.set l s.network[l]!.tail
    let net := match ans with | some a => net.set r (net[r]! ++ [a]) | none => net
    [{ s with network := net, connstate := setCs s l c }]
  else []

def act (name : String) (f : St → Nat → Nat → List St) : String × (St → List St) :=
  (name, fun s => pairs.flatMap fun (l, r) => f s l r)

def userClose (from_ to_ : String) (fin : Bool) (tcb : Option Bool) : St → Nat → Nat → List St :=
  fun s l r => if s.connstate[l]! = from_ then
    [{ s with network := if fin then append s r "FIN" else s.network, connstate := setCs s l to_,
              tcb := match tcb with | some b => s.tcb.set l b | none => s.tcb }] else []

def spec : Search St where
  init := peers.map fun node =>
    ⟨[true, true], peers.map fun p => if p = node then "SYN-SENT" else "LISTEN",
     peers.map fun p => if p = node then [] else ["SYN"], false⟩
  actions :=
    [act "SynSent" fun s l r => if s.connstate[l]! ≠ "SYN-SENT" then [] else
        recv s l r "SYN" (some "SYN,ACK") "SYN-RECEIVED" ++ recv s l r "SYN,ACK" (some "ACK") "ESTABLISHED",
     act "SynReceived" fun s l r => if s.connstate[l]! ≠ "SYN-RECEIVED" then [] else
        recv s l r "RST" none "LISTEN" ++ recv s l r "ACK" none "ESTABLISHED",
     act "Listen" fun s l r => if s.connstate[l]! ≠ "LISTEN" then [] else
        recv s l r "SYN" (some "SYN,ACK") "SYN-RECEIVED",
     act "Established" fun s l r => if s.connstate[l]! ≠ "ESTABLISHED" then [] else
        recv s l r "FIN" (some "ACKofFIN") "CLOSE-WAIT",
     act "FinWait1" fun s l r => if s.connstate[l]! ≠ "FIN-WAIT-1" then [] else
        recv s l r "FIN" (some "ACKofFIN") "CLOSING" ++ recv s l r "ACKofFIN" none "FIN-WAIT-2",
     act "FinWait2" fun s l r => if s.connstate[l]! ≠ "FIN-WAIT-2" then [] else
        recv s l r "FIN" (some "ACKofFIN") "TIME-WAIT",
     act "Closing" fun s l r => if s.connstate[l]! ≠ "CLOSING" then [] else
        recv s l r "ACKofFIN" none "TIME-WAIT",
     act "LastAck" fun s l r => if s.connstate[l]! ≠ "LAST-ACK" then [] else
        recv s l r "ACKofFIN" none "CLOSED",
     act "TimeWait" fun s l _ => if s.connstate[l]! = "TIME-WAIT" ∧ s.tcb[l]! then
        [{ s with connstate := setCs s l "CLOSED", tcb := s.tcb.set l false }] else [],
     act "Note2" fun s l r => if s.connstate[l]! = "FIN-WAIT-1" ∧ prefixed s l ["FIN", "ACKofFIN"] then
        let net := s.network.set l (s.network[l]!.drop 2)
        [{ s with network := net.set r (net[r]! ++ ["ACKofFIN"]), connstate := setCs s l "TIME-WAIT" }] else [],
     act "Note3" fun s l r =>
        (if s.tcb[l]! then [{ s with network := append s r "RST", connstate := setCs s l "TIME-WAIT" }] else []) ++
        (if prefixed s l ["RST"] then
          let net := s.network.set l s.network[l]!.tail
          [{ s with network := net, connstate := setCs s l "LISTEN" },
           { s with network := net, connstate := setCs s l "CLOSED" }] else []),
     act "CLOSE_SYN_SENT" (userClose "SYN-SENT" "CLOSED" false (some false)),
     act "CLOSE_SYN_RECEIVED" (userClose "SYN-RECEIVED" "FIN-WAIT-1" true none),
     act "CLOSE_LISTEN" (userClose "LISTEN" "CLOSED" false (some false)),
     act "CLOSE_ESTABLISHED" (userClose "ESTABLISHED" "FIN-WAIT-1" true none),
     act "CLOSE_CLOSE_WAIT" (userClose "CLOSE-WAIT" "LAST-ACK" true none),
     act "ACTIVE_OPEN" fun s l r => if s.connstate[l]! = "CLOSED" then
        [{ s with network := append s r "SYN", connstate := setCs s l "SYN-SENT", tcb := s.tcb.set l true,
                  forbidden := true }] else [],
     act "PASSIVE_OPEN" fun s l _ => if s.connstate[l]! = "CLOSED" then
        [{ s with connstate := setCs s l "LISTEN", tcb := s.tcb.set l true, forbidden := true }] else [],
     act "SEND" fun s l r => if s.connstate[l]! = "LISTEN" then
        [{ s with network := append s r "SYN", connstate := setCs s l "SYN-SENT", forbidden := true }] else []]
  key := fun s => s!"{s.tcb}|{s.connstate}|{s.network}|{s.forbidden}"

def states : List String :=
  ["LISTEN", "CLOSED", "SYN-SENT", "SYN-RECEIVED", "ESTABLISHED", "FIN-WAIT-1", "FIN-WAIT-2", "CLOSING",
   "CLOSE-WAIT", "LAST-ACK", "TIME-WAIT"]

def typeOK (s : St) : Bool :=
  s.connstate.all states.contains &&
    s.network.all (·.all ["SYN", "SYN,ACK", "ACK", "RST", "FIN", "ACKofFIN"].contains)

def inv (s : St) : Bool :=
  let empty := peers.filter fun p => s.network[p]!.isEmpty
  empty.all fun l => empty.all fun r =>
    (s.connstate[l]! == "ESTABLISHED") == (s.connstate[r]! == "ESTABLISHED")

/-- NoRetransmission, and SingleActiveOpen as no forbidden step: no message follows an equal one in a peer's network. -/
def noRetransmission (s : St) : Bool :=
  !s.forbidden && s.network.all fun q => (q.zip q.tail).all fun (a, b) => a != b

def models : List Model :=
  [Model.ofSearch "tcp" "MCtcp.tla" "MCtcp.cfg" spec [("TypeOK", typeOK), ("Inv", inv)]
    (constraint := noRetransmission) (manifest := some 1182)
    (note := "ACTION_CONSTRAINT SingleActiveOpen as a forbidden flag the constraint drops; PROPERTY Prop (temporal) is not checked")]

end TlaExamples.Tcp
