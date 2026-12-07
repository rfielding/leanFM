import LeanFM.Session.HandlerExplore

/-! Tests for exploring a handler (selfhost.session.handler-explore, decision
session-handler-explore). The handlers are counters, so every count is known by hand. -/

namespace LeanFM.Session.HandlerExploreTests
open LeanFM.Session

/-- A counter modulo 4 that takes `inc` and `reset`, and answers whether it changed. -/
inductive Msg | inc | reset
def mod4 (s : Nat) : Msg → Nat × Bool
  | .inc => ((s + 1) % 4, true)
  | .reset => (0, s != 0)
def both (_ : Nat) : List Msg := [.inc, .reset]
def all (_ : Nat) : Bool := true

-- the whole space: 4 states, each expanded once with 2 messages, so 8 steps; nothing fails
#guard let r := exploreHandler mod4 both all all id 0 100
  r.states == 4 && r.steps == 8 && r.failures == 0 && r.complete
-- a reply is counted per step: inc changes the counter 4 times, reset 3 times
#guard (exploreHandler mod4 both all all id 0 100).fired == 7

-- an invariant broken in one state is counted once, and that state is named
#guard let r := exploreHandler mod4 both all (· != 3) id 0 100
  r.failures == 1 && r.firstFailure == some 3
-- the start state is checked too
#guard (exploreHandler mod4 both all (· != 0) id 0 100).failures == 1

-- the bound stops the exploration and says so; a state is never counted past it
#guard let r := exploreHandler mod4 both all all id 0 2
  r.states == 2 && !r.complete

-- the constraint: state 2 is reached and checked but not expanded, so 3 is never reached
#guard let r := exploreHandler mod4 both (· < 2) (· != 2) id 0 100
  r.states == 3 && r.steps == 4 && r.failures == 1 && r.complete

-- possibly: a handler that refuses everything gives the accepting reply in no step
def refuseAll (s : Nat) (_ : Msg) : Nat × Bool := (s, false)
#guard let r := exploreHandler refuseAll both all all id 0 100
  r.states == 1 && r.steps == 2 && r.fired == 0

-- an unbounded counter is cut at the bound and reported incomplete
def count (s : Nat) (_ : Unit) : Nat × Unit := (s + 1, ())
#guard let r := exploreHandler count (fun _ => [()]) all all (fun _ => true) 0 10
  r.states == 10 && !r.complete

end LeanFM.Session.HandlerExploreTests
