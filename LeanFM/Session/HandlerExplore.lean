import Std.Data.HashSet

/-! # Exploring a role's handler, as TLC explores a TLA+ specification

Clause `selfhost.session.handler-explore`. A handler is a pure function from the role's state and
one message to the next state and a reply. Starting from one state, the explorer offers every
message the caller lists in each reached state, visits the states breadth first, each once, and
counts what it found. It is per role and apart from the protocol: the protocol's CTL model holds
no handler state, so the protocol's check stays linear and this costs the handler's own reachable
states, bounded by the caller. -/

namespace LeanFM.Session

/-- What exploring a handler found. `states` counts every distinct state reached, the start
included, so zero failures is never zero cases. `fired` counts the steps whose reply the
caller's predicate accepts: 0 means the accepting reply is never given. `complete` says every
reached state within the constraint was expanded within the bound. -/
structure HandlerExplored (σ : Type) where
  states : Nat
  steps : Nat
  failures : Nat
  firstFailure : Option σ
  fired : Nat
  complete : Bool

namespace HandlerExplore

variable {σ μ ρ : Type} [BEq σ] [Hashable σ]

/-- Record a reached state: count it and check the invariant. -/
def reach (inv : σ → Bool) (r : HandlerExplored σ) (s : σ) : HandlerExplored σ :=
  if inv s then { r with states := r.states + 1 }
  else { r with states := r.states + 1, failures := r.failures + 1,
                firstFailure := r.firstFailure <|> some s }

/-- Expand one state: run the handler on every offered message. A next state not seen before is
reached and queued, unless the bound is full, which makes the exploration incomplete. -/
def expand (step : σ → μ → σ × ρ) (inv : σ → Bool) (fires : ρ → Bool) (bound : Nat) (s : σ)
    (acc : HandlerExplored σ × Std.HashSet σ × List σ) (m : μ) :
    HandlerExplored σ × Std.HashSet σ × List σ :=
  let (r, seen, back) := acc
  let (s', reply) := step s m
  let r := { r with steps := r.steps + 1, fired := if fires reply then r.fired + 1 else r.fired }
  if seen.contains s' then (r, seen, back)
  else if r.states ≥ bound then ({ r with complete := false }, seen, back)
  else (reach inv r s', seen.insert s', s' :: back)

/-- Breadth first over a queue kept as a front list and a reversed back list. Each call pops a
state or turns the back list round; at most `bound` states are queued, so `2 * bound + 2` calls
suffice and running out of fuel with work left is reported as incomplete. -/
def loop (step : σ → μ → σ × ρ) (offered : σ → List μ) (constraint inv : σ → Bool)
    (fires : ρ → Bool) (bound : Nat) :
    Nat → List σ → List σ → Std.HashSet σ → HandlerExplored σ → HandlerExplored σ
  | 0, front, back, _, r =>
    if front.isEmpty && back.isEmpty then r else { r with complete := false }
  | fuel + 1, [], [], _, r => let _ := fuel; r
  | fuel + 1, [], back, seen, r => loop step offered constraint inv fires bound fuel back.reverse [] seen r
  | fuel + 1, s :: front, back, seen, r =>
    if !constraint s then loop step offered constraint inv fires bound fuel front back seen r
    else
      let (r, seen, back) := (offered s).foldl (expand step inv fires bound s) (r, seen, back)
      loop step offered constraint inv fires bound fuel front back seen r

end HandlerExplore

/-- Explore `step` from `init`: in each reached state within `constraint`, offer `offered s`;
check `inv` on every reached state; count the steps whose reply `fires` accepts; reach at most
`bound` states (at least the start). -/
def exploreHandler {σ μ ρ : Type} [BEq σ] [Hashable σ] (step : σ → μ → σ × ρ)
    (offered : σ → List μ) (constraint inv : σ → Bool) (fires : ρ → Bool) (init : σ)
    (bound : Nat) : HandlerExplored σ :=
  let r0 := HandlerExplore.reach inv
    { states := 0, steps := 0, failures := 0, firstFailure := none, fired := 0, complete := true }
    init
  HandlerExplore.loop step offered constraint inv fires (max bound 1) (2 * max bound 1 + 2)
    [init] [] (({} : Std.HashSet σ).insert init) r0

end LeanFM.Session
