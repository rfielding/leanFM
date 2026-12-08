import Std.Data.HashMap
import Std.Data.HashSet
import LeanFM.Session.Conform
import LeanFM.Session.Calls

/-! # Where one role rests at each global state

Clause `selfhost.mcp.protocol-view.typestate-properties`. The protocol's state graph is walked once
with one role's typestate beside it. The role rests where its last own step took it: a message it
sent or received, or its event. A step the role takes moves it along its matching transition, through
any structural steps first (a fork, a sessions block, a continue, another branch, a choice it takes
no part in); a step it does not take leaves it where it rests; inside a parallel it rests in one state
per branch. A global state the walk cannot follow is counted, never attributed. -/

namespace LeanFM.Session.RoleStates
open LeanFM.Session

/-- Where the role rests: one state, or one place per branch of a parallel with the state after it
(and how many branches it needs, when not all). -/
inductive Cfg where
  | at (s : String)
  | par (branches : List Cfg) (next : String) (need : Option Nat)
  /-- inside one session of a `sessions` block whose body starts at `body`, with the state after it -/
  | serve (inner : Cfg) (body : String) (next : String)
  deriving Repr, Inhabited, BEq

/-- A configuration as text: the key the walk remembers it by. -/
partial def Cfg.key : Cfg → String
  | .at s => s
  | .par bs n need => "(" ++ " || ".intercalate (bs.map Cfg.key) ++ s!") then {n}" ++ (match need with | some k => s!" any {k}" | none => "")
  | .serve c b n => "[" ++ c.key ++ s!"] of {b} then {n}"

/-- The states the role rests in. -/
partial def Cfg.resting : Cfg → List String
  | .at s => [s]
  | .par bs _ _ => bs.flatMap Cfg.resting
  | .serve c _ _ => c.resting

/-- A step of the role's own: a message it sends (to, label), receives (from, label), or its event. -/
inductive Own where
  | send (to label : String)
  | recv (fromRole label : String)
  | act (label : String)

/-- An own step as text, for remembering what it does from a resting place. -/
def Own.key : Own → String
  | .send t l => s!"!{t}:{l}"
  | .recv f l => s!"?{f}:{l}"
  | .act l => s!"@{l}"

/-- The role's own step for a global step, if it takes part in it. -/
def ownOf (role : String) (n : Conform.NextStep) : Option Own :=
  if n.isAct then (if n.dst == role || n.src == role then some (.act n.label) else none)
  else if n.src == role then some (.send n.dst n.label)
  else if n.dst == role then some (.recv n.src n.label)
  else none

variable (methods : Std.HashMap String (List (Method String)))

/-- The states reached from `s` by structural steps alone, `s` first; `seen` keeps a loop of
continues from going round. -/
partial def structural (s : String) (seen : List String := []) : List String :=
  if seen.contains s then [] else
  let seen := s :: seen
  s :: (methods.getD s []).flatMap fun
    | .cont n => structural n seen
    | .offer alts => alts.flatMap fun
        | .other n => structural n seen
        | .nothing => structural "End" seen
        | .recv .. => []
    | _ => []

/-- Whether a resting place may be over: the role has nothing more to do there, reaching End by
structural steps, through a `sessions` block with no session more, or past a parallel whose
branches are over. -/
partial def isOver (c : Cfg) (fuel : Nat := 64) : Bool :=
  if fuel == 0 then false else
  match c with
  | .at s => (structural methods s).any fun t => t == "End" ||
      (methods.getD t []).any fun
      | .serve _ n => isOver (.at n) (fuel - 1)
      | .fork bs n need => (bs.filter fun b => isOver (.at b) (fuel - 1)).length ≥ need.getD bs.length && isOver (.at n) (fuel - 1)
      | _ => false
  | .par bs n need => (bs.filter fun b => isOver b (fuel - 1)).length ≥ need.getD bs.length && isOver (.at n) (fuel - 1)
  | .serve inner _ n => isOver inner (fuel - 1) && isOver (.at n) (fuel - 1)

/-- Where a resting place can be after the role takes `own`: along a matching transition of a state
it reaches by structural steps, or inside the parallel such a state forks, or after that parallel
when enough of its branches are over. -/
partial def advance (own : Own) (c : Cfg) (fuel : Nat := 64) : List Cfg :=
  if fuel == 0 then [] else
  match c with
  | .at s => (structural methods s).flatMap fun t => (methods.getD t []).flatMap fun m =>
    match m, own with
    | .send to l n, .send to' l' => if to == to' && l == l' then [.at n] else []
    | .recv f l n, .recv f' l' => if f == f' && l == l' then [.at n] else []
    | .act l n, .act l' => if l == l' then [.at n] else []
    | .offer alts, .recv f' l' => alts.filterMap fun
        | .recv f l n => if f == f' && l == l' then some (.at n) else none
        | _ => none
    | .fork bs n need, _ => advance own (.par (bs.map .at) n need) (fuel - 1)
    -- a sessions block: a session of it begins, or there is none and what follows it goes on
    | .serve body n, _ => advance own (.serve (.at body) body n) (fuel - 1) ++ advance own (.at n) (fuel - 1)
    | _, _ => []
  | .par bs n need =>
    let inBranch := (List.range bs.length).flatMap fun i =>
      (advance own bs[i]! (fuel - 1)).map fun b => Cfg.par (bs.set i b) n need
    -- a branch is over when it can rest at End by structural steps alone
    let over := (bs.filter fun b => isOver methods b).length
    let after := if over ≥ need.getD bs.length then advance own (.at n) (fuel - 1) else []
    inBranch ++ after
  | .serve inner b n =>
    let inSession := (advance own inner (fuel - 1)).map fun c => Cfg.serve c b n
    -- the session over: another begins, or what follows the block goes on
    let after := if isOver methods inner then
        advance own (.serve (.at b) b n) (fuel - 1) ++ advance own (.at n) (fuel - 1) else []
    inSession ++ after

/-- The walk's answer: for each global state, the states the role may rest in there; and the global
states the walk could not follow (a step the role takes with no matching transition). -/
structure Walk where
  resting : Std.HashMap String (List String)
  unfollowed : Nat
  pairs : Nat

/-- Walk `graph` with the role's typestate (`start`, `methods` as `Local.machine` gives them), at
most `maxPairs` (global state, resting place) pairs. -/
def walk (graph : StateGraph) (role : String) (start : String) (ms : List (Nat × Method String))
    (maxPairs : Nat := 200000) : Except String Walk := Id.run do
  -- a state has one method per thing it may do next
  let methods : Std.HashMap String (List (Method String)) :=
    ms.foldl (fun m (i, x) => m.insert s!"S{i}" ((m.getD s!"S{i}" []) ++ [x])) {}
  -- the steps out of each global state
  let mut steps : Std.HashMap String (Array (String × Conform.NextStep)) := {}
  for (a, b, n) in graph.edges do
    steps := steps.insert a ((steps.getD a #[]).push (b, n))
  let mut seen : Std.HashSet String := {}
  let mut resting : Std.HashMap String (List String) := {}
  let mut followed : Std.HashSet String := {}
  -- what an own step does from a resting place depends on neither the global state nor the path:
  -- worked out once per (place, step), since the role has few places and the graph many states
  let mut memo : Std.HashMap String (List Cfg) := {}
  let mut queue : Array (String × Cfg) := #[("s0", .at start)]
  let mut head := 0
  while head < queue.size do
    let (s, c) := queue[head]!
    head := head + 1
    let k := s ++ "|" ++ c.key
    if seen.contains k then continue
    if seen.size ≥ maxPairs then
      return .error s!"more than {maxPairs} (global state, resting place) pairs; the role's states were not followed"
    seen := seen.insert k
    followed := followed.insert s
    resting := resting.insert s ((resting.getD s []) ++ c.resting |>.eraseDups)
    for (t, n) in steps.getD s #[] do
      match ownOf role n with
      | none => queue := queue.push (t, c)
      | some own =>
        let mk := c.key ++ "|" ++ own.key
        let next ← match memo.get? mk with
          | some r => pure r
          | none =>
            let r := advance methods own c
            memo := memo.insert mk r
            pure r
        for c' in next do
          queue := queue.push (t, c')
  let unfollowed := (graph.states.filter fun s => !followed.contains s).length
  return .ok { resting, unfollowed, pairs := seen.size }

end LeanFM.Session.RoleStates
