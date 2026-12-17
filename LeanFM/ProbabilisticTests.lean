import LeanFM.Probabilistic

/-! Tests of `LeanFM.Probabilistic` against answers known in closed form. -/

namespace LeanFM.ProbabilisticTests
open LeanFM.Probabilistic

/-- Knuth and Yao's die from a fair coin (PRISM's die.pm): `s` the coin's position, `d` the face. -/
structure Die where
  s : Nat
  d : Nat

def die : Chain Die where
  init := [⟨0, 0⟩]
  choices := fun x =>
    let half (a b : Die) := [("flip", [(0.5, a), (0.5, b)])]
    match x.s with
    | 0 => half ⟨1, 0⟩ ⟨2, 0⟩
    | 1 => half ⟨3, 0⟩ ⟨4, 0⟩
    | 2 => half ⟨5, 0⟩ ⟨6, 0⟩
    | 3 => half ⟨1, 0⟩ ⟨7, 1⟩
    | 4 => half ⟨7, 2⟩ ⟨7, 3⟩
    | 5 => half ⟨7, 4⟩ ⟨7, 5⟩
    | 6 => half ⟨2, 0⟩ ⟨7, 6⟩
    | _ => [("done", [(1.0, x)])]
  key := fun x => s!"{x.s},{x.d}"

def dieB := build die

-- PRISM: 13 states, 20 transitions
#guard dieB.size == 13 && dieB.transitions == 20 && dieB.problems.isEmpty
-- each face with probability 1/6
#guard (List.range 6).all fun k =>
  close (dieB.atInit (dieB.reachProb (dieB.mark fun x => x.s == 7 && x.d == k + 1)).values) (1 / 6)
-- 11/3 flips on average
#guard close (dieB.atInit (dieB.expReward (dieB.mark (·.s == 7)) (fun x => if x.s == 7 then 0 else 1)).values) (11 / 3)
-- within 3 flips: a face is reached with probability 3/4 (after 3 flips only 1 and 6 loop back)
#guard close (dieB.atInit (dieB.boundedReach (dieB.mark (·.s == 7)) 3)) 0.75

/-- An MDP: from 0, `risky` reaches the goal (1) or a trap (2) with probability 1/2 each; `safe` reaches
the goal with probability 0.9 and tries again otherwise. -/
def mdp : Chain Nat where
  kind := .mdp
  init := [0]
  choices := fun
    | 0 => [("risky", [(0.5, 1), (0.5, 2)]), ("safe", [(0.9, 1), (0.1, 0)])]
    | s => [("stay", [(1.0, s)])]
  key := toString

def mdpB := build mdp

#guard mdpB.size == 3 && mdpB.choiceCount == 4 && mdpB.transitions == 6
#guard close (mdpB.atInit (mdpB.reachProb (mdpB.mark (· == 1)) .max).values) 1.0
#guard close (mdpB.atInit (mdpB.reachProb (mdpB.mark (· == 1)) .min).values) 0.5
-- the fewest steps on average: always safe, 1/0.9; the most: infinite, since risky may miss the goal
#guard close (mdpB.atInit (mdpB.expReward (mdpB.mark (· == 1)) (fun _ => 1) (opt := .min)).values) (1 / 0.9)
#guard (mdpB.atInit (mdpB.expReward (mdpB.mark (· == 1)) (fun _ => 1) (opt := .max)).values).isInf

-- until: a face is shown before the coin returns to state 1 or 2 (s ≤ 2 only at the start)
-- from s = 0, the faces reached without passing through s = 1 or 2 again: none, since s = 0 moves to 1 or 2
#guard close (dieB.atInit (dieB.untilProb (dieB.mark (·.s == 0)) (dieB.mark (·.s == 7))).values) 0
-- along s ∉ {3, 6} (no loop back): faces 2..5 only, 1/2
#guard close (dieB.atInit (dieB.untilProb (dieB.mark fun x => x.s != 3 && x.s != 6) (dieB.mark (·.s == 7))).values) 0.5
-- an MDP: reaching the goal while avoiding nothing equals plain reachability
#guard close (mdpB.atInit (mdpB.untilProb (mdpB.mark fun _ => true) (mdpB.mark (· == 1)) .min).values) 0.5

/-- A DTMC that misses its goal with probability 1/2: its expected reward is infinite, not finite. -/
def miss : Chain Nat where
  init := [0]
  choices := fun | 0 => [("go", [(0.5, 1), (0.5, 2)])] | _ => []
  key := toString

def missB := build miss

-- the two deadlocks get self-loops, counted as PRISM counts them
#guard missB.deadlocks == 2 && missB.transitions == 4
#guard (missB.atInit (missB.expReward (missB.mark (· == 1)) (fun _ => 1)).values).isInf
#guard close (missB.atInit (missB.reachProb (missB.mark (· == 1))).values) 0.5

/-- Two commands enabled in a DTMC state are each taken with probability 1/2. -/
def twoCommands : Chain Nat where
  init := [0]
  choices := fun | 0 => [("a", [(1.0, 1)]), ("b", [(1.0, 2)])] | _ => [("stay", [(1.0, 0)])]
  key := toString

#guard close ((build twoCommands).atInit ((build twoCommands).reachProb ((build twoCommands).mark (· == 2))).values) 1.0
#guard (build twoCommands).choiceCount == 3

/-- A distribution that does not sum to 1 is reported. -/
def broken : Chain Nat where
  init := [0]
  choices := fun | 0 => [("go", [(0.4, 1), (0.5, 2)])] | _ => []
  key := toString

#guard (build broken).problems.size == 1

/-- A CTMC leaving state 0 at rate 2 for the absorbing state 1. -/
def decay : Chain Nat where
  kind := .ctmc
  init := [0]
  choices := fun | 0 => [("go", [(2.0, 1)])] | _ => []
  key := toString

def decayB := build decay

#guard close (decayB.atInit (decayB.timeBoundedReach (decayB.mark (· == 1)) 1.0)) (1 - Float.exp (-2))
#guard close (decayB.atInit (decayB.expReward (decayB.mark (· == 1)) (fun s => if s == 0 then 1 else 0)).values) 0.5
#guard close (decayB.atInit (decayB.cumulativeTime (fun s => if s == 0 then 1 else 0) (T := 1.0))) ((1 - Float.exp (-2)) / 2)
#guard close (decayB.atInit (decayB.instantaneous (fun s => if s == 0 then 1 else 0) 1.0)) (Float.exp (-2))

/-- A queue of capacity 2, arrivals at rate 1 and services at rate 2: the long-run distribution is
proportional to 1, 1/2, 1/4, so the queue is empty 4/7 of the time. -/
def queue : Chain Nat where
  kind := .ctmc
  init := [0]
  choices := fun n =>
    (if n < 2 then [("arrive", [(1.0, n + 1)])] else []) ++ (if n > 0 then [("serve", [(2.0, n - 1)])] else [])
  key := toString

def queueB := build queue

#guard close (queueB.atInit (queueB.longRun fun s => if queueB.states[s]! == 0 then 1 else 0).1) (4 / 7)
-- the long-run number in the queue: (0·4 + 1·2 + 2·1)/7
#guard close (queueB.atInit (queueB.longRun fun s => (queueB.states[s]!).toFloat).1) (4 / 7)

-- action rewards by rate: arrivals happen at rate 1 whenever the queue is not full, 6/7 of the long run
#guard close (queueB.atInit (queueB.longRun (queueB.rewardRate (fun _ => 0) fun _ a => if a == "arrive" then 1 else 0)).1) (6 / 7)

/-- A CTMC race: action `a` at rate 1 and `b` at rate 3 from state 0. Rewarding `a` alone, the expected
reward until absorption is the chance that `a` fires first, 1/4. -/
def race : Chain Nat where
  kind := .ctmc
  init := [0]
  choices := fun | 0 => [("a", [(1.0, 1)]), ("b", [(3.0, 2)])] | _ => []
  key := toString

def raceB := build race

#guard close (raceB.atInit (raceB.expReward (raceB.mark (· != 0)) (fun _ => 0) (fun _ a => if a == "a" then 1 else 0)).values) 0.25

/-- A stiff CTMC: leaving 0 at rate 1e-4, returning at rate 100, so it is in 1 a fraction 1e-4/(100 + 1e-4). -/
def stiff : Chain Nat where
  kind := .ctmc
  init := [0]
  choices := fun | 0 => [("fail", [(1e-4, 1)])] | _ => [("repair", [(100.0, 0)])]
  key := toString

#guard let b := build stiff
  let (v, lim) := b.longRun fun s => if s == 1 then 1 else 0
  !lim && close (b.atInit v) (1e-4 / (100 + 1e-4))

/-- A periodic DTMC (0 and 1 alternate): the long run is still 1/2 each. -/
def flipFlop : Chain Nat where
  init := [0]
  choices := fun n => [("swap", [(1.0, 1 - n)])]
  key := toString

#guard close ((build flipFlop).atInit ((build flipFlop).longRun fun s => if s == 0 then 1 else 0).1) 0.5

end LeanFM.ProbabilisticTests
