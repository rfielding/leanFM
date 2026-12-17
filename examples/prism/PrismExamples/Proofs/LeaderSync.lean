import PrismExamples.LeaderSync
import LeanFM.ProbabilisticExact

/-! # leader_sync: a leader is elected with probability 1, in the expected number of rounds

`R{"num_rounds"}=? [ F "elected" ]` for leader_sync3_2, leader_sync3_3 and leader_sync4_2: from the initial
state a leader is elected with probability 1 (`P>=1 [ F "elected" ]`), after 4/3, 9/8 and 2 rounds expected,
the values Storm computes exactly (QVBS). Each is proved over `chainOf Rat N K`, the same definition the check
runs over floats, by a certificate the kernel checks (`decide +kernel`): the reachable states (26, 69 and 61),
each one's exact expected rounds, and a ranking (one step of probability at least 1/K^N towards the goal).
The tables below were found by `reachable`, `solveReward` and `ranks`; only the kernel's check of them is
trusted. `rewardMax_of_check` turns the check into PRISM's property.

The reward `num_rounds` is PRISM's action reward `[pick] true : 1`; `ExpReward` earns a reward on leaving a
state. `picking` (1 where every process is about to pick) is that action reward: `rounds_agree` checks that
every state of each certificate, which holds every reachable state, has exactly one enabled action, and that
it is `pick` exactly where `picking` is 1.

Not proved here: leader_sync3_4 and leader_sync5_2 (147 and 141 states, 16/15 and 16/5) check the same way,
each alone in some 2.9 GB, too much beside these in one file; the larger instances need more. No proof is
given for every N and K: it would follow the product composition of N processes through a round. -/

namespace PrismExamples.Proofs.LeaderSync
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples PrismExamples.LeaderSync

/-- The reward on leaving a state: 1 where every process is about to pick (a new round). -/
def picking (x : St) : Rat := if x.s.all (· == 0) then 1 else 0

/-- PRISM's `num_rounds` on the one action enabled in `x`, or `none` unless exactly one is. -/
def numRounds (C : ChainOf Rat St) (x : St) : Option Rat :=
  match C.choices x with
  | [(a, _)] => some (if a == "pick" then 1 else 0)
  | _ => none

/-- Each certificate row: a state, its exact expected rounds, its rank. -/
abbrev Table := List (St × Rat × Nat)

def Table.states (t : Table) : List St := t.map (·.1)
def Table.value (t : Table) (s : St) : Rat := ((t.lookup s).map (·.1)).getD 0
def Table.rank (t : Table) (s : St) : Nat := ((t.lookup s).map (·.2)).getD 0

/-- Probability 1 of electing a leader follows from a finite expected number of rounds. -/
theorem elected_of_rounds {C : ChainOf Rat St} {v : Rat} (h : FilterMax (ExpReward C elected picking) C.init v) :
    ∀ s ∈ C.init, ReachProb C elected s 1 := by
  intro s hs
  obtain ⟨w, _, hw⟩ := h.1 s hs
  exact hw.1

def cert3_2 : Table := [
  (⟨1, #[0, 0, 0], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 4/3, 4),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 0, 0], #[0, 0, 0]⟩, 4/3, 7),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 0, 1], #[0, 0, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 1, 0], #[0, 1, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 1, 1], #[0, 1, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 0, 0], #[1, 0, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 0, 1], #[1, 0, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 1, 0], #[1, 1, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 1, 1], #[1, 1, 1]⟩, 4/3, 7),
  (⟨2, #[1, 1, 1], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 4/3, 6),
  (⟨2, #[1, 1, 1], #[false, true, true], #[0, 1, 0], #[0, 0, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[1, 0, 0], #[0, 1, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[1, 1, 0], #[0, 1, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[0, 0, 1], #[1, 0, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[0, 1, 1], #[1, 0, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, true, true], #[1, 0, 1], #[1, 1, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, false, false], #[1, 1, 1], #[1, 1, 1]⟩, 4/3, 6),
  (⟨2, #[2, 2, 2], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 4/3, 5),
  (⟨2, #[2, 2, 2], #[false, false, true], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, true, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, false, false], #[0, 0, 0], #[0, 1, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, true, false], #[0, 0, 0], #[0, 0, 1]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, true], #[0, 0, 0], #[1, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, false], #[0, 0, 0], #[1, 1, 1]⟩, 4/3, 5),
  (⟨2, #[3, 3, 3], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 0)]

def cert3_3 : Table := [
  (⟨1, #[0, 0, 0], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 9/8, 4),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 0, 0], #[0, 0, 0]⟩, 9/8, 7),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 0, 1], #[0, 0, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 0, 2], #[0, 0, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 1, 0], #[0, 1, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 1, 1], #[0, 1, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 1, 2], #[0, 1, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 2, 0], #[0, 2, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 2, 1], #[0, 2, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[0, 2, 2], #[0, 2, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 0, 0], #[1, 0, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 0, 1], #[1, 0, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 0, 2], #[1, 0, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 1, 0], #[1, 1, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 1, 1], #[1, 1, 1]⟩, 9/8, 7),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 1, 2], #[1, 1, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 2, 0], #[1, 2, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 2, 1], #[1, 2, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[1, 2, 2], #[1, 2, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 0, 0], #[2, 0, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 0, 1], #[2, 0, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 0, 2], #[2, 0, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 1, 0], #[2, 1, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 1, 1], #[2, 1, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 1, 2], #[2, 1, 2]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 2, 0], #[2, 2, 0]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 2, 1], #[2, 2, 1]⟩, 0, 3),
  (⟨1, #[1, 1, 1], #[true, true, true], #[2, 2, 2], #[2, 2, 2]⟩, 9/8, 7),
  (⟨2, #[1, 1, 1], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 9/8, 6),
  (⟨2, #[1, 1, 1], #[false, true, true], #[0, 1, 0], #[0, 0, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, true, true], #[0, 2, 0], #[0, 0, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[1, 0, 0], #[0, 1, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[1, 1, 0], #[0, 1, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[1, 2, 0], #[0, 1, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[2, 0, 0], #[0, 2, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[2, 1, 0], #[0, 2, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[2, 2, 0], #[0, 2, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[0, 0, 1], #[1, 0, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[0, 1, 1], #[1, 0, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[0, 2, 1], #[1, 0, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, true, true], #[1, 0, 1], #[1, 1, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, false, false], #[1, 1, 1], #[1, 1, 1]⟩, 9/8, 6),
  (⟨2, #[1, 1, 1], #[false, true, true], #[1, 2, 1], #[1, 1, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[2, 0, 1], #[1, 2, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[2, 1, 1], #[1, 2, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[2, 2, 1], #[1, 2, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[0, 0, 2], #[2, 0, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[0, 1, 2], #[2, 0, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[0, 2, 2], #[2, 0, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, true], #[1, 0, 2], #[2, 1, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, false, true], #[1, 1, 2], #[2, 1, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[true, true, false], #[1, 2, 2], #[2, 1, 2]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, true, true], #[2, 0, 2], #[2, 2, 0]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, true, true], #[2, 1, 2], #[2, 2, 1]⟩, 0, 2),
  (⟨2, #[1, 1, 1], #[false, false, false], #[2, 2, 2], #[2, 2, 2]⟩, 9/8, 6),
  (⟨2, #[2, 2, 2], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 9/8, 5),
  (⟨2, #[2, 2, 2], #[false, false, true], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, true, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, false, false], #[0, 0, 0], #[0, 1, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, true, true], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, false, false], #[0, 0, 0], #[0, 2, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[true, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, true, false], #[0, 0, 0], #[0, 0, 1]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, true], #[0, 0, 0], #[1, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, false], #[0, 0, 0], #[1, 1, 1]⟩, 9/8, 5),
  (⟨2, #[2, 2, 2], #[false, true, false], #[0, 0, 0], #[0, 0, 2]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, true], #[0, 0, 0], #[2, 0, 0]⟩, 0, 1),
  (⟨2, #[2, 2, 2], #[false, false, false], #[0, 0, 0], #[2, 2, 2]⟩, 9/8, 5),
  (⟨2, #[3, 3, 3], #[false, false, false], #[0, 0, 0], #[0, 0, 0]⟩, 0, 0)]

def cert4_2 : Table := [
  (⟨1, #[0, 0, 0, 0], #[false, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 2, 5),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 0, 0, 1], #[0, 0, 0, 1]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 0, 1, 0], #[0, 0, 1, 0]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 0, 1, 1], #[0, 0, 1, 1]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 1, 0, 0], #[0, 1, 0, 0]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 1, 0, 1], #[0, 1, 0, 1]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 1, 1, 0], #[0, 1, 1, 0]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[0, 1, 1, 1], #[0, 1, 1, 1]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 0, 0, 0], #[1, 0, 0, 0]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 0, 0, 1], #[1, 0, 0, 1]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 0, 1, 0], #[1, 0, 1, 0]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 0, 1, 1], #[1, 0, 1, 1]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 1, 0, 0], #[1, 1, 0, 0]⟩, 2, 9),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 1, 0, 1], #[1, 1, 0, 1]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 1, 1, 0], #[1, 1, 1, 0]⟩, 0, 4),
  (⟨1, #[1, 1, 1, 1], #[true, true, true, true], #[1, 1, 1, 1], #[1, 1, 1, 1]⟩, 2, 9),
  (⟨2, #[1, 1, 1, 1], #[false, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[false, false, true, true], #[0, 0, 1, 0], #[0, 0, 0, 1]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[false, true, true, false], #[0, 1, 0, 0], #[0, 0, 1, 0]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[false, true, false, true], #[0, 1, 1, 0], #[0, 0, 1, 1]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[true, true, false, false], #[1, 0, 0, 0], #[0, 1, 0, 0]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[true, true, true, true], #[1, 0, 1, 0], #[0, 1, 0, 1]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[true, false, true, false], #[1, 1, 0, 0], #[0, 1, 1, 0]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[true, false, false, true], #[1, 1, 1, 0], #[0, 1, 1, 1]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[true, false, false, true], #[0, 0, 0, 1], #[1, 0, 0, 0]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[true, false, true, false], #[0, 0, 1, 1], #[1, 0, 0, 1]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[true, true, true, true], #[0, 1, 0, 1], #[1, 0, 1, 0]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[true, true, false, false], #[0, 1, 1, 1], #[1, 0, 1, 1]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[false, true, false, true], #[1, 0, 0, 1], #[1, 1, 0, 0]⟩, 2, 8),
  (⟨2, #[1, 1, 1, 1], #[false, true, true, false], #[1, 0, 1, 1], #[1, 1, 0, 1]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[false, false, true, true], #[1, 1, 0, 1], #[1, 1, 1, 0]⟩, 0, 3),
  (⟨2, #[1, 1, 1, 1], #[false, false, false, false], #[1, 1, 1, 1], #[1, 1, 1, 1]⟩, 2, 8),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, true], #[0, 1, 0, 0], #[0, 0, 0, 1]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, false, true, false], #[1, 0, 0, 0], #[0, 0, 1, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, true, false, true], #[1, 1, 0, 0], #[0, 0, 0, 1]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[false, true, false, false], #[0, 0, 0, 1], #[0, 1, 0, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, false], #[0, 1, 0, 1], #[0, 1, 0, 1]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[true, false, true, false], #[1, 0, 0, 1], #[0, 0, 1, 0]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[true, false, false, false], #[1, 1, 0, 1], #[0, 0, 0, 1]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[true, false, false, false], #[0, 0, 1, 0], #[1, 0, 0, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[true, false, true, false], #[0, 1, 1, 0], #[1, 0, 0, 0]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, false], #[1, 0, 1, 0], #[1, 0, 1, 0]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[false, true, false, false], #[1, 1, 1, 0], #[1, 0, 0, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, true, false, true], #[0, 0, 1, 1], #[0, 1, 0, 0]⟩, 2, 7),
  (⟨3, #[1, 1, 1, 1], #[false, false, true, false], #[0, 1, 1, 1], #[0, 1, 0, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, true], #[1, 0, 1, 1], #[0, 0, 1, 0]⟩, 0, 2),
  (⟨3, #[1, 1, 1, 1], #[false, false, false, false], #[1, 1, 1, 1], #[0, 0, 0, 0]⟩, 2, 7),
  (⟨3, #[2, 2, 2, 2], #[false, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 2, 6),
  (⟨3, #[2, 2, 2, 2], #[false, false, false, true], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, false, true, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, true, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, false, false, false], #[0, 0, 0, 0], #[0, 1, 0, 1]⟩, 2, 6),
  (⟨3, #[2, 2, 2, 2], #[true, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 1]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[true, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, false, false, false], #[0, 0, 0, 0], #[1, 0, 1, 0]⟩, 2, 6),
  (⟨3, #[2, 2, 2, 2], #[false, true, false, false], #[0, 0, 0, 0], #[1, 0, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, false, true, false], #[0, 0, 0, 0], #[0, 1, 0, 0]⟩, 0, 1),
  (⟨3, #[2, 2, 2, 2], #[false, false, false, true], #[0, 0, 0, 0], #[0, 0, 1, 0]⟩, 0, 1),
  (⟨3, #[3, 3, 3, 3], #[false, false, false, false], #[0, 0, 0, 0], #[0, 0, 0, 0]⟩, 0, 0)]

#guard_msgs (drop info) in
/-- In every state of the three certificates exactly one action is enabled, and it is `pick` exactly where
`picking` is 1: `picking` is PRISM's `num_rounds`. -/
theorem rounds_agree :
    (cert3_2.states.all fun s => numRounds (chainOf Rat 3 2) s == some (picking s)) = true ∧
    (cert3_3.states.all fun s => numRounds (chainOf Rat 3 3) s == some (picking s)) = true ∧
    (cert4_2.states.all fun s => numRounds (chainOf Rat 4 2) s == some (picking s)) = true := by
  decide +kernel

#guard_msgs (drop info) in
/-- leader_sync3_2: the expected rounds to elect a leader are 4/3. -/
theorem rounds3_2 : FilterMax (ExpReward (chainOf Rat 3 2) elected picking) (chainOf Rat 3 2).init (4/3) :=
  rewardMax_of_check (S := cert3_2.states) (y := cert3_2.value) (rank := cert3_2.rank) (q := 1/2^3)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- leader_sync3_3: the expected rounds to elect a leader are 9/8. -/
theorem rounds3_3 : FilterMax (ExpReward (chainOf Rat 3 3) elected picking) (chainOf Rat 3 3).init (9/8) :=
  rewardMax_of_check (S := cert3_3.states) (y := cert3_3.value) (rank := cert3_3.rank) (q := 1/3^3)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- leader_sync4_2: the expected rounds to elect a leader are 2. -/
theorem rounds4_2 : FilterMax (ExpReward (chainOf Rat 4 2) elected picking) (chainOf Rat 4 2).init 2 :=
  rewardMax_of_check (S := cert4_2.states) (y := cert4_2.value) (rank := cert4_2.rank) (q := 1/2^4)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- A leader is elected with probability 1 in leader_sync3_2, 3_3 and 4_2. -/
theorem electedSurely :
    (∀ s ∈ (chainOf Rat 3 2).init, ReachProb (chainOf Rat 3 2) PrismExamples.LeaderSync.elected s 1) ∧
    (∀ s ∈ (chainOf Rat 3 3).init, ReachProb (chainOf Rat 3 3) PrismExamples.LeaderSync.elected s 1) ∧
    (∀ s ∈ (chainOf Rat 4 2).init, ReachProb (chainOf Rat 4 2) PrismExamples.LeaderSync.elected s 1) :=
  ⟨elected_of_rounds rounds3_2, elected_of_rounds rounds3_3, elected_of_rounds rounds4_2⟩

/-- info: 'PrismExamples.Proofs.LeaderSync.rounds_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds_agree
/-- info: 'PrismExamples.Proofs.LeaderSync.rounds3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds3_2
/-- info: 'PrismExamples.Proofs.LeaderSync.rounds3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds3_3
/-- info: 'PrismExamples.Proofs.LeaderSync.rounds4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rounds4_2
/-- info: 'PrismExamples.Proofs.LeaderSync.electedSurely' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms electedSurely

end PrismExamples.Proofs.LeaderSync
