import PrismExamples.Brp
import PrismExamples.Proofs.Table

/-! # brp: the bounded retransmission protocol's probabilities, proved exactly

For N = 16 chunks and MAX = 2 retransmissions, from the initial state (the chain's only one), over
`chainOf Rat 16 2`, the same definition the check runs over floats:

* p1, `P=? [ F s=5 ]`, the sender reports failure: `1 - (1 - f)^16`;
* p2, `P=? [ F s=5 & srep=2 ]`, it reports failure on the last chunk: `(1 - f)^15 · f`;
* p4, `P=? [ F !(srep=0) & !recv ]`, it reports with the receiver having received nothing: `0.02^3`,

where `f = miss^3`, a chunk's failure: each of its MAX + 1 attempts misses, the chunk lost (0.02) or its
acknowledgement lost (0.01), `miss = 1 - 0.98 · 0.99 = 149/5000`. These are the values Storm computes exactly
(QVBS). The same three are proved for MAX = 3 (`f = miss^4`, `0.02^4`).

The certificate is closed-form, not a table. Each state's value is a formula in its fields (`fails`,
`failsLast`, `unheard`): the chunks still to send each fail with probability `f`, and the chunk under way
succeeds with a probability that depends only on where its attempt is (sent, received, acknowledged, lost)
and on the attempts left (`current`). A ranking falls on every step (`rank`: chunks left, then attempts left,
then the attempt's progress), so the goal is reached from any state of value above 0. The kernel checks
that each value is the weighted mean of its successors' over every reachable state (`checkPart`, in parts so
that it holds one part's work at a time); the reachable states are found while elaborating (`tree%`) and
need no trust, since a state missing from them fails the check of its predecessor.

The closed forms agree with all twelve of the suite's reference values to the floats' precision, but are
proved here only for these instances. A proof for every N and MAX needs the reachable states described
symbolically (for each chunk, 13 more for each retransmission allowed and 16 besides, with the alternating bit
and the first and last flags) and each step taken symbolically, which is not done. With N = 1 the formulas do
not hold: PRISM's receiver has no command for a chunk both first and last, so the protocol stops once it
arrives. The suite's ten other instances (N = 16 with MAX = 4 and 5, N = 32 and 64) take the kernel some 13 s per 1000
states per property, too long for one file.

The 677 states are numbered and checked in parts by Proofs/Table.lean; and `step` in Brp.lean works out
once, before any state, which commands take part in each action. -/


namespace PrismExamples.Proofs.Brp
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples.Brp PrismExamples.Proofs.Table

/-! ## Numbering the states -/

def bn (b : Bool) : Nat := if b then 1 else 0

/-- A number for each state, its variables as digits. -/
def code (x : St) : Nat :=
  x.s + 8 * (x.srep + 4 * (x.nrtr + 8 * (x.i + 128 * (bn x.bs + 2 * (bn x.s_ab + 2 * (bn x.fs + 2 * (bn x.ls +
  2 * (x.r + 8 * (x.rrep + 8 * (bn x.fr + 2 * (bn x.lr + 2 * (bn x.br + 2 * (bn x.r_ab + 2 * (bn x.recv +
  2 * (bn x.T + 2 * (x.k + 4 * x.l))))))))))))))))

/-- The state numbered `c` by `code`. -/
def decode (c : Nat) : St :=
  let s := c % 8; let c := c / 8; let srep := c % 4; let c := c / 4; let nrtr := c % 8; let c := c / 8
  let i := c % 128; let c := c / 128; let bs := c % 2 == 1; let c := c / 2; let s_ab := c % 2 == 1; let c := c / 2
  let fs := c % 2 == 1; let c := c / 2; let ls := c % 2 == 1; let c := c / 2; let r := c % 8; let c := c / 8
  let rrep := c % 8; let c := c / 8; let fr := c % 2 == 1; let c := c / 2; let lr := c % 2 == 1; let c := c / 2
  let br := c % 2 == 1; let c := c / 2; let r_ab := c % 2 == 1; let c := c / 2; let recv := c % 2 == 1
  let c := c / 2; let T := c % 2 == 1; let c := c / 2; let k := c % 4; let l := c / 4
  ⟨s, srep, nrtr, i, bs, s_ab, fs, ls, r, rrep, fr, lr, br, r_ab, recv, T, k, l⟩

def enc : Enc St := .of code decode

/-! ## The values -/

/-- An attempt misses (the chunk or its acknowledgement lost) with probability `1 - 0.98 · 0.99`. -/
def miss : Rat := 149 / 5000

/-- The probability that one of `R` fresh attempts gets the chunk through. -/
def within (R : Nat) : Rat := 1 - miss ^ R

/-- The probability that the chunk the sender is on gets through, from `x`, with `MAX` retransmissions:
all of them ahead before it is sent (s=1); none needed once acknowledged (s=4, or the acknowledgement on its
way, l=1); the ones left after a timeout (s=3) or a loss (k=2 or l=2); and, once received and not yet
acknowledged, the acknowledgement's 0.99 or, failing it, the ones left. -/
def current (MAX : Nat) (x : St) : Rat :=
  let R := MAX - x.nrtr
  if x.s == 1 then within (MAX + 1)
  else if x.s == 4 then 1
  else if x.s == 3 then within R
  else if x.l == 1 then 1
  else if x.l == 2 || x.k == 2 then within R
  else 99/100 + 1/100 * within R

/-- p1's value: the sender reports failure. -/
def fails (N MAX : Nat) (x : St) : Rat :=
  if x.s == 5 then 1
  else if x.s == 0 then (if x.srep == 0 then 1 - (1 - miss ^ (MAX + 1)) ^ N else 0)
  else if x.s == 6 then 0
  else 1 - current MAX x * (1 - miss ^ (MAX + 1)) ^ (N - x.i)

/-- p2's value: the sender reports failure on the last chunk. -/
def failsLast (N MAX : Nat) (x : St) : Rat :=
  let f := miss ^ (MAX + 1)
  if x.s == 5 then (if x.srep == 2 then 1 else 0)
  else if x.s == 0 then (if x.srep == 0 then (1 - f) ^ (N - 1) * f else 0)
  else if x.s == 6 then 0
  else if x.i < N then current MAX x * (1 - f) ^ (N - 1 - x.i) * f
  else 1 - current MAX x

/-- p4's value: the sender reports with nothing received, every attempt at the first chunk lost on the
channel. -/
def unheard (MAX : Nat) (x : St) : Rat :=
  if x.srep != 0 then (if x.recv then 0 else 1)
  else if x.recv then 0
  else if x.s == 0 || x.s == 1 then (1/50) ^ (MAX + 1)
  else if x.s == 3 || x.k == 2 then (1/50) ^ (MAX - x.nrtr)
  else 0

/-- Progress within one attempt: sent (0), received (the receiver's r, 1 to 3), acknowledged (4), over (5). -/
def progress (x : St) : Nat :=
  if x.s != 2 then 5 else if x.l != 0 then 4 else if x.k != 0 then 0 else x.r

/-- A ranking that falls on every step until the sender reports: chunks left, then attempts left, then the
progress of the attempt. -/
def rank (N MAX : Nat) (x : St) : Nat :=
  let A := 6 * (MAX + 2) + 6
  if x.s ≥ 5 then 0
  else if x.s == 0 then A * (N + 1)
  else if x.s == 1 then A * (N - x.i) + 6 * (MAX + 2) + 5
  else A * (N - x.i) + 6 * (MAX + 1 - x.nrtr) + (5 - progress x)

/-! ## The properties -/

def p1 (x : St) : Bool := x.s == 5
def p2 (x : St) : Bool := x.s == 5 && x.srep == 2
def p4 (x : St) : Bool := x.srep != 0 && !x.recv

/-- Every step's probability, divided among the commands enabled together, is at least this. -/
def q : Rat := 1 / 300

example : (chainOf Rat 16 2).init = [{}] := rfl


/-! ### N = 16, MAX = 2 -/

example : (chainOf Rat 16 2).init = [{}] := rfl

/-- The states reached in `chainOf Rat 16 2` before p1's goal. -/
def p1_16_2_states : Tr := tree% reached (chainOf Rat 16 2) p1 enc {}

#guard_msgs (drop info) in
theorem p1_16_2_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 2) p1 enc p1_16_2_states (fails 16 2) (rank 16 2) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=2: the sender reports failure with probability `1 - (1 - miss^3)^16`. -/
theorem p1_16_2 : ReachProb (chainOf Rat 16 2) (fun x => x.s == 5) {} (1 - (1 - miss ^ 3) ^ 16) :=
  reachProb_of_parts 8 (by decide) p1_16_2_parts (by decide +kernel)

/-- The states reached in `chainOf Rat 16 2` before p2's goal. -/
def p2_16_2_states : Tr := tree% reached (chainOf Rat 16 2) p2 enc {}

#guard_msgs (drop info) in
theorem p2_16_2_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 2) p2 enc p2_16_2_states (failsLast 16 2) (rank 16 2) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=2: the sender reports failure on the last chunk with probability `(1 - miss^3)^15 · miss^3`. -/
theorem p2_16_2 : ReachProb (chainOf Rat 16 2) (fun x => x.s == 5 && x.srep == 2) {} ((1 - miss ^ 3) ^ 15 * miss ^ 3) :=
  reachProb_of_parts 8 (by decide) p2_16_2_parts (by decide +kernel)

/-- The states reached in `chainOf Rat 16 2` before p4's goal. -/
def p4_16_2_states : Tr := tree% reached (chainOf Rat 16 2) p4 enc {}

#guard_msgs (drop info) in
theorem p4_16_2_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 2) p4 enc p4_16_2_states (unheard 2) (rank 16 2) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=2: the sender reports with nothing received with probability `0.02^3`. -/
theorem p4_16_2 : ReachProb (chainOf Rat 16 2) (fun x => x.srep != 0 && !x.recv) {} ((1/50) ^ 3) :=
  reachProb_of_parts 8 (by decide) p4_16_2_parts (by decide +kernel)

/-! ### N = 16, MAX = 3 -/

example : (chainOf Rat 16 3).init = [{}] := rfl

/-- The states reached in `chainOf Rat 16 3` before p1's goal. -/
def p1_16_3_states : Tr := tree% reached (chainOf Rat 16 3) p1 enc {}

#guard_msgs (drop info) in
theorem p1_16_3_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 3) p1 enc p1_16_3_states (fails 16 3) (rank 16 3) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=3: the sender reports failure with probability `1 - (1 - miss^4)^16`. -/
theorem p1_16_3 : ReachProb (chainOf Rat 16 3) (fun x => x.s == 5) {} (1 - (1 - miss ^ 4) ^ 16) :=
  reachProb_of_parts 8 (by decide) p1_16_3_parts (by decide +kernel)

/-- The states reached in `chainOf Rat 16 3` before p2's goal. -/
def p2_16_3_states : Tr := tree% reached (chainOf Rat 16 3) p2 enc {}

#guard_msgs (drop info) in
theorem p2_16_3_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 3) p2 enc p2_16_3_states (failsLast 16 3) (rank 16 3) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=3: the sender reports failure on the last chunk with probability `(1 - miss^4)^15 · miss^4`. -/
theorem p2_16_3 : ReachProb (chainOf Rat 16 3) (fun x => x.s == 5 && x.srep == 2) {} ((1 - miss ^ 4) ^ 15 * miss ^ 4) :=
  reachProb_of_parts 8 (by decide) p2_16_3_parts (by decide +kernel)

/-- The states reached in `chainOf Rat 16 3` before p4's goal. -/
def p4_16_3_states : Tr := tree% reached (chainOf Rat 16 3) p4 enc {}

#guard_msgs (drop info) in
theorem p4_16_3_parts :
    ∀ j, j < 8 → checkPart (chainOf Rat 16 3) p4 enc p4_16_3_states (unheard 3) (rank 16 3) q 8 j := by
  intro j hj; iterate 8 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- N=16, MAX=3: the sender reports with nothing received with probability `0.02^4`. -/
theorem p4_16_3 : ReachProb (chainOf Rat 16 3) (fun x => x.srep != 0 && !x.recv) {} ((1/50) ^ 4) :=
  reachProb_of_parts 8 (by decide) p4_16_3_parts (by decide +kernel)

/-- info: 'PrismExamples.Proofs.Brp.p1_16_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1_16_2
/-- info: 'PrismExamples.Proofs.Brp.p2_16_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p2_16_2
/-- info: 'PrismExamples.Proofs.Brp.p4_16_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p4_16_2
/-- info: 'PrismExamples.Proofs.Brp.p1_16_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1_16_3
/-- info: 'PrismExamples.Proofs.Brp.p2_16_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p2_16_3
/-- info: 'PrismExamples.Proofs.Brp.p4_16_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p4_16_3

end PrismExamples.Proofs.Brp
