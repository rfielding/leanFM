import PrismExamples.Crowds
import PrismExamples.Proofs.Table

/-! # crowds: the probability that the bad members see the real sender twice, proved exactly

For TotalRuns = 3 and CrowdSize = 5, from the initial state (the chain's only one), over `chainOf Rat 3 5`,
the same definition the check runs over floats: `positive`, `P=? [ F observe0>1 ]`, is
`1 - (1 - α)^3 - 3 α (1 - α)^2 ≈ 0.0529625`, the value Storm computes exactly (QVBS), where

  `α = badC + c · badC / (n (1 - c))`,  `c = PF (1 - badC)`,  n = CrowdSize,

is the probability that a run's first bad member to see the message sees it passed on by the sender
(`α = 118937/852500` for n = 5). The message reaches a bad member directly from the sender with probability
badC; otherwise a good member holds it, which is the sender again with probability 1/n, and forwards it
with probability PF; so with the message held by someone other than the sender the chance is
`β = c (badC / n + β)`, `β = c · badC / (n (1 - c))`, and `α = badC + β`. The runs are independent, so the
number of runs in which the sender is seen is binomial (3, α), and `positive` is the chance of at least two.

The certificate is closed-form, not a table: each state's value (`positive`) combines the observations so
far, the chance the run under way still sees the sender (`pending`, one of α, β, PF·α, PF·β,
PF (β + badC/n), 1 or 0 by where the run is), and the binomial chance over the runs left (`ends`). A
ranking (`rank`) follows one path to the goal: the sender chosen as last seen, then a bad member. The
kernel checks every reachable state in parts, with Proofs/Table.lean, as Proofs/Brp.lean does.

Not proved here: the fifteen other instances. TotalRuns = 4 with CrowdSize = 5 has 3515 states, some 60 s
of kernel time at this one's rate, and the others from 6563 states to ten million. The closed form agrees with
all sixteen of QVBS's values to the floats' precision, but a proof for every TotalRuns and CrowdSize needs the
reachable states described symbolically, which is not done. -/

namespace PrismExamples.Proofs.Crowds
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples.Crowds PrismExamples.Proofs.Table

/-! ## Numbering the states -/

def bn (b : Bool) : Nat := if b then 1 else 0

/-- A number for each state: its ten flags, runCount, lastSeen and the twenty observe counters as digits. -/
def code (x : St) : Nat :=
  let flags := [x.launch, x.new, x.start, x.run, x.good, x.bad, x.recordLast, x.badObserve, x.deliver, x.done]
  let f := flags.foldr (fun b a => bn b + 2 * a) 0
  f + 1024 * (x.runCount + 8 * (x.lastSeen + 32 * x.observe.toList.foldr (fun o a => o + 8 * a) 0))

/-- The `k` lowest base-8 digits of `r`. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, r => r % 8 :: digits k (r / 8)

/-- The state numbered `c` by `code`. -/
def decode (c : Nat) : St :=
  let bit := fun i => c / 2 ^ i % 2 == 1
  let rest := c / 1024
  { launch := bit 0, new := bit 1, start := bit 2, run := bit 3, good := bit 4, bad := bit 5,
    recordLast := bit 6, badObserve := bit 7, deliver := bit 8, done := bit 9, runCount := rest % 8,
    lastSeen := rest / 8 % 32, observe := ⟨digits MaxGood (rest / 256)⟩ }

/-- States compared field by field, the counters as lists: `Array`'s own equality costs the kernel far
more. -/
def same (x y : St) : Bool :=
  x.launch == y.launch && x.new == y.new && x.runCount == y.runCount && x.start == y.start &&
  x.run == y.run && x.lastSeen == y.lastSeen && x.good == y.good && x.bad == y.bad &&
  x.recordLast == y.recordLast && x.badObserve == y.badObserve && x.deliver == y.deliver &&
  x.done == y.done && x.observe.toList == y.observe.toList

theorem same_eq {x y : St} (h : same x y = true) : x = y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, ⟨o⟩⟩ := x
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, ⟨p⟩⟩ := y
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rfl

def enc : Enc St where
  code := code
  decode := decode
  ok := fun s => same (decode (code s)) s
  dec := fun _ h => same_eq h

/-- observe0, read as the head of the counters' list: `observe[0]!` costs the kernel far more. -/
def obs0 (x : St) : Nat := x.observe.toList.headD 0

theorem obs0_eq (x : St) : x.observe[0]! = obs0 x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨l⟩⟩ := x
  cases l <;> rfl

/-- PRISM's goal `observe0>1`. -/
def goal (x : St) : Bool := obs0 x > 1

theorem goal_eq : (fun x : St => decide (x.observe[0]! > 1)) = goal := by
  funext x; simp only [goal, obs0_eq]

/-! ## The values -/

section Values
variable (n : Nat)

/-- A good member is chosen (1 - badC) and forwards (PF). -/
def c : Rat := PF * (1 - badC)

/-- With the message held by a member other than the sender, the probability that the run's first bad
member to see it sees the sender pass it on. -/
def b : Rat := c * badC / (n * (1 - c))

/-- The probability that the run's first bad member to see the message sees the sender pass it on. -/
def a : Rat := badC + b n

/-- The probability that `o` observations of the sender, with `R` runs to go, end above one. -/
def ends (o R : Nat) : Rat :=
  if o ≥ 2 then 1
  else if o == 1 then 1 - (1 - a n) ^ R
  else 1 - (1 - a n) ^ R - R * a n * (1 - a n) ^ (R - 1)

/-- The probability that the run under way still has the sender observed, by where it is. -/
def pending (x : St) : Rat :=
  let h0 := if x.lastSeen == 0 then a n else b n
  if x.start then a n
  else if x.recordLast then PF * (b n + badC / n)
  else if x.badObserve then (if x.lastSeen == 0 then 1 else 0)
  else if x.deliver || !x.run then 0
  else if x.good then PF * h0
  else h0

/-- `positive`'s value: the observations so far, the run under way, and the runs left. -/
def positive (x : St) : Rat :=
  let o := obs0 x
  let h := pending n x
  if o ≥ 2 then 1 else h * ends n (o + 1) x.runCount + (1 - h) * ends n o x.runCount

end Values

/-- Steps from a delivered message (`deliver`) with `o` observations to the goal, along the path below. -/
def toDeliver (o : Nat) : Nat := if o ≥ 2 then 0 else if o == 1 then 6 else 12

/-- Steps to the goal along one path: the run ends, a new one starts, the sender passes the message to a bad
member who observes it; in the run under way, a good member holding the message has the sender chosen as last
seen and forwards it to a bad member. -/
def rank (x : St) : Nat :=
  let o := obs0 x
  let pick0 := 2 + toDeliver (o + 1)
  if o ≥ 2 then 0
  else if x.launch || x.done then 5 + toDeliver (o + 1)
  else if x.new then 4 + toDeliver (o + 1)
  else if x.start then 1 + pick0
  else if x.badObserve then 1 + toDeliver (if x.lastSeen == 0 then o + 1 else o)
  else if x.deliver then toDeliver o
  else if x.recordLast then 2 + pick0
  else if x.good then (if x.lastSeen == 0 then 1 + pick0 else 4 + pick0)
  else if x.lastSeen == 0 then pick0 else 3 + pick0

/-! ## TotalRuns = 3, CrowdSize = 5 -/

example : (chainOf Rat 3 5).init = [{ runCount := 3 }] := rfl

example : a 5 = 118937 / 852500 := by decide +kernel

/-- The states reached in `chainOf Rat 3 5` before the goal. -/
def states_3_5 : Tr := tree% reached (chainOf Rat 3 5) goal enc { runCount := 3 }

#guard_msgs (drop info) in
theorem positive_3_5_parts :
    ∀ j, j < 32 → checkPart (chainOf Rat 3 5) goal enc states_3_5 (positive 5) rank (1/20) 32 j := by
  intro j hj; iterate 32 (rcases j with _ | j; · decide +kernel)
  omega

#guard_msgs (drop info) in
/-- TotalRuns=3, CrowdSize=5: the bad members see the real sender more than once with probability
`1 - (1 - α)^3 - 3 α (1 - α)^2`, α = `a 5`. -/
theorem positive_3_5 : ReachProb (chainOf Rat 3 5) (fun x => x.observe[0]! > 1) { runCount := 3 }
    (1 - (1 - a 5) ^ 3 - 3 * a 5 * (1 - a 5) ^ 2) :=
  goal_eq ▸ reachProb_of_parts 32 (by decide) positive_3_5_parts (by decide +kernel)

/-- info: 'PrismExamples.Proofs.Crowds.positive_3_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_3_5

end PrismExamples.Proofs.Crowds
