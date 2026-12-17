import PrismExamples.Model

/-! Transliterated from models/dtmcs/herman of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; Herman's self-stabilising algorithm, Inf. Proc. Letters 1990). Reference values
from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/dtmc/herman, computed
exactly by Storm.

N processes in a ring, each holding a bit. On the shared action `step` every process moves at once: one
whose bit equals its left neighbour's flips a fair coin, any other copies its neighbour's bit. A token is
where neighbours' bits are equal; the ring is stable with exactly one. `steps` is the expected number of
steps until stable, the most over all 2^N initial states. -/

namespace PrismExamples.Herman
open LeanFM.Probabilistic

/-- The bits x1..xN (process i's left neighbour is i-1, process 1's is N). -/
abbrev St := List Bool

def tokens (x : St) : Nat :=
  ((List.range x.length).filter fun i => x[i]! == x[(i + 1) % x.length]!).length

/-- All processes step together: the product of each one's distribution. Written over any weight type:
`chain` (floats) is checked, and its `Rat` instance is what Proofs/Herman.lean proves. -/
def chainOf (W : Type) [Weight W] (n : Nat) : ChainOf W St where
  init := (List.range (2 ^ n)).map fun m => (List.range n).map fun i => m.testBit i
  choices := fun x =>
    let moves := (List.range n).map fun i =>
      let left := x[(i + n - 1) % n]!
      if x[i]! == left then [(0.5, false), (0.5, true)] else [(1.0, left)]
    [("step", product moves)]
  key := fun x => String.ofList (x.map fun b => if b then '1' else '0')

abbrev chain (n : Nat) : Chain St := chainOf Float n

def steps (ref : Float) : Property St :=
  { name := "steps", prism := "filter(max, R=? [ F \"stable\" ], \"init\")",
    eval := R (fun x => tokens x == 1) (fun _ => 1), filter := .max, reference := some ref,
    source := "QVBS herman, Storm (exact)" }

/-- herman3..herman15 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [Model.ofChain "dtmcs/herman" "herman3.pm" (chain 3) [steps 1.3333333333333333] (some 8) (some 28),
   Model.ofChain "dtmcs/herman" "herman5.pm" (chain 5) [steps 3.2] (some 32) (some 244),
   Model.ofChain "dtmcs/herman" "herman7.pm" (chain 7) [steps 6.857142857142857] (some 128) (some 2188),
   Model.ofChain "dtmcs/herman" "herman9.pm" (chain 9) [steps 12] (some 512) (some 19684),
   Model.ofChain "dtmcs/herman" "herman11.pm" (chain 11) [steps 17.454545454545453] (some 2048) (some 177148),
   Model.ofChain "dtmcs/herman" "herman13.pm" (chain 13) [{ steps 0 with reference := none }] (some 8192) (some 1594324)
     (slow := true) (note := "QVBS records no value for N=13"),
   Model.ofChain "dtmcs/herman" "herman15.pm" (chain 15) [steps 33.333333333333336] (some 32768) (some 14348908)
     (slow := true)]

end PrismExamples.Herman
