import PrismExamples.Model

/-! Transliterated from models/mdps/firewire_abst of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the abstract IEEE 1394 FireWire root contention protocol with integer semantics,
from Kwiatkowska, Norman and Sproston, "Probabilistic model checking of deadline properties in the IEEE 1394
FireWire root contention protocol", Formal Aspects of Computing 2003). Reference values from the Quantitative
Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/firewire_abst, computed exactly by Storm.

The abstraction of `firewire` to one module: a state `s` saying what each node has picked (start, fast or
slow) and one clock `x`. In contention (`s=0`) a `round` begins: the scheduler picks which node decides
first, each decision fast or slow with probability 1/2; after both, the clock decides whether contention
repeats or a root is elected (`s=9`). The scheduler also picks when time passes.

How the PRISM constructs are written: the module's variables are the structure `St` (x, s, both starting
at 0, their ranges' low bounds), rendered whole by `key`. Each command is one choice of the MDP, named by its
action (`time`, `round`, or "" when unlabelled), its updates a distribution; one module has nothing to
synchronise with, so the commands enabled in a state are its choices, in order. `label "done"` is `done`;
`rewards "time"` (`[time] true : 1`) and `rewards "rounds"` (`[round] true : 1`) are action rewards. -/

namespace PrismExamples.FirewireAbst
open LeanFM.Probabilistic

/-- The clock x and the state s. -/
structure St where
  x : Nat := 0
  s : Nat := 0
  deriving DecidableEq

def kx : Nat := 167

/-- The module's commands enabled in `v`, each a choice: its action and its distribution, over any weight
type: `chain` (floats) is checked, and its `Rat` instance is what Proofs/FirewireAbst.lean proves. -/
def choicesOf (W : Type) [Weight W] (delay : Nat) (v : St) : List (String × List (W × St)) :=
  let fast : W := 0.5
  let slow : W := 1 - fast
  let tick : St := { v with x := min (v.x + 1) (kx + 1) }
  let go (n : Nat) : St := { s := n, x := 0 }
  let pick (a b : Nat) : List (W × St) := [(fast, go a), (slow, go b)]
  let time (g : Bool) : List (String × List (W × St)) := if g then [("time", [(1.0, tick)])] else []
  let cmd (g : Bool) (a : String) (d : List (W × St)) := if g then [(a, d)] else []
  match v.s with
  | 0 => time (v.x < delay) ++ [("round", [(fast, { v with s := 1 }), (slow, { v with s := 4 })]),
                                 ("round", [(fast, { v with s := 2 }), (slow, { v with s := 3 })])]
  | 1 => time (v.x < delay) ++ [("", pick 5 6)]
  | 2 => time (v.x < delay) ++ [("", pick 5 7)]
  | 3 => time (v.x < delay) ++ [("", pick 6 8)]
  | 4 => time (v.x < delay) ++ [("", pick 7 8)]
  | 5 => time (v.x < 85) ++ cmd (v.x ≥ 76) "" [(1.0, go 0)] ++ cmd (v.x + delay ≥ 76) "" [(1.0, go 9)]
  | 6 | 7 => time (v.x < 167) ++ cmd (v.x + delay ≥ 159) "" [(1.0, go 9)]
  | 8 => time (v.x < 167) ++ cmd (v.x ≥ 159) "" [(1.0, go 0)] ++ cmd (v.x + delay ≥ 159) "" [(1.0, go 9)]
  | _ => [("", [(1.0, v)])]

def chainOf (W : Type) [Weight W] (delay : Nat) : ChainOf W St where
  kind := .mdp
  init := [{}]
  choices := choicesOf W delay
  key := fun v => s!"{v.x},{v.s}"

abbrev chain (delay : Nat) : Chain St := chainOf Float delay

/-- `label "done"`: s=9. -/
def done (v : St) : Bool := v.s == 9

/-- `rewards "time"` and `rewards "rounds"`: 1 on each `time`, each `round` step. -/
def time (_ : St) (a : String) : Float := if a == "time" then 1 else 0
def rounds (_ : St) (a : String) : Float := if a == "round" then 1 else 0

def src : String := "QVBS firewire_abst, Storm (exact)"

def props (timeMax timeMin : Float) : List (Property St) :=
  [{ name := "elected", prism := "P>=1 [ F \"done\" ] (qualitative: Pmin, reference 1)",
     eval := P done .min, reference := some 1.0, source := src },
   { name := "rounds", prism := "R{\"rounds\"}min=? [ F \"done\" ]",
     eval := R done (fun _ => 0) rounds .min, reference := some 1.0, source := src },
   { name := "time_max", prism := "R{\"time\"}max=? [ F \"done\" ]",
     eval := R done (fun _ => 0) time .max, reference := some timeMax, source := src },
   { name := "time_min", prism := "R{\"time\"}min=? [ F \"done\" ]",
     eval := R done (fun _ => 0) time .min, reference := some timeMin, source := src }]

/-- The suite's two models, delay 3 and 36, with PRISM's counts from their logs. -/
def models : List Model :=
  [Model.ofChain "mdps/firewire_abst" "firewire_abst.nm" (chain 3) (props 299 135.25) (some 611) (some 718)
     (params := "delay=3") (choices := some 694),
   Model.ofChain "mdps/firewire_abst" "firewire_abst.nm" (chain 36) (props 365 102.25) (some 776) (some 1411)
     (params := "delay=36") (choices := some 1189)]

end PrismExamples.FirewireAbst
