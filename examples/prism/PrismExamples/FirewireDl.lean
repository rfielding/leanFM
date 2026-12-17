import PrismExamples.Model

/-! Transliterated from models/mdps/firewire_dl of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the abstract IEEE 1394 FireWire root contention protocol with integer semantics
and a deadline clock, from Kwiatkowska, Norman and Sproston, "Probabilistic model checking of deadline
properties in the IEEE 1394 FireWire root contention protocol", Formal Aspects of Computing 2003). Reference
values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/firewire_dl,
computed exactly by Storm.

`firewire_abst` with a second clock `y` that counts time since the start: once it passes `deadline` the
protocol moves to `s=10` and stays. `deadline` is the least probability, over the schedulers, of electing a
root (`s=9`) before then.

How the PRISM constructs are written: the module's variables are the structure `St` (y, x, s, all starting
at 0, their ranges' low bounds), rendered whole by `key`. Every command is unlabelled, and each enabled one
is a choice of the MDP, its updates a distribution; one module has nothing to synchronise with. The
constants `deadline` and `delay` are the arguments of `chain`. -/

namespace PrismExamples.FirewireDl
open LeanFM.Probabilistic

/-- The deadline clock y, the clock x and the state s. -/
structure St where
  y : Nat := 0
  x : Nat := 0
  s : Nat := 0

def kx : Nat := 167
def fast : Float := 0.5
def slow : Float := 1 - fast

/-- The module's commands enabled in `v`, each a choice with its distribution. -/
def choices (delay deadline : Nat) (v : St) : List (String × List (Float × St)) :=
  let tick : St := { v with x := min (v.x + 1) (kx + 1), y := min (v.y + 1) (deadline + 1) }
  let go (n : Nat) : St := { v with s := n, x := 0 }
  let pick (a b : Nat) : List (Float × St) := [(fast, go a), (slow, go b)]
  let ok := v.y ≤ deadline
  let cmd (g : Bool) (d : List (Float × St)) := if g then [("", d)] else []
  let late := cmd (v.y > deadline && v.s < 9) [(1.0, { v with s := 10, y := 0 })]
  let body := match v.s with
    | 0 => cmd (v.x < delay) [(1.0, tick)] ++
           cmd ok [(fast, { v with s := 1 }), (slow, { v with s := 4 })] ++
           cmd ok [(fast, { v with s := 2 }), (slow, { v with s := 3 })]
    | 1 => cmd (v.x < delay) [(1.0, tick)] ++ cmd ok (pick 5 6)
    | 2 => cmd (v.x < delay) [(1.0, tick)] ++ cmd ok (pick 5 7)
    | 3 => cmd (v.x < delay) [(1.0, tick)] ++ cmd ok (pick 6 8)
    | 4 => cmd (v.x < delay) [(1.0, tick)] ++ cmd ok (pick 7 8)
    | 5 => cmd (v.x < 85) [(1.0, tick)] ++ cmd (v.x ≥ 76 && ok) [(1.0, go 0)] ++
           cmd (v.x + delay ≥ 76 && ok) [(1.0, go 9)]
    | 6 | 7 => cmd (v.x < 167) [(1.0, tick)] ++ cmd (v.x + delay ≥ 159 && ok) [(1.0, go 9)]
    | 8 => cmd (v.x < 167) [(1.0, tick)] ++ cmd (v.x ≥ 159 && ok) [(1.0, go 0)] ++
           cmd (v.x + delay ≥ 159 && ok) [(1.0, go 9)]
    | _ => [("", [(1.0, v)])]
  body ++ late

def chain (delay deadline : Nat) : Chain St where
  kind := .mdp
  init := [{}]
  choices := choices delay deadline
  key := fun v => s!"{v.y},{v.x},{v.s}"

def src : String := "QVBS firewire_dl, Storm (exact)"

def deadlineProp (ref : Float) : Property St :=
  { name := "deadline", prism := "Pmin=? [ F s=9 ]", eval := P (·.s == 9) .min, reference := some ref,
    source := src }

def model (delay deadline : Nat) (ref : Float) (states transitions choices : Nat) : Model :=
  Model.ofChain "mdps/firewire_dl" "firewire_dl.nm" (chain delay deadline) [deadlineProp ref] (some states)
    (some transitions) (params := s!"delay={delay},deadline={deadline}") (choices := some choices)
    (slow := states > 100000 || transitions > 1000000)

/-- The suite's eight models, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 3 200 0.5 14824 17607 16671,
   model 3 400 0.78125 69683 81321 77853,
   model 3 600 0.931640625 168411 197360 189524,
   model 3 800 0.975494384765625 290017 339865 327229,
   model 36 200 0 68056 113671 96355,
   model 36 400 0.625 220565 390270 328554,
   model 36 600 0.8515625 375765 672470 566354,
   model 36 800 0.939453125 530965 954670 804154]

end PrismExamples.FirewireDl
