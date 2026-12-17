import PrismExamples.Model

/-! Transliterated from models/ctmcs/tandem of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the tandem queueing network of Hermanns, Meyer-Kayser and Siegle, PMCCS 1999).
Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/ctmc/tandem, computed exactly by Storm.

Two queues of capacity `c` in series. Customers arrive at the first (`serverC`) at rate 4c; its server has
two phases: from phase 1 a customer is routed on at rate 1.8 or the server moves to phase 2 at rate 0.2,
from phase 2 it is routed on at rate 2 and returns to phase 1. Routing (`route`) needs room in the second
queue (`serverM`), which serves at rate 4. `customers` is the long-run expected number of customers.

How the PRISM constructs are written here:
- A state is the three variables `sc`, `ph`, `sm` in a structure; they start at their lower bounds
  (0, 1, 0), and `key` renders all three.
- Unlabelled commands are choices of their own. `route` is labelled in both modules: serverC's two
  `route` commands (phase 1 and phase 2) each combine with serverM's one, the rates multiplied (serverM's
  is 1) and the updates applied together; with the second queue full serverM blocks it.
- In a CTMC every transition is a choice of its own; `build` adds the rates of those reaching one state.
- The reward `true : sc + sm` is a state reward; `R{"customers"}=? [ S ]` is `Rsteady`.

Left out: `customers_T` (R=? [I=t]), `first_queue` and `network` (P=? [F<=t …]), `second_queue`
(a time-bounded until): QVBS records no value for them. -/

namespace PrismExamples.Tandem
open LeanFM.Probabilistic

structure St where
  sc : Nat
  ph : Nat
  sm : Nat
  deriving DecidableEq

def mu1a {W : Type} [Weight W] : W := 0.1 * 2
def mu1b {W : Type} [Weight W] : W := 0.9 * 2
def mu2 {W : Type} [Weight W] : W := 2
def kappa {W : Type} [Weight W] : W := 4

/-- The network over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Tandem.lean proves. -/
def chainOf (W : Type) [Weight W] (c : Nat) : ChainOf W St where
  kind := .ctmc
  init := [⟨0, 1, 0⟩]
  choices := fun s =>
    let lambda : W := 4.0 * Weight.ofNat c
    -- serverM's [route] (sm<c) -> 1 : (sm'=sm+1) takes part in both of serverC's route commands
    let roomM := s.sm < c
    let all : List (String × List (W × St)) :=
      [("arrive", if s.sc < c then [(lambda, { s with sc := s.sc + 1 })] else []),
       ("route", if s.sc > 0 && s.ph == 1 && roomM then [(mu1b * 1, { s with sc := s.sc - 1, sm := s.sm + 1 })] else []),
       ("phase", if s.sc > 0 && s.ph == 1 then [(mu1a, { s with ph := 2 })] else []),
       ("route", if s.sc > 0 && s.ph == 2 && roomM then
          [(mu2 * 1, { s with ph := 1, sc := s.sc - 1, sm := s.sm + 1 })] else []),
       ("serveM", if s.sm > 0 then [(kappa, { s with sm := s.sm - 1 })] else [])]
    all.filter fun (_, d) => !d.isEmpty
  key := fun s => s!"{s.sc},{s.ph},{s.sm}"

abbrev chain (c : Nat) : Chain St := chainOf Float c

def customers (ref : Option Float) : Property St :=
  { name := "customers", prism := "R{\"customers\"}=? [ S ]",
    eval := Rsteady fun s => (s.sc + s.sm).toFloat, reference := ref, source := "QVBS tandem, Storm (exact)" }

def model (c : Nat) (ref : Option Float) (states transitions : Nat) (slow := false) : Model :=
  Model.ofChain "ctmcs/tandem" "tandem.sm" (chain c) [customers ref] (some states) (some transitions)
    (params := s!"c={c}") (slow := slow)
    (note := if ref.isNone then s!"QVBS records no value for c={c}" else "")

/-- c=5..4095 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 5 (some 5.679249959967679) 66 189,
   model 7 (some 7.7465621853360425) 120 363,
   model 15 (some 15.798592927169762) 496 1619,
   model 31 (some 31.81500388515128) 2016 6819,
   model 63 none 8128 27971,
   model 127 none 32640 113283,
   model 255 none 130816 455939 (slow := true),
   model 511 none 523776 1829379 (slow := true),
   model 1023 none 2096128 7328771 (slow := true),
   model 2047 none 8386560 29337603 (slow := true),
   model 4095 none 33550336 117395459 (slow := true)]

end PrismExamples.Tandem
