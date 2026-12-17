import PrismExamples.Model

/-! Transliterated from models/dtmcs/nand of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the PRISM
benchmark suite; NAND multiplexing after Han and Jonker, IEEE Trans. Nanotechnology 2002, modelled by Norman,
Parker, Kwiatkowska and Shukla, 2003). Reference values from the Quantitative Verification Benchmark Set
(qcomp.org, CC-BY 4.0), benchmarks/dtmc/nand, computed exactly by Storm.

A bundle of N wires passes through M = 2K+1 multiplexing stages of unreliable NAND gates (each faulty with
probability perr = 0.02; initial inputs stimulated with probability prob1 = 0.9). The stages are computed one
gate at a time in a single module that reuses its variables: u the stage, c the gates done, s the step within a
gate, z the outputs equal to 1, zx and zy the old outputs left to choose from, x and y the gate's inputs.
`reliable` is the probability that fewer than 10% of the final outputs are erroneous.

How it is written in Lean. One module, so every command is unlabelled: a state is one structure holding every
variable and `choices` returns one choice per enabled command (`build` takes several with equal probability, as
PRISM does, and gives a state with none a self-loop, as when s=3 and z=N). Each command is a guard and its
outcomes, a probability and the next state written with `{ x with .. }`. PRISM's `/` is real division, so
`zy/(N-c)` and `z/N` are computed in `Float`. The file's unnamed reward structure (the final value z/N) is not
used by the property, so it is left out. -/

namespace PrismExamples.Nand
open LeanFM.Probabilistic

def perr : Float := 0.02
def prob1 : Float := 0.9

structure St where
  u : Nat := 1
  c : Nat := 0
  s : Nat := 0
  z : Nat := 0
  zx : Nat := 0
  zy : Nat := 0
  x : Nat := 0
  y : Nat := 0

def key (v : St) : String := s!"{v.u},{v.c},{v.s},{v.z},{v.zx},{v.zy},{v.x},{v.y}"

/-- The enabled commands of the one module `multiplex`, each a distribution over next states. -/
def commands (N K : Nat) (v : St) : List (List (Float × St)) :=
  let M := 2 * K + 1
  let one : St → List (Float × St) := fun w => [(1.0, w)]
  let cmds : List (Bool × List (Float × St)) :=
    [(v.s == 0 && v.c < N, one { v with s := 1 }),
     (v.s == 0 && v.c == N && v.u < M, one { v with s := 1, zx := v.z, zy := v.z, z := 0, u := v.u + 1, c := 0 }),
     (v.s == 0 && v.c == N && v.u == M, one { v with s := 4, zx := 0, zy := 0, x := 0, y := 0 }),
     (v.s == 1 && v.u == 1, [(prob1, { v with x := 1, s := 2 }), (1 - prob1, { v with x := 0, s := 2 })]),
     (v.s == 1 && v.u > 1 && v.zx > 0, one { v with x := 1, s := 2, zx := v.zx - 1 }),
     (v.s == 1 && v.u > 1 && v.zx == 0, one { v with x := 0, s := 2 }),
     (v.s == 2 && v.u == 1, [(prob1, { v with y := 1, s := 3 }), (1 - prob1, { v with y := 0, s := 3 })]),
     (v.s == 2 && v.u > 1 && v.zy < N - v.c && v.zy > 0,
       let q := v.zy.toFloat / (N - v.c).toFloat
       [(q, { v with y := 1, s := 3, zy := v.zy - 1 }), (1 - q, { v with y := 0, s := 3 })]),
     (v.s == 2 && v.u > 1 && v.zy == N - v.c && v.c < N, one { v with y := 1, s := 3, zy := v.zy - 1 }),
     (v.s == 2 && v.u > 1 && v.zy == 0, one { v with y := 0, s := 3 }),
     (v.s == 3 && v.z < N && v.c < N,
       [(1 - perr, { v with z := v.z + (1 - v.x * v.y), s := 0, c := v.c + 1, x := 0, y := 0 }),
        (perr, { v with z := v.z + v.x * v.y, s := 0, c := v.c + 1, x := 0, y := 0 })]),
     (v.s == 4, one v)]
  cmds.filterMap fun (g, d) => if g then some d else none

def chain (N K : Nat) : Chain St where
  init := [{}]
  choices := fun v => (commands N K v).map fun d => ("", d)
  key := key

def reliable (N : Nat) (ref : Float) : Property St :=
  { name := "reliable", prism := "P=? [ F s=4 & z/N<0.1 ]",
    eval := P fun v => v.s == 4 && v.z.toFloat / N.toFloat < 0.1, reference := some ref,
    source := "QVBS nand, Storm (exact)" }

def model (N K states transitions : Nat) (ref : Float) (slow := false) : Model :=
  Model.ofChain "dtmcs/nand" "nand.pm" (chain N K) [reliable N ref] (some states) (some transitions)
    (params := s!"N={N},K={K}") (slow := slow)

/-- The models the suite's `models` lists (it comments out N=60 with K=3 and 4), with PRISM's counts. -/
def models : List Model :=
  [model 20 1 78332 121512 0.28641904638485044,
   model 20 2 154942 239832 0.4128626239673106 (slow := true),
   model 20 3 231552 358152 0.46854396382986685 (slow := true),
   model 20 4 308162 476472 0.49415805979777433 (slow := true),
   model 40 1 1004862 1581422 0.2864873082856141 (slow := true),
   model 40 2 2003082 3150462 0.483805479851772 (slow := true),
   model 40 3 3001302 4719502 0.577706913883102 (slow := true),
   model 40 4 3999522 6288542 0.6186822208152001 (slow := true),
   model 60 1 4717592 7463732 0.2694609918038636 (slow := true),
   model 60 2 9420422 14899892 0.5175335545543008 (slow := true)]

end PrismExamples.Nand
