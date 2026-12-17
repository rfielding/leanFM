import PrismExamples.Model

/-! Transliterated from models/dtmcs/crowds of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; Reiter and Rubin's Crowds anonymity protocol, ACM TISSEC 1998, modelled by Vitaly
Shmatikov, 2002). Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/dtmc/crowds, computed exactly by Storm.

A sender hides among CrowdSize good members (and a share badC = 0.091 of bad ones): each member forwards a
message to a random member with probability PF = 0.8 or delivers it. A bad member that receives the message
records who passed it on (`observe0` .. `observe19`, one counter per good member). The protocol runs TotalRuns
times; `positive` is the probability that the bad members see the real sender (member 0) more than once.

How it is written in Lean. The model is one module, so every command is unlabelled: a state is one structure
holding every variable (all twenty observe counters, whatever CrowdSize is, as the PRISM file declares them),
and `choices` returns one choice per enabled command, which `build` takes with equal probability, as PRISM
does. Each command is a guard and its outcomes, each a probability and the next state written with `{ x with
.. }`. The six `recordLast & CrowdSize=k` commands are one, guarded by CrowdSize being one of those sizes, and
the twenty `lastSeen=i & badObserve` commands one, for the i that lastSeen holds. -/

namespace PrismExamples.Crowds
open LeanFM.Probabilistic

def PF {W : Type} [Weight W] : W := 0.8
def badC {W : Type} [Weight W] : W := 0.091
def MaxGood : Nat := 20

structure St where
  launch : Bool := true
  new : Bool := false
  runCount : Nat
  start : Bool := false
  run : Bool := false
  lastSeen : Nat := MaxGood
  good : Bool := false
  bad : Bool := false
  recordLast : Bool := false
  badObserve : Bool := false
  deliver : Bool := false
  done : Bool := false
  /-- observe0 .. observe19 -/
  observe : Array Nat := .replicate MaxGood 0
  deriving DecidableEq

def key (x : St) : String :=
  s!"{x.launch},{x.new},{x.runCount},{x.start},{x.run},{x.lastSeen},{x.good},{x.bad},{x.recordLast},{x.badObserve},{x.deliver},{x.done}|{x.observe}"

/-- The enabled commands of the one module `crowds`, each a distribution over next states. -/
def commands (W : Type) [Weight W] (TotalRuns CrowdSize : Nat) (x : St) : List (List (W × St)) :=
  let one : St → List (W × St) := fun y => [(1, y)]
  (if x.launch then [one { x with new := true, runCount := TotalRuns, launch := false }] else []) ++
  (if x.new && x.runCount > 0 then [one { x with runCount := x.runCount - 1, new := false, start := true }] else []) ++
  (if x.start then [one { x with lastSeen := 0, run := true, deliver := false, start := false }] else []) ++
  (if !x.good && !x.bad && !x.deliver && x.run then
    [[(1 - badC, { x with good := true, recordLast := true, run := false }),
      (badC, { x with bad := true, badObserve := true, run := false })]] else []) ++
  (if x.good && !x.deliver && x.run then [[(PF, { x with good := false }), (1 - PF, { x with deliver := true })]]
   else []) ++
  (if x.recordLast && [2, 4, 5, 10, 15, 20].contains CrowdSize then
    [(List.range CrowdSize).map fun i =>
      (1 / Weight.ofNat CrowdSize, { x with lastSeen := i, recordLast := false, run := true })] else []) ++
  (let i := x.lastSeen
   if i < MaxGood && x.badObserve && x.observe[i]! < TotalRuns then
     [one { x with observe := x.observe.modify i (· + 1), deliver := true, run := true, badObserve := false }]
   else []) ++
  (if x.deliver && x.run then
    [one { x with done := true, deliver := false, run := false, good := false, bad := false }] else []) ++
  (if x.done then [one { x with new := true, done := false, run := false, lastSeen := MaxGood }] else [])

/-- The module over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Crowds.lean proves. -/
def chainOf (W : Type) [Weight W] (TotalRuns CrowdSize : Nat) : ChainOf W St where
  init := [{ runCount := TotalRuns }]
  choices := fun x => (commands W TotalRuns CrowdSize x).map fun d => ("", d)
  key := key

abbrev chain (TotalRuns CrowdSize : Nat) : Chain St := chainOf Float TotalRuns CrowdSize

def positive (ref : Float) : Property St :=
  { name := "positive", prism := "P=? [ F observe0>1 ]", eval := P (·.observe[0]! > 1), reference := some ref,
    source := "QVBS crowds, Storm (exact)" }

def model (TotalRuns CrowdSize states transitions : Nat) (ref : Float) (slow := false) : Model :=
  Model.ofChain "dtmcs/crowds" "crowds.pm" (chain TotalRuns CrowdSize) [positive ref] (some states)
    (some transitions) (params := s!"TotalRuns={TotalRuns},CrowdSize={CrowdSize}") (slow := slow)

/-- The suite's sixteen models, TotalRuns 3 to 6 and CrowdSize 5, 10, 15, 20, with PRISM's counts. QVBS's
values are for the same constants (its file counts fewer states for some, from a slightly different model,
but the same probabilities). -/
def models : List Model :=
  [model 3 5 1198 2038 0.05296253509523565,
   model 4 5 3515 6035 0.09619923114483922,
   model 5 5 8653 14953 0.14580523773601864,
   model 6 5 18817 32677 0.19916173482259542,
   model 3 10 6563 15143 0.03679081147658523,
   model 4 10 30070 70110 0.06798654506055131,
   model 5 10 111294 261444 0.10478678887151971 (slow := true),
   model 6 10 352535 833015 0.14548520103083834 (slow := true),
   model 3 15 19228 55948 0.03199550483232037,
   model 4 15 119800 352360 0.05946296108294738 (slow := true),
   model 5 15 592060 1754860 0.09216125204017474 (slow := true),
   model 6 15 2464168 7347928 0.12865369542143604 (slow := true),
   model 3 20 42318 148578 0.029713032798049065,
   model 4 20 333455 1183535 0.055378074743379316 (slow := true),
   model 5 20 2061951 7374951 0.08606905443651044 (slow := true),
   model 6 20 10633591 38261191 0.12047637088459826 (slow := true)]

end PrismExamples.Crowds
