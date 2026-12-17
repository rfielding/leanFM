import LeanFM.Probabilistic

/-! A PRISM benchmark model transliterated into a `LeanFM.Probabilistic.Chain`, with what PRISM found on it:
its state and transition counts (from the benchmark suite's logs) and, for each property, a reference value
(from the Quantitative Verification Benchmark Set, naming the tool that computed it). -/

namespace PrismExamples
open LeanFM.Probabilistic

/-- PRISM's filter over the initial states: the first's value (a model with one initial state), or the
most, the least or the mean over all of them (`filter(max, ..., "init")`). -/
inductive Filter where
  | first | max | min | avg
  deriving BEq, Inhabited

/-- One property: its name and PRISM text, how its values are computed (each state's value, and whether
the computation stopped at its limit), the filter over initial states, and the reference value. -/
structure Property (σ : Type) where
  name : String
  prism : String
  eval : Built σ → FloatArray × Bool
  filter : Filter := .first
  reference : Option Float := none
  /-- where the reference value comes from: the set and the tool -/
  source : String := ""

/-- A property's value at the model's initial states, and whether its computation hit a limit. -/
structure Answer where
  name : String
  prism : String
  value : Float
  reference : Option Float
  source : String
  limited : Bool

structure Result where
  states : Nat
  transitions : Nat
  choices : Nat
  deadlocks : Nat
  limited : Bool
  problems : Array String
  answers : List Answer

/-- A model of the benchmark suite: its family (`dtmcs/brp`), file and constants as the suite's `models`
list gives them, PRISM's counts, and a closure computing the result. -/
structure Model where
  family : String
  file : String
  params : String := ""
  kind : Kind
  prismStates : Option Nat
  prismTransitions : Option Nat
  /-- an MDP's choices, when its log reports them -/
  prismChoices : Option Nat := none
  slow : Bool := false
  /-- why the model is listed but never built (too large for any check here) -/
  notRun : Option String := none
  note : String := ""
  run : Unit → Result

def filterValue {σ : Type} (b : Built σ) (f : Filter) (v : FloatArray) : Float :=
  let xs := b.initial.map (v[·]!)
  match f with
  | .first => xs[0]!
  | .max => xs.foldl (fun a x => if x > a then x else a) xs[0]!
  | .min => xs.foldl (fun a x => if x < a then x else a) xs[0]!
  | .avg => xs.foldl (· + ·) 0.0 / xs.size.toFloat

def Model.ofChain {σ : Type} (family file : String) (C : Chain σ) (props : List (Property σ))
    (states transitions : Option Nat) (params : String := "") (choices : Option Nat := none) (slow := false)
    (notRun : Option String := none) (note := "")
    (limit : Nat := 5000000) : Model where
  family := family
  file := file
  params := params
  kind := C.kind
  prismStates := states
  prismTransitions := transitions
  prismChoices := choices
  slow := slow
  notRun := notRun
  note := note
  run := fun _ =>
    let b := build C limit
    { states := b.size, transitions := b.transitions, choices := b.choiceCount, deadlocks := b.deadlocks,
      limited := b.limited, problems := b.problems,
      answers := props.map fun p =>
        let (v, lim) := p.eval b
        { name := p.name, prism := p.prism, value := filterValue b p.filter v, reference := p.reference,
          source := p.source, limited := lim } }

/-! Properties of PRISM's common forms. -/

/-- P=? [F goal] (Pmax, Pmin with `opt`). -/
def P {σ : Type} (goal : σ → Bool) (opt : Opt := .none) : Built σ → FloatArray × Bool := fun b =>
  let r := b.reachProb (b.mark goal) opt
  (r.values, r.limited)

/-- R=? [F goal] with a state reward and an action reward (Rmax, Rmin with `opt`). -/
def R {σ : Type} (goal : σ → Bool) (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0)
    (opt : Opt := .none) : Built σ → FloatArray × Bool := fun b =>
  let r := b.expReward (b.mark goal) stateRew actRew opt
  (r.values, r.limited)

/-- P=? [a U goal]: reaching goal along states where `a` holds (Pmax, Pmin with `opt`). -/
def U {σ : Type} (a goal : σ → Bool) (opt : Opt := .none) : Built σ → FloatArray × Bool := fun b =>
  let r := b.untilProb (b.mark a) (b.mark goal) opt
  (r.values, r.limited)

/-- P=? [F<=k goal], k steps. -/
def Psteps {σ : Type} (goal : σ → Bool) (k : Nat) (opt : Opt := .none) : Built σ → FloatArray × Bool :=
  fun b => (b.boundedReach (b.mark goal) k opt, false)

/-- R=? [C<=k], k steps. -/
def Rsteps {σ : Type} (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0) (k : Nat)
    (opt : Opt := .none) : Built σ → FloatArray × Bool :=
  fun b => (b.cumulativeSteps stateRew actRew k opt, false)

/-- P=? [F<=T goal], time T (a CTMC). -/
def Ptime {σ : Type} (goal : σ → Bool) (T : Float) : Built σ → FloatArray × Bool :=
  fun b => (b.timeBoundedReach (b.mark goal) T, false)

/-- R=? [C<=T], time T (a CTMC). -/
def Rtime {σ : Type} (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0) (T : Float) :
    Built σ → FloatArray × Bool :=
  fun b => (b.cumulativeTime stateRew actRew T, false)

/-- R=? [I=T], time T (a CTMC). -/
def Rinstant {σ : Type} (stateRew : σ → Float) (T : Float) : Built σ → FloatArray × Bool :=
  fun b => (b.instantaneous stateRew T, false)

/-- S=? [goal]: the long-run probability of goal. -/
def S {σ : Type} (goal : σ → Bool) : Built σ → FloatArray × Bool := fun b =>
  b.longRun fun s => match b.states[s]? with | some x => if goal x then 1.0 else 0.0 | none => 0.0

/-- R=? [S]: the long-run reward rate (state rewards, and action rewards times their rates in a CTMC). -/
def Rsteady {σ : Type} (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0) :
    Built σ → FloatArray × Bool := fun b =>
  b.longRun fun s => if b.kind == .ctmc then b.rewardRate stateRew actRew s
    else match b.states[s]? with | some x => stateRew x | none => 0.0

/-- The product of independent distributions, one per component: how modules synchronising on one
action step together. -/
def product {W α : Type} [Weight W] : List (List (W × α)) → List (W × List α)
  | [] => [(1, [])]
  | d :: ds => d.flatMap fun (p, a) => (product ds).map fun (q, as) => (p * q, a :: as)

/-- A directory of the benchmark suite with no model compared, and why. -/
structure Skipped where
  family : String
  reason : String

end PrismExamples
