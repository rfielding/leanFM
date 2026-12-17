import Std.Data.HashMap

/-! Probabilistic models and PRISM's common questions about them (clause selfhost.logic.probabilistic).

A `Chain` is a state type, its initial states, a key giving a state's identity, and for each state its
choices, each a name and a distribution over successors. One choice per state is a DTMC (several enabled
commands are combined, each taken with equal probability, as PRISM does); several are an MDP, where a
scheduler picks; rates instead of probabilities are a CTMC (several enabled commands add their rates).

`build` explores the reachable states and lays them out as arrays (each state's choices, each choice's
successors), counting states, transitions and choices as PRISM does: a state with no choice gets a self-loop.
The analyses answer per state, as floats: the probability of reaching a set (with `Opt.max`/`Opt.min` over an
MDP's schedulers), within k steps, or for a CTMC within time T; the expected reward accumulated until
reaching it (infinite exactly where it is reached with probability below 1), within k steps or time T, or at
time T; and the long-run probability or reward. Probability 0 and 1 come from graph analyses, so they are
exact; the rest is value iteration to a relative epsilon. -/

namespace LeanFM.Probabilistic

inductive Kind where
  | dtmc | mdp | ctmc
  deriving BEq, Repr, Inhabited

instance : ToString Kind where
  toString | .dtmc => "DTMC" | .mdp => "MDP" | .ctmc => "CTMC"

/-- A probabilistic model over weights `W`: each choice is a name and its successors with their
probabilities (rates for a CTMC). Written once over any `Weight`, the same model is a `Chain` (floats) for
checking and a chain over `Rat` for proofs (LeanFM.ProbabilisticExact). -/
structure ChainOf (W σ : Type) where
  kind : Kind := .dtmc
  init : List σ
  choices : σ → List (String × List (W × σ))
  key : σ → String

/-- A model with float probabilities, as the checker runs it. -/
abbrev Chain (σ : Type) := ChainOf Float σ

/-- What a model written over any weight type needs: arithmetic, decimal literals (`0.5`) and naturals. -/
class Weight (W : Type) extends Add W, Sub W, Mul W, Div W, OfScientific W where
  ofNat : Nat → W

instance : Weight Float where ofNat := Nat.toFloat
instance : Weight Rat where ofNat n := n

instance (priority := low) {W : Type} [Weight W] {n : Nat} : OfNat W n := ⟨Weight.ofNat n⟩

/-- The same model with its weights mapped, e.g. from `Rat` to `Float`. -/
def ChainOf.map {V W σ : Type} (f : V → W) (C : ChainOf V σ) : ChainOf W σ :=
  { kind := C.kind, init := C.init, key := C.key,
    choices := fun s => (C.choices s).map fun (n, d) => (n, d.map fun (p, t) => (f p, t)) }

/-- Over an MDP's schedulers: the most, the least; `none` for a DTMC or CTMC. -/
inductive Opt where
  | none | max | min
  deriving BEq, Repr, Inhabited

/-- The reachable states as arrays: state `s` has the choices `cStart[s] .. cStart[s+1]`, choice `c` the
successors `tStart[c] .. tStart[c+1]`, each a target and a probability (a rate for a CTMC). -/
structure Built (σ : Type) where
  kind : Kind
  states : Array σ
  initial : Array Nat
  cStart : Array Nat
  /-- the commands a choice combines, each a name and its weight: for a DTMC the probability it is taken
  (1/k of k enabled), for an MDP 1, for a CTMC its rate (self-loops excluded); action rewards use these -/
  cNames : Array (Array (String × Float))
  tStart : Array Nat
  target : Array Nat
  prob : FloatArray
  /-- each successor's probability in the embedded chain: `prob` for a DTMC or MDP; for a CTMC a rate over
  the exit rate, a self-loop 0, and 1 on an absorbing state's self-loop -/
  eprob : FloatArray
  /-- a CTMC state's exit rate, self-loops excluded -/
  exit : FloatArray
  deadlocks : Nat
  limited : Bool
  problems : Array String

namespace Built
variable {σ : Type}

def size (b : Built σ) : Nat := b.states.size
/-- Transitions as PRISM counts them: each choice's distinct successors. -/
def transitions (b : Built σ) : Nat := b.target.size
def choiceCount (b : Built σ) : Nat := b.cNames.size

/-- The successors of choice `c`, each a target and its probability. For a CTMC the probabilities are
those of the embedded chain (a rate over the exit rate, self-loops dropped; an absorbing state loops). -/
@[inline] def succ (b : Built σ) (_s c : Nat) : Array (Nat × Float) := Id.run do
  let mut out := #[]
  for j in [b.tStart[c]! : b.tStart[c+1]!] do
    let p := b.eprob[j]!
    if p > 0 then out := out.push (b.target[j]!, p)
  return out

end Built

/-- Explore the states reachable from `C.init`, at most `limit` of them. -/
def build {σ : Type} (C : Chain σ) (limit : Nat := 5000000) : Built σ := Id.run do
  let mut index : Std.HashMap String Nat := {}
  let mut states : Array σ := #[]
  let mut initial : Array Nat := #[]
  for s in C.init do
    let k := C.key s
    match index.get? k with
    | some i => if !initial.contains i then initial := initial.push i
    | none =>
      index := index.insert k states.size
      initial := initial.push states.size
      states := states.push s
  let mut cStart : Array Nat := #[0]
  let mut cNames : Array (Array (String × Float)) := #[]
  let mut tStart : Array Nat := #[0]
  let mut target : Array Nat := #[]
  let mut prob : FloatArray := .empty
  let mut exit : FloatArray := .empty
  let mut deadlocks := 0
  let mut limited := false
  let mut problems : Array String := #[]
  let mut i := 0
  while h : i < states.size do
    let s := states[i]
    let raw := C.choices s
    -- a DTMC takes each of several enabled commands with equal probability; a CTMC adds their rates
    let key := C.key s
    -- a command's weight: a CTMC command's rate (self-loops excluded), else its share of the choice
    let weight := fun (k : Nat) (d : List (Float × σ)) =>
      if C.kind == .ctmc then d.foldl (fun a (p, t) => if C.key t == key then a else a + p) 0.0
      else if C.kind == .dtmc then 1.0 / k.toFloat else 1.0
    let cs : List (Array (String × Float) × List (Float × σ)) :=
      if C.kind == .mdp || raw.length ≤ 1 then raw.map fun (n, d) => (#[(n, weight 1 d)], d)
      else
        let w := if C.kind == .dtmc then 1.0 / raw.length.toFloat else 1.0
        [(raw.toArray.map (fun (n, d) => (n, weight raw.length d)),
          raw.flatMap fun (_, d) => d.map fun (p, t) => (p * w, t))]
    let mut cs := cs
    if cs.isEmpty then
      deadlocks := deadlocks + 1
      cs := [(#[("(deadlock)", if C.kind == .ctmc then 0.0 else 1.0)], [(1.0, s)])]
    let mut out := 0.0
    for (names, dist) in cs do
      -- merge the successors of one choice by key, dropping probability 0
      let mut merged : Array (Nat × Float) := #[]
      let mut slot : Std.HashMap Nat Nat := {}
      let mut total := 0.0
      for (p, t) in dist do
        if C.kind == .ctmc && (p < 0 || p.isNaN || p.isInf) then
          problems := problems.push s!"state {C.key s}, choice {names}: rate {p} is not a finite non-negative number"
        if p != 0 then
          total := total + p
          let k := C.key t
          let mut j := states.size
          match index.get? k with
          | some j' => j := j'
          | none =>
            if states.size ≥ limit then
              limited := true
            else
              index := index.insert k states.size
              states := states.push t
          if j < states.size then
            match slot.get? j with
            | some m => merged := merged.modify m fun (a, q) => (a, q + p)
            | none =>
              slot := slot.insert j merged.size
              merged := merged.push (j, p)
            if C.kind == .ctmc && j != i then out := out + p
      if C.kind != .ctmc && (total - 1.0).abs > 1e-9 then
        problems := problems.push s!"state {C.key s}, choice {names}: probabilities sum to {total}, not 1"
      cNames := cNames.push names
      for (j, p) in merged do
        target := target.push j
        prob := prob.push p
      tStart := tStart.push target.size
    cStart := cStart.push cNames.size
    exit := exit.push out
    i := i + 1
  let mut eprob := prob
  if C.kind == .ctmc then
    for s in [0 : states.size] do
      let e := exit[s]!
      for c in [cStart[s]! : cStart[s+1]!] do
        for j in [tStart[c]! : tStart[c+1]!] do
          let p := if target[j]! == s then (if e == 0 then 1.0 else 0.0) else prob[j]! / e
          eprob := eprob.set! j p
  return { kind := C.kind, states, initial, cStart, cNames, tStart, target, prob, eprob, exit, deadlocks,
           limited, problems }

namespace Built
variable {σ : Type}

/-- For each state, the states with a transition to it. -/
def predecessors (b : Built σ) : Array (Array Nat) := Id.run do
  let mut pre : Array (Array Nat) := .replicate b.size #[]
  for s in [0 : b.size] do
    for c in [b.cStart[s]! : b.cStart[s+1]!] do
      for (t, _) in b.succ s c do
        if t != s then pre := pre.modify t (·.push s)
  return pre

/-- The states in `allowed` that reach `goal` along a path within `allowed` (the goal states included). -/
def reachE (b : Built σ) (pre : Array (Array Nat)) (goal : Array Bool) (allowed : Nat → Bool) : Array Bool :=
  Id.run do
  let mut seen := goal
  let mut stack : Array Nat := #[]
  for s in [0 : b.size] do
    if goal[s]! then stack := stack.push s
  while stack.size > 0 do
    let t := stack[stack.size - 1]!
    stack := stack.pop
    for s in pre[t]! do
      if !seen[s]! && allowed s then
        seen := seen.set! s true
        stack := stack.push s
  return seen

/-- The states from which some scheduler avoids `goal` forever: each keeps a choice staying among them. -/
def avoidE (b : Built σ) (goal : Array Bool) : Array Bool := Id.run do
  let mut a : Array Bool := goal.map (!·)
  let mut changed := true
  while changed do
    changed := false
    for s in [0 : b.size] do
      if a[s]! then
        let mut keeps := false
        for c in [b.cStart[s]! : b.cStart[s+1]!] do
          if (b.succ s c).all fun (t, _) => a[t]! then keeps := true
        if !keeps then
          a := a.set! s false
          changed := true
  return a

/-- The states with probability 0 of reaching `goal`: under every scheduler (max, a DTMC or CTMC) or
under some (min). -/
def prob0 (b : Built σ) (pre : Array (Array Nat)) (goal : Array Bool) (opt : Opt) : Array Bool :=
  if opt == .min then b.avoidE goal
  else (b.reachE pre goal fun _ => true).map (!·)

/-- The states with probability 1 of reaching `goal`: under every scheduler (min, a DTMC or CTMC) or
under some (max). -/
def prob1 (b : Built σ) (pre : Array (Array Nat)) (goal : Array Bool) (opt : Opt) : Array Bool := Id.run do
  if opt != .max then
    -- below 1 exactly where a state of probability 0 (some scheduler's, for min) is reachable avoiding goal
    let zero := b.prob0 pre goal (if opt == .min then .min else .none)
    return (b.reachE pre zero fun s => !goal[s]!).map (!·)
  -- Pmax = 1: the greatest set u from which goal is reached using only choices that stay in u
  let mut u : Array Bool := .replicate b.size true
  let mut done := false
  while !done do
    let mut r := goal.mapIdx fun s g => g && u[s]!
    let mut grew := true
    while grew do
      grew := false
      for s in [0 : b.size] do
        if u[s]! && !r[s]! then
          for c in [b.cStart[s]! : b.cStart[s+1]!] do
            let ts := b.succ s c
            if !r[s]! && ts.all (fun (t, _) => u[t]!) && ts.any (fun (t, _) => r[t]!) then
              r := r.set! s true
              grew := true
    done := r == u
    u := r
  return u

/-- An answer per state, and whether the iteration stopped at its limit. -/
structure Values where
  values : FloatArray
  iterations : Nat
  limited : Bool := false

def inf : Float := 1.0 / 0.0

@[inline] private def pick (opt : Opt) (have_ : Bool) (best x : Float) : Float :=
  if !have_ then x else match opt with
    | .min => if x < best then x else best
    | _ => if x > best then x else best

/-- Value iteration (Gauss–Seidel) of `v(s) = opt over allowed choices c of (r s c + Σ p v(t))` on the
states `free` marks, the others fixed at `v0`, until no value changes by more than `eps` relative. -/
def iterate (b : Built σ) (v0 : FloatArray) (free : Array Bool) (allowedChoice : Nat → Nat → Bool)
    (reward : Nat → Nat → Float) (opt : Opt) (eps : Float) (maxIter : Nat) : Values := Id.run do
  -- each choice's reward and whether it is allowed, computed once
  let mut ok : Array Bool := .replicate b.choiceCount false
  let mut rc : FloatArray := FloatArray.mk (.replicate b.choiceCount 0.0)
  for s in [0 : b.size] do
    if free[s]! then
      for c in [b.cStart[s]! : b.cStart[s+1]!] do
        ok := ok.set! c (allowedChoice s c)
        rc := rc.set! c (reward s c)
  let mut v := v0
  let mut n := 0
  let mut limited := true
  while n < maxIter do
    n := n + 1
    let mut delta := 0.0
    for s in [0 : b.size] do
      if free[s]! then
        let mut best := 0.0
        let mut any := false
        for c in [b.cStart[s]! : b.cStart[s+1]!] do
          if ok[c]! then
            let mut x := rc[c]!
            for j in [b.tStart[c]! : b.tStart[c+1]!] do x := x + b.eprob[j]! * v[b.target[j]!]!
            best := pick opt any best x
            any := true
        let old := v[s]!
        let d := (best - old).abs
        let rel := if best.abs > 0 then d / best.abs else d
        if rel > delta then delta := rel
        v := v.set! s best
    if delta ≤ eps then
      limited := false
      break
  return { values := v, iterations := n, limited }

/-- The probability of eventually reaching `goal` (PRISM's P=? [F goal], Pmax, Pmin). -/
def reachProb (b : Built σ) (goal : Array Bool) (opt : Opt := .none) (eps : Float := 1e-10)
    (maxIter : Nat := 1000000) : Values :=
  let pre := b.predecessors
  let no := b.prob0 pre goal opt
  let yes := b.prob1 pre goal opt
  let v0 := FloatArray.mk ((Array.range b.size).map fun s => if yes[s]! then 1.0 else 0.0)
  let free := (Array.range b.size).map fun s => !no[s]! && !yes[s]!
  b.iterate v0 free (fun _ _ => true) (fun _ _ => 0.0) opt eps maxIter

/-- The same model with the states `absorb` marks made absorbing: each keeps one choice, a self-loop of
probability 1 (exit rate 0 for a CTMC). -/
def absorbing (b : Built σ) (absorb : Array Bool) : Built σ := Id.run do
  let mut cStart : Array Nat := #[0]
  let mut cNames : Array (Array (String × Float)) := #[]
  let mut tStart : Array Nat := #[0]
  let mut target : Array Nat := #[]
  let mut prob : FloatArray := .empty
  let mut eprob : FloatArray := .empty
  let mut exit : FloatArray := .empty
  for s in [0 : b.size] do
    if absorb[s]! then
      cNames := cNames.push #[("(absorbed)", 1.0)]
      target := target.push s
      prob := prob.push 1.0
      eprob := eprob.push 1.0
      tStart := tStart.push target.size
      exit := exit.push 0.0
    else
      for c in [b.cStart[s]! : b.cStart[s+1]!] do
        cNames := cNames.push b.cNames[c]!
        for j in [b.tStart[c]! : b.tStart[c+1]!] do
          target := target.push b.target[j]!
          prob := prob.push b.prob[j]!
          eprob := eprob.push b.eprob[j]!
        tStart := tStart.push target.size
      exit := exit.push b.exit[s]!
    cStart := cStart.push cNames.size
  return { b with cStart, cNames, tStart, target, prob, eprob, exit }

/-- The probability of `a U b`: reaching `b` along states where `a` holds (PRISM's P=? [a U b], Pmax, Pmin). -/
def untilProb (b : Built σ) (a goal : Array Bool) (opt : Opt := .none) (eps : Float := 1e-10)
    (maxIter : Nat := 1000000) : Values :=
  (b.absorbing ((Array.range b.size).map fun s => !a[s]! && !goal[s]!)).reachProb goal opt eps maxIter

/-- A choice's expected reward for one step: the state's reward plus each command's action reward weighted
by its share (a DTMC's 1/k). For a CTMC one step is one jump: a state's reward is earned per unit of time and
an action's per firing, so both are taken over the expected sojourn 1/exit: (r + Σ rate·act) / exit. -/
def choiceReward (b : Built σ) (stateRew : σ → Float) (actRew : σ → String → Float) (s c : Nat) : Float :=
  match b.states[s]? with
  | none => 0.0
  | some st =>
  let act := b.cNames[c]!.foldl (fun a (n, w) => a + w * actRew st n) 0.0
  let sr := stateRew st
  if b.kind == .ctmc then (if b.exit[s]! == 0 then 0.0 else (sr + act) / b.exit[s]!) else sr + act

/-- The expected reward accumulated until reaching `goal` (PRISM's R=? [F goal], Rmax, Rmin): infinite
exactly where goal is reached with probability below 1 (under some scheduler for max, every one for min). -/
def expReward (b : Built σ) (goal : Array Bool) (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0)
    (opt : Opt := .none) (eps : Float := 1e-10) (maxIter : Nat := 1000000) : Values :=
  let pre := b.predecessors
  let sure := b.prob1 pre goal (match opt with | .max => .min | .min => .max | .none => .none)
  let v0 := FloatArray.mk ((Array.range b.size).map fun s => if goal[s]! then 0.0 else if sure[s]! then 0.0 else inf)
  let free := (Array.range b.size).map fun s => !goal[s]! && sure[s]!
  let ok := fun s c => (b.succ s c).all fun (t, _) => sure[t]!
  b.iterate v0 free ok (b.choiceReward stateRew actRew) opt eps maxIter

/-- The probability of reaching `goal` within `k` steps (P=? [F<=k goal]). -/
def boundedReach (b : Built σ) (goal : Array Bool) (k : Nat) (opt : Opt := .none) : FloatArray := Id.run do
  let mut v := FloatArray.mk (goal.map fun g => if g then 1.0 else 0.0)
  for _ in [0 : k] do
    let mut w := v
    for s in [0 : b.size] do
      if !goal[s]! then
        let mut best := 0.0
        let mut any := false
        for c in [b.cStart[s]! : b.cStart[s+1]!] do
          let mut x := 0.0
          for j in [b.tStart[c]! : b.tStart[c+1]!] do x := x + b.eprob[j]! * v[b.target[j]!]!
          best := pick opt any best x
          any := true
        w := w.set! s best
    v := w
  return v

/-- The expected reward accumulated within `k` steps (R=? [C<=k]). -/
def cumulativeSteps (b : Built σ) (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0) (k : Nat)
    (opt : Opt := .none) : FloatArray := Id.run do
  let mut v : FloatArray := FloatArray.mk (.replicate b.size 0.0)
  for _ in [0 : k] do
    let mut w := v
    for s in [0 : b.size] do
      let mut best := 0.0
      let mut any := false
      for c in [b.cStart[s]! : b.cStart[s+1]!] do
        let mut x := b.choiceReward stateRew actRew s c
        for j in [b.tStart[c]! : b.tStart[c+1]!] do x := x + b.eprob[j]! * v[b.target[j]!]!
        best := pick opt any best x
        any := true
      w := w.set! s best
    v := w
  return v

/-! ### CTMCs by uniformisation -/

/-- The Poisson weights of mean `lam` from `left` on, truncated where they fall below `1e-30` of the
largest, normalised to sum 1. -/
def poisson (lam : Float) : Nat × Array Float := Id.run do
  if lam ≤ 0 then return (0, #[1.0])
  let m := lam.floor.toUInt64.toNat
  let mut left := m
  let mut w := 1.0
  let mut lefts : Array Float := #[]
  while left > 0 && w > 1e-30 do
    w := w * left.toFloat / lam
    left := left - 1
    lefts := lefts.push w
  let mut ws := lefts.reverse.push 1.0
  let mut k := m
  w := 1.0
  while w > 1e-30 do
    w := w * lam / (k + 1).toFloat
    k := k + 1
    ws := ws.push w
  let total := ws.foldl (· + ·) 0.0
  return (m - lefts.size, ws.map (· / total))

/-- The uniformised chain's step `x ↦ P x`, with rate `q` at least every exit rate, the states `absorb`
marks made absorbing. -/
def uniformStep (b : Built σ) (q : Float) (absorb : Array Bool) (x : FloatArray) : FloatArray := Id.run do
  let mut y := x
  for s in [0 : b.size] do
    if !absorb[s]! then
      let e := b.exit[s]!
      let mut acc := (1.0 - e / q) * x[s]!
      for c in [b.cStart[s]! : b.cStart[s+1]!] do
        for j in [b.tStart[c]! : b.tStart[c+1]!] do
          let t := b.target[j]!
          if t != s then acc := acc + b.prob[j]! / q * x[t]!
      y := y.set! s acc
  return y

def maxExit (b : Built σ) : Float := Id.run do
  let mut q := 0.0
  for s in [0 : b.size] do
    if b.exit[s]! > q then q := b.exit[s]!
  return if q == 0 then 1.0 else q

/-- The probability of reaching `goal` within time `T` (P=? [F<=T goal]). -/
def timeBoundedReach (b : Built σ) (goal : Array Bool) (T : Float) : FloatArray := Id.run do
  let q := b.maxExit * 1.02
  let (left, ws) := poisson (q * T)
  let mut x := FloatArray.mk (goal.map fun g => if g then 1.0 else 0.0)
  let mut acc : FloatArray := FloatArray.mk (.replicate b.size 0.0)
  for k in [0 : left + ws.size] do
    if k ≥ left then
      let w := ws[k - left]!
      for s in [0 : b.size] do acc := acc.set! s (acc[s]! + w * x[s]!)
    x := b.uniformStep q goal x
  return acc

/-- A CTMC state's reward rate: its state reward plus each command's action reward times its rate. -/
def rewardRate (b : Built σ) (stateRew : σ → Float) (actRew : σ → String → Float) (s : Nat) : Float := Id.run do
  let some st := b.states[s]? | return 0.0
  let mut r := stateRew st
  for c in [b.cStart[s]! : b.cStart[s+1]!] do
    for (n, rate) in b.cNames[c]! do r := r + rate * actRew st n
  return r

/-- The expected reward accumulated within time `T` (R=? [C<=T]). -/
def cumulativeTime (b : Built σ) (stateRew : σ → Float) (actRew : σ → String → Float := fun _ _ => 0)
    (T : Float) : FloatArray := Id.run do
  let q := b.maxExit * 1.02
  let (left, ws) := poisson (q * T)
  let none_ : Array Bool := .replicate b.size false
  let mut x := FloatArray.mk ((Array.range b.size).map (b.rewardRate stateRew actRew))
  let mut acc : FloatArray := FloatArray.mk (.replicate b.size 0.0)
  let mut cum := 0.0
  for k in [0 : left + ws.size] do
    if k ≥ left then cum := cum + ws[k - left]!
    let coeff := (1.0 - cum) / q
    for s in [0 : b.size] do acc := acc.set! s (acc[s]! + coeff * x[s]!)
    x := b.uniformStep q none_ x
  -- the weights left of the truncation are below 1e-30 of the largest: count them as unsummed
  return acc

/-- The expected reward at time `T` (R=? [I=T]). -/
def instantaneous (b : Built σ) (stateRew : σ → Float) (T : Float) : FloatArray := Id.run do
  let q := b.maxExit * 1.02
  let (left, ws) := poisson (q * T)
  let none_ : Array Bool := .replicate b.size false
  let mut x := FloatArray.mk (b.states.map stateRew)
  let mut acc : FloatArray := FloatArray.mk (.replicate b.size 0.0)
  for k in [0 : left + ws.size] do
    if k ≥ left then
      let w := ws[k - left]!
      for s in [0 : b.size] do acc := acc.set! s (acc[s]! + w * x[s]!)
    x := b.uniformStep q none_ x
  return acc

/-! ### The long run -/

/-- The bottom strongly connected components: the sets a run never leaves once it enters them. -/
def bsccs (b : Built σ) : Array (Array Nat) := Id.run do
  -- Tarjan's algorithm, iterative
  let n := b.size
  let mut index : Array Nat := .replicate n 0
  let mut low : Array Nat := .replicate n 0
  let mut onStack : Array Bool := .replicate n false
  let mut visited : Array Bool := .replicate n false
  let mut stack : Array Nat := #[]
  let mut counter := 1
  let mut out : Array (Array Nat) := #[]
  let succs := fun s => (Array.range (b.cStart[s+1]! - b.cStart[s]!)).foldl
    (fun acc c => acc ++ (b.succ s (b.cStart[s]! + c)).map (·.1)) #[]
  for root in [0 : n] do
    if visited[root]! then continue
    let mut work : Array (Nat × Array Nat × Nat) := #[(root, succs root, 0)]
    visited := visited.set! root true
    index := index.set! root counter
    low := low.set! root counter
    counter := counter + 1
    stack := stack.push root
    onStack := onStack.set! root true
    while work.size > 0 do
      let (v, ss, i) := work[work.size - 1]!
      if i < ss.size then
        work := work.set! (work.size - 1) (v, ss, i + 1)
        let w := ss[i]!
        if !visited[w]! then
          visited := visited.set! w true
          index := index.set! w counter
          low := low.set! w counter
          counter := counter + 1
          stack := stack.push w
          onStack := onStack.set! w true
          work := work.push (w, succs w, 0)
        else if onStack[w]! then
          low := low.set! v (Nat.min low[v]! index[w]!)
      else
        work := work.pop
        if work.size > 0 then
          let (u, _, _) := work[work.size - 1]!
          low := low.set! u (Nat.min low[u]! low[v]!)
        if low[v]! == index[v]! then
          let mut comp : Array Nat := #[]
          let mut going := true
          while going do
            let w := stack[stack.size - 1]!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.push w
            if w == v then going := false
          let inComp := fun t => comp.contains t
          let bottom := comp.all fun s => (succs s).all inComp
          if bottom then out := out.push comp
  return out

/-- The long-run average of `f` per state (S=? [goal] with `f` its indicator; a steady-state reward with
`f` the reward rate): the stationary distribution of each bottom component, weighted by the probability of
reaching it. Within a component the balance equations π(s)·E(s) = Σ π(t)·R(t,s) (a CTMC's rates and exit
rates; a DTMC's probabilities, with E(s) = 1 - P(s,s)) are solved by Gauss–Seidel, renormalising each sweep,
until no value changes by more than `eps` relative; this converges where power iteration crawls (stiff rates). -/
def longRun (b : Built σ) (f : Nat → Float) (eps : Float := 1e-12) (maxIter : Nat := 1000000) : FloatArray × Bool :=
  Id.run do
  let comps := b.bsccs
  let mut total : FloatArray := FloatArray.mk (.replicate b.size 0.0)
  let mut limited := false
  let mut pos : Array Nat := .replicate b.size 0
  for comp in comps do
    let inC : Array Bool := comp.foldl (fun a s => a.set! s true) (.replicate b.size false)
    for k in [0 : comp.size] do pos := pos.set! comp[k]! k
    -- each member's incoming transitions within the component, and its exit rate
    let mut inc : Array (Array (Nat × Float)) := .replicate comp.size #[]
    let mut ex : FloatArray := FloatArray.mk (.replicate comp.size 0.0)
    for k in [0 : comp.size] do
      let s := comp[k]!
      for c in [b.cStart[s]! : b.cStart[s+1]!] do
        for j in [b.tStart[c]! : b.tStart[c+1]!] do
          let t := b.target[j]!
          let r := if b.kind == .ctmc then b.prob[j]! else b.eprob[j]!
          if t != s && inC[t]! && r > 0 then
            inc := inc.modify pos[t]! (·.push (k, r))
            ex := ex.set! k (ex[k]! + r)
    let mut pi : FloatArray := FloatArray.mk (.replicate comp.size (1.0 / comp.size.toFloat))
    let mut n := 0
    let mut converged := comp.size == 1
    while !converged && n < maxIter do
      n := n + 1
      let mut delta := 0.0
      for k in [0 : comp.size] do
        if ex[k]! > 0 then
          let mut acc := 0.0
          for (from_, r) in inc[k]! do acc := acc + pi[from_]! * r
          pi := pi.set! k (acc / ex[k]!)
      let sum := pi.foldl (· + ·) 0.0
      for k in [0 : comp.size] do pi := pi.set! k (pi[k]! / sum)
      -- the residual: how far one more sweep would move each normalised value
      for k in [0 : comp.size] do
        let mut acc := 0.0
        for (from_, r) in inc[k]! do acc := acc + pi[from_]! * r
        let target := if ex[k]! > 0 then acc / ex[k]! else pi[k]!
        let rel := if pi[k]! > 0 then (target - pi[k]!).abs / pi[k]! else target.abs
        if rel > delta then delta := rel
      converged := delta ≤ eps
    if !converged then limited := true
    let value := (Array.range comp.size).foldl (fun a k => a + pi[k]! * f comp[k]!) 0.0
    let reach := (b.reachProb inC).values
    for s in [0 : b.size] do total := total.set! s (total[s]! + reach[s]! * value)
  return (total, limited)

/-- The value at the first initial state, as PRISM reports for a model with one. -/
def atInit (b : Built σ) (v : FloatArray) : Float := v[b.initial[0]!]!

/-- The states a predicate marks. -/
def mark (b : Built σ) (p : σ → Bool) : Array Bool := b.states.map p

end Built

/-- Whether `x` agrees with a reference value `ref` within relative error `rel` (both infinite, or both
not a number, agree). -/
def close (x ref : Float) (rel : Float := 1e-6) : Bool :=
  if ref.isInf || x.isInf then x == ref
  else if ref.isNaN || x.isNaN then ref.isNaN && x.isNaN
  else if ref == 0 then x.abs ≤ rel
  else (x - ref).abs ≤ rel * ref.abs

end LeanFM.Probabilistic
