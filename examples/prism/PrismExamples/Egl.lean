import PrismExamples.Model

/-! Transliterated from models/dtmcs/egl of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the PRISM
benchmark suite; Even, Goldreich and Lempel's randomised contract signing protocol, CACM 1985, modelled by Norman
and Shmatikov, 2006). Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/dtmc/egl, computed exactly by Storm.

Parties A and B exchange N pairs of secrets of L bits each: first by oblivious transfer (each learns one secret of
each pair, either with probability 1/2), then bit by bit, A first. A party "knows a pair" once it knows both
secrets of some pair. `unfairA` is the probability that B knows a pair while A does not; `messagesA` the expected
number of messages from B that A still needs once B knows a pair (and the same with A and B swapped).

How it is written in Lean. A state holds every variable: the counter's b, n, phase and party, and the forty
counters of each party, `bA` (party A's b0..b39, the bits of B's secrets A knows) and `aB` (party B's a0..a39),
kept as arrays of 40 whatever N is, as the PRISM file declares them. A module is a list of `Cmd`s (action label,
guard, updates reading the old state and writing the new one); `partyB = partyA[b0=a0, .., receiveA=receiveB]`
is the same function `party` applied to the other array and label. `step` composes the modules as PRISM does:
`receiveA` moves the counter and party A together, `receiveB` the counter and party B, the outcomes multiplying
(`product`); the counter's unlabelled loop at phase 4 moves alone. The formulas kA and kB and the labels
"knowA" and "knowB" are predicates; each reward structure is an action reward on `receiveA`, its guard read in
the state the action is taken from, as PRISM reads a transition reward's guard. -/

namespace PrismExamples.Egl
open LeanFM.Probabilistic

/-- A PRISM command: its action ("" for none), guard, and updates, each outcome a probability and a function
reading the old state and writing into the new one. -/
structure Cmd (W σ : Type) where
  act : String := ""
  guard : σ → Bool
  upd : σ → List (W × (σ → σ))

/-- A command with a single outcome: `f old new`. -/
def cmd {W σ : Type} [Weight W] (act : String) (guard : σ → Bool) (f : σ → σ → σ) : Cmd W σ :=
  { act, guard, upd := fun o => [(1.0, f o)] }

/-- Every way of taking one element from each list. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cartesian rest).map (x :: ·)

/-- The parallel composition of modules (each a list of commands), as PRISM composes them. -/
def step {W σ : Type} [Weight W] (mods : List (List (Cmd W σ))) : σ → List (String × List (W × σ)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  fun s =>
    let alone := mods.flatMap fun m => (m.filter fun c => c.act == "" && c.guard s).map fun c =>
      ("", (c.upd s).map fun (p, f) => (p, f s))
    let synced := acts.flatMap fun a =>
      let parts := (mods.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard s
      (cartesian parts).map fun cs =>
        (a, (product (cs.map (·.upd s))).map fun (p, fs) => (p, fs.foldl (fun t f => f t) s))
    alone ++ synced

structure St where
  b : Nat := 1
  n : Nat := 0
  phase : Nat := 1
  party : Nat := 1
  /-- party A's b0 .. b39 -/
  bA : Array Nat := .replicate 40 0
  /-- party B's a0 .. a39 -/
  aB : Array Nat := .replicate 40 0

def key (x : St) : String := s!"{x.b},{x.n},{x.phase},{x.party}|{x.bA}|{x.aB}"

def counter (W : Type) [Weight W] (N L : Nat) : List (Cmd W St) :=
  let mid := fun (x : St) => 2 ≤ x.phase && x.phase ≤ 3
  [cmd "receiveB" (fun x => x.phase == 1 && x.party == 1) fun _ n => { n with party := 2 },
   cmd "receiveA" (fun x => x.phase == 1 && x.party == 2 && x.n < N - 1) fun o n => { n with party := 1, n := o.n + 1 },
   cmd "receiveA" (fun x => x.phase == 1 && x.party == 2 && x.n == N - 1) fun _ n =>
     { n with party := 1, phase := 2, n := 0 },
   cmd "receiveB" (fun x => mid x && x.party == 1 && x.n == 0) fun _ n => { n with party := 2 },
   cmd "receiveA" (fun x => mid x && x.party == 2 && x.n < N - 1) fun o n => { n with n := o.n + 1 },
   cmd "receiveA" (fun x => mid x && x.party == 2 && x.n == N - 1) fun _ n => { n with party := 1, n := 1 },
   cmd "receiveB" (fun x => mid x && x.party == 1 && x.n < N - 1 && x.n > 0) fun o n => { n with n := o.n + 1 },
   cmd "receiveB" (fun x => mid x && x.party == 1 && x.n == N - 1 && x.b < L) fun o n =>
     { n with party := 1, n := 0, b := o.b + 1 },
   cmd "receiveB" (fun x => x.phase == 2 && x.party == 1 && x.n == N - 1 && x.b == L) fun _ n =>
     { n with phase := 3, party := 1, n := 0, b := 1 },
   cmd "receiveB" (fun x => x.phase == 3 && x.party == 1 && x.n == N - 1 && x.b == L) fun _ n => { n with phase := 4 },
   cmd "" (·.phase == 4) fun _ n => { n with phase := 4 }]

/-- Party A (`get`, `set` its array, action receiveA) or, renamed, party B (its array, receiveB): commands for
n = 0..19, as the PRISM file writes them. -/
def party (W : Type) [Weight W] (L : Nat) (act : String) (get : St → Array Nat) (set : St → Array Nat → St) :
    List (Cmd W St) :=
  (List.range 20).flatMap fun i =>
    [{ act, guard := fun x => x.phase == 1 && x.n == i,
       upd := fun _ => [(0.5, fun n => set n ((get n).set! i L)), (0.5, fun n => set n ((get n).set! (20 + i) L))] },
     cmd act (fun x => x.phase == 2 && x.n == i) fun o n => set n ((get n).set! i (min ((get o)[i]! + 1) L)),
     cmd act (fun x => x.phase == 3 && x.n == i) fun o n =>
       set n ((get n).set! (20 + i) (min ((get o)[20 + i]! + 1) L))]

/-- Written over any weight type: `chain` (floats) is checked, and its `Rat` instance is what Proofs/Egl.lean
proves. -/
def chainOf (W : Type) [Weight W] (N L : Nat) : ChainOf W St where
  init := [{}]
  choices := step [counter W N L, party W L "receiveA" (·.bA) (fun n v => { n with bA := v }),
                   party W L "receiveB" (·.aB) (fun n v => { n with aB := v })]
  key := key

abbrev chain (N L : Nat) : Chain St := chainOf Float N L

/-- Some pair i, i+20 of the array is fully known. -/
def knows (L : Nat) (v : Array Nat) : Bool := (List.range 20).any fun i => v[i]! == L && v[20 + i]! == L

/-- formula kB (B knows a pair: party B's counters a) and kA (party A's counters b). -/
def kB (L : Nat) (x : St) : Bool := knows L x.aB
def kA (L : Nat) (x : St) : Bool := knows L x.bA

def props (L : Nat) (mA mB uA uB : Option Float) : List (Property St) :=
  [{ name := "messagesA", prism := "R{\"messages_A_needs\"}=? [ F phase=4 ]",
     eval := R (·.phase == 4) (fun _ => 0) (fun x a => if a == "receiveA" && kB L x && !kA L x then 1 else 0),
     reference := mA, source := "QVBS egl, Storm (exact)" },
   { name := "messagesB", prism := "R{\"messages_B_needs\"}=? [ F phase=4 ]",
     eval := R (·.phase == 4) (fun _ => 0) (fun x a => if a == "receiveA" && kA L x && !kB L x then 1 else 0),
     reference := mB, source := "QVBS egl, Storm (exact)" },
   { name := "unfairA", prism := "P=? [ F !\"knowA\" & \"knowB\" ]", eval := P fun x => !kA L x && kB L x,
     reference := uA, source := "QVBS egl, Storm (exact)" },
   { name := "unfairB", prism := "P=? [ F !\"knowB\" & \"knowA\" ]", eval := P fun x => !kB L x && kA L x,
     reference := uB, source := "QVBS egl, Storm (exact)" }]

def model (N L states transitions : Nat) (mA mB uA uB : Option Float) (slow := false) : Model :=
  Model.ofChain "dtmcs/egl" "egl.pm" (chain N L) (props L mA mB uA uB) (some states) (some transitions)
    (params := s!"N={N},L={L}") (slow := slow)
    (note := if states > 5000000 then "beyond an explicit-state build; stopped at 100,000 states" else "")
    (limit := if states > 5000000 then 100000 else 5000000)

/-- The suite's sixteen models, N 5 to 20 and L 2 to 8, with PRISM's counts; QVBS gives values for N=5, and
for N=10 with L 2 and 8 (messagesB and unfairA only, from Storm's decision-diagram engine). From N=10 on the
models are far beyond an explicit-state build (66 million states and up). -/
def models : List Model :=
  [model 5 2 33790 34813 (some 1.1513671875) (some 1.6826171875) (some 0.515625) (some 0.484375),
   model 5 4 74750 75773 (some 1.4541015625) (some 1.9853515625) (some 0.515625) (some 0.484375),
   model 5 6 115710 116733 (some 1.7568359375) (some 2.2880859375) (some 0.515625) (some 0.484375) (slow := true),
   model 5 8 156670 157693 (some 2.0595703125) (some 2.5908203125) (some 0.515625) (some 0.484375) (slow := true),
   model 10 2 66060286 67108861 none (some 4.010732650756836) (some 0.50048828125) none (slow := true),
   model 10 4 149946366 150994941 none none none none (slow := true),
   model 10 6 233832446 234881021 none none none none (slow := true),
   model 10 8 317718526 318767101 none (some 4.069269180297852) (some 0.50048828125) none (slow := true),
   model 15 2 99857989630 100931731453 none none none none (slow := true),
   model 15 4 228707008510 229780750333 none none none none (slow := true),
   model 15 6 357556027390 358629769213 none none none none (slow := true),
   model 15 8 486405046270 487478788093 none none none none (slow := true),
   model 20 2 135239930216446 136339441844221 none none none none (slow := true),
   model 20 4 311161790660606 312261302288381 none none none none (slow := true),
   model 20 6 487083651104766 488183162732541 none none none none (slow := true),
   model 20 8 663005511548926 664105023176701 none none none none (slow := true)]

end PrismExamples.Egl
