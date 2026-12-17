import PrismExamples.Model

/-! Transliterated from models/dtmcs/leader_sync of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; Itai and Rodeh's synchronous leader election, Information and Computation 1990).
Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/dtmc/leader_sync, computed exactly by Storm.

N processes in a ring elect a leader. In a round every process picks a value in 0..K-1 at random (`pick`), then
the values are passed round the ring N-1 times (`read`), each process noting whether its value is unique; if
one is, it is elected (`done`), otherwise all pick again (`retry`). The suite generates one file
`leader_syncN_K.pm` per N and K from a template; here N and K are parameters of `chain`.

How it is written in Lean. A state holds every variable: the counter's `c` and each process's `s`, `u`, `v`,
`p`, held in arrays indexed 0..N-1 (process i+1 of the PRISM file). A module is a list of `Cmd`s (action label,
guard, updates reading the old state and writing the new one); PRISM's renamed copies `process2 = process1
[...]` are one function `process i` of the process's index, its neighbour `(i+1) % N`. `step` composes the
modules as PRISM does: every command of a label shared by all modules (`read`, `done`, `retry`, `loop`, and
`pick`, which the counter does not use) moves together, the outcomes multiplying (`product`). The reward
structure `num_rounds`, `[pick] true : 1`, is an action reward on `pick`; the label `elected` is a predicate. -/

namespace PrismExamples.LeaderSync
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

/-- The counter's c (1..N-1) and, per process, s (0 choose, 1 read, 2 decide, 3 finished), u (its value is
unique so far), v (the value it passes on) and p (its random choice). -/
structure St where
  c : Nat
  s : Array Nat
  u : Array Bool
  v : Array Nat
  p : Array Nat
  deriving DecidableEq

def key (x : St) : String :=
  s!"{x.c}|{x.s}|{x.u}|{x.v}|{x.p}"

/-- `u1|u2|...|uN`. -/
def someUnique (x : St) : Bool := x.u.any id

def counter (W : Type) [Weight W] (N : Nat) : List (Cmd W St) :=
  [cmd "read" (·.c < N - 1) fun o n => { n with c := o.c + 1 },
   cmd "read" (·.c == N - 1) fun o n => { n with c := o.c },
   cmd "done" someUnique fun o n => { n with c := o.c },
   cmd "retry" (!someUnique ·) fun _ n => { n with c := 1 },
   cmd "loop" (·.s[0]! == 3) fun o n => { n with c := o.c }]

/-- Process i (0-based), reading process (i+1) % N; `set` writes its four variables. -/
def process (W : Type) [Weight W] (N K i : Nat) : List (Cmd W St) :=
  let j := (i + 1) % N
  let set (n : St) (s : Nat) (u : Bool) (v p : Nat) : St :=
    { n with s := n.s.set! i s, u := n.u.set! i u, v := n.v.set! i v, p := n.p.set! i p }
  [{ act := "pick", guard := (·.s[i]! == 0),
     upd := fun _ => (List.range K).map fun x => (1.0 / Weight.ofNat K, fun n => set n 1 true x x) },
   cmd "read" (fun x => x.s[i]! == 1 && x.u[i]! && x.c < N - 1) fun o n =>
     set n 1 (o.p[i]! != o.v[j]!) o.v[j]! o.p[i]!,
   cmd "read" (fun x => x.s[i]! == 1 && !x.u[i]! && x.c < N - 1) fun o n => set n 1 false o.v[j]! 0,
   cmd "read" (fun x => x.s[i]! == 1 && x.u[i]! && x.c == N - 1) fun o n => set n 2 (o.p[i]! != o.v[j]!) 0 0,
   cmd "read" (fun x => x.s[i]! == 1 && !x.u[i]! && x.c == N - 1) fun o n => set n 2 false 0 o.p[i]!,
   cmd "done" (·.s[i]! == 2) fun _ n => set n 3 false 0 0,
   cmd "retry" (·.s[i]! == 2) fun _ n => set n 0 false 0 0,
   cmd "loop" (·.s[i]! == 3) fun o n => set n 3 o.u[i]! o.v[i]! o.p[i]!]

/-- Written over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/LeaderSync.lean proves. -/
def chainOf (W : Type) [Weight W] (N K : Nat) : ChainOf W St where
  init := [{ c := 1, s := .replicate N 0, u := .replicate N false, v := .replicate N 0, p := .replicate N 0 }]
  choices := step (counter W N :: (List.range N).map (process W N K))
  key := key

abbrev chain (N K : Nat) : Chain St := chainOf Float N K

/-- label "elected" = s1=3 & ... & sN=3 -/
def elected (x : St) : Bool := x.s.all (· == 3)

def props (time : Float) : List (Property St) :=
  [{ name := "eventually_elected", prism := "P>=1 [ F \"elected\" ] (its probability; QVBS: true)",
     eval := P elected, reference := some 1.0, source := "QVBS leader_sync, Storm (exact)" },
   { name := "time", prism := "R{\"num_rounds\"}=? [ F \"elected\" ]",
     eval := R elected (fun _ => 0) (fun _ a => if a == "pick" then 1 else 0), reference := some time,
     source := "QVBS leader_sync, Storm (exact)" }]

def model (N K states transitions : Nat) (time : Float) : Model :=
  Model.ofChain "dtmcs/leader_sync" s!"leader_sync{N}_{K}.pm" (chain N K) (props time) (some states)
    (some transitions)

/-- The models the suite's `models` lists (N 3 to 5, K 2 to 4; it comments out K 5, 6, 8 and N=6), with
PRISM's counts. -/
def models : List Model :=
  [model 3 2 26 33 1.3333333333333333,
   model 3 3 69 95 1.125,
   model 3 4 147 210 1.0666666666666667,
   model 4 2 61 76 2,
   model 4 3 274 354 1.35,
   model 4 4 812 1067 1.1851851851851851,
   model 5 2 141 172 3.2,
   model 5 3 1050 1292 1.35,
   model 5 4 4244 5267 1.1377777777777778]

end PrismExamples.LeaderSync
