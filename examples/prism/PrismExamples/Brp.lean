import PrismExamples.Model

/-! Transliterated from models/dtmcs/brp of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the PRISM
benchmark suite; the bounded retransmission protocol of D'Argenio, Jeannet, Jensen and Larsen, PAPM-PROBMIV
2001). Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/dtmc/brp, computed exactly by Storm.

A sender transfers a file of N chunks over two lossy channels, retrying each chunk at most MAX times. Five
PRISM modules: `sender`, `receiver`, `checker` (one bit T, set when a file starts), and the channels `channelK`
(chunks, lost with probability 0.02) and `channelL` (acknowledgements, lost with probability 0.01).

How it is written in Lean. A state is one structure holding every variable of every module (`key` prints them
all). A module is a list of `Cmd`s, each a PRISM command: its action label ("" for an unlabelled one), its guard,
and its updates, a distribution whose outcomes read the old state `o` and write the module's own variables into
the new one. `step` composes the modules as PRISM does: an unlabelled command moves its module alone; for each
label, every module whose commands use it must take one enabled command with it (a module with none enabled
blocks it), and the outcomes multiply (`product`). Several enabled transitions are returned as separate
choices, which `build` takes with equal probability, as PRISM does for a DTMC; a state with none gets a
self-loop. The properties are reachability probabilities, `P` over the target's predicate. -/

namespace PrismExamples.Brp
open LeanFM.Probabilistic

/-- A PRISM command: its action ("" for none), guard, and updates, each outcome a probability and a function
reading the old state and writing into the new one. -/
structure Cmd (W σ : Type) where
  act : String := ""
  guard : σ → Bool
  upd : σ → List (W × (σ → σ))

/-- A command with a single outcome: `f old new`. -/
def cmd {W σ : Type} [Weight W] (act : String) (guard : σ → Bool) (f : σ → σ → σ) : Cmd W σ :=
  { act, guard, upd := fun o => [(1, f o)] }

/-- Every way of taking one element from each list. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cartesian rest).map (x :: ·)

/-- The parallel composition of modules (each a list of commands), as PRISM composes them. Which commands
take part in each action is worked out once, before any state; a state only tests their guards. -/
def step {W σ : Type} [Weight W] (mods : List (List (Cmd W σ))) : σ → List (String × List (W × σ)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  let lone := mods.flatMap fun m => m.filter (·.act == "")
  let byAct := acts.map fun a => (a, (mods.filter fun m => m.any (·.act == a)).map fun m =>
    m.filter (·.act == a))
  fun s =>
    let alone := (lone.filter (·.guard s)).map fun c => ("", (c.upd s).map fun (p, f) => (p, f s))
    let synced := byAct.flatMap fun (name, parts) =>
      (cartesian (parts.map fun m => m.filter (·.guard s))).map fun cs =>
        (name, (product (cs.map (·.upd s))).map fun (p, fs) => (p, fs.foldl (fun t f => f t) s))
    alone ++ synced

/-- Every variable: the sender's (s, srep, nrtr, i, bs, s_ab, fs, ls), the receiver's (r, rrep, fr, lr, br,
r_ab, recv), the checker's T and the channels' k and l, each at its initial value (its range's least). -/
structure St where
  s : Nat := 0
  srep : Nat := 0
  nrtr : Nat := 0
  i : Nat := 0
  bs : Bool := false
  s_ab : Bool := false
  fs : Bool := false
  ls : Bool := false
  r : Nat := 0
  rrep : Nat := 0
  fr : Bool := false
  lr : Bool := false
  br : Bool := false
  r_ab : Bool := false
  recv : Bool := false
  T : Bool := false
  k : Nat := 0
  l : Nat := 0
  deriving DecidableEq

def key (x : St) : String :=
  s!"{x.s},{x.srep},{x.nrtr},{x.i},{x.bs},{x.s_ab},{x.fs},{x.ls}|{x.r},{x.rrep},{x.fr},{x.lr},{x.br},{x.r_ab},{x.recv}|{x.T}|{x.k},{x.l}"

def sender (W : Type) [Weight W] (N MAX : Nat) : List (Cmd W St) :=
  [cmd "NewFile" (·.s == 0) fun _ n => { n with s := 1, i := 1, srep := 0 },
   cmd "aF" (·.s == 1) fun o n => { n with s := 2, fs := o.i == 1, ls := o.i == N, bs := o.s_ab, nrtr := 0 },
   cmd "aB" (·.s == 2) fun o n => { n with s := 4, s_ab := !o.s_ab },
   cmd "TO_Msg" (·.s == 2) fun _ n => { n with s := 3 },
   cmd "TO_Ack" (·.s == 2) fun _ n => { n with s := 3 },
   cmd "aF" (fun x => x.s == 3 && x.nrtr < MAX) fun o n =>
     { n with s := 2, fs := o.i == 1, ls := o.i == N, bs := o.s_ab, nrtr := o.nrtr + 1 },
   cmd "" (fun x => x.s == 3 && x.nrtr == MAX && x.i < N) fun _ n => { n with s := 5, srep := 1 },
   cmd "" (fun x => x.s == 3 && x.nrtr == MAX && x.i == N) fun _ n => { n with s := 5, srep := 2 },
   cmd "" (fun x => x.s == 4 && x.i < N) fun o n => { n with s := 1, i := o.i + 1 },
   cmd "" (fun x => x.s == 4 && x.i == N) fun _ n => { n with s := 0, srep := 3 },
   cmd "SyncWait" (·.s == 5) fun _ n => { n with s := 6 },
   cmd "SyncWait" (·.s == 6) fun _ n => { n with s := 0, s_ab := false }]

def receiver (W : Type) [Weight W] : List (Cmd W St) :=
  [cmd "SyncWait" (·.r == 0) fun _ n => { n with r := 0 },
   cmd "aG" (·.r == 0) fun o n => { n with r := 1, fr := o.fs, lr := o.ls, br := o.bs, recv := o.T },
   cmd "" (·.r == 1) fun o n => { n with r := 2, r_ab := o.br },
   cmd "" (fun x => x.r == 2 && x.r_ab == x.br && x.fr && !x.lr) fun _ n => { n with r := 3, rrep := 1 },
   cmd "" (fun x => x.r == 2 && x.r_ab == x.br && !x.fr && !x.lr) fun _ n => { n with r := 3, rrep := 2 },
   cmd "" (fun x => x.r == 2 && x.r_ab == x.br && !x.fr && x.lr) fun _ n => { n with r := 3, rrep := 3 },
   cmd "aA" (fun x => x.r == 2 && x.r_ab != x.br) fun _ n => { n with r := 4 },
   cmd "aA" (·.r == 3) fun o n => { n with r := 4, r_ab := !o.r_ab },
   cmd "aG" (·.r == 4) fun o n => { n with r := 2, fr := o.fs, lr := o.ls, br := o.bs, recv := o.T },
   cmd "SyncWait" (fun x => x.r == 4 && x.ls) fun _ n => { n with r := 5 },
   cmd "SyncWait" (fun x => x.r == 4 && !x.ls) fun _ n => { n with r := 5, rrep := 4 },
   cmd "SyncWait" (·.r == 5) fun _ n => { n with r := 0, rrep := 0 }]

def checker (W : Type) [Weight W] : List (Cmd W St) :=
  [cmd "NewFile" (!·.T) fun _ n => { n with T := true }]

def channelK (W : Type) [Weight W] : List (Cmd W St) :=
  [{ act := "aF", guard := (·.k == 0), upd := fun _ => [(0.98, fun n => { n with k := 1 }), (0.02, fun n => { n with k := 2 })] },
   cmd "aG" (·.k == 1) fun _ n => { n with k := 0 },
   cmd "TO_Msg" (·.k == 2) fun _ n => { n with k := 0 }]

def channelL (W : Type) [Weight W] : List (Cmd W St) :=
  [{ act := "aA", guard := (·.l == 0), upd := fun _ => [(0.99, fun n => { n with l := 1 }), (0.01, fun n => { n with l := 2 })] },
   cmd "aB" (·.l == 1) fun _ n => { n with l := 0 },
   cmd "TO_Ack" (·.l == 2) fun _ n => { n with l := 0 }]

/-- The composed modules over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Brp.lean proves. -/
def chainOf (W : Type) [Weight W] (N MAX : Nat) : ChainOf W St where
  init := [{}]
  choices := step [sender W N MAX, receiver W, checker W, channelK W, channelL W]
  key := key

abbrev chain (N MAX : Nat) : Chain St := chainOf Float N MAX

def props (p1 p2 p4 : Float) : List (Property St) :=
  [{ name := "p1", prism := "P=? [ F s=5 ]", eval := P (·.s == 5), reference := some p1,
     source := "QVBS brp, Storm (exact)" },
   { name := "p2", prism := "P=? [ F s=5 & srep=2 ]", eval := P (fun x => x.s == 5 && x.srep == 2),
     reference := some p2, source := "QVBS brp, Storm (exact)" },
   { name := "p4", prism := "P=? [ F !(srep=0) & !recv ]", eval := P (fun x => x.srep != 0 && !x.recv),
     reference := some p4, source := "QVBS brp, Storm (exact)" }]

def model (N MAX states transitions : Nat) (p1 p2 p4 : Float) : Model :=
  Model.ofChain "dtmcs/brp" "brp.pm" (chain N MAX) (props p1 p2 p4) (some states) (some transitions)
    (params := s!"N={N},MAX={MAX}")

/-- The suite's twelve models, N chunks 16, 32, 64 and MAX retransmissions 2 to 5, with PRISM's counts. -/
def models : List Model :=
  [model 16 2 677 867 0.0004233334437734179 2.6453089120221642e-05 8e-06,
   model 16 3 886 1155 1.2617766036232592e-05 7.886057129462396e-07 1.6e-07,
   model 16 4 1095 1443 3.7601158556077993e-07 2.3500719955417946e-08 3.2e-09,
   model 16 5 1304 1731 1.1205147165825366e-08 7.003216941857068e-10 6.4e-11,
   model 32 2 1349 1731 0.0008464876763422187 2.6441890642905933e-05 8e-06,
   model 32 3 1766 2307 2.5235372864445436e-05 7.885957625038588e-07 1.6e-07,
   model 32 4 2183 2883 7.520230297368474e-07 2.3500711118874973e-08 3.2e-09,
   model 32 5 2600 3459 2.241029420609541e-08 7.003216863384991e-10 6.4e-11,
   model 64 2 2693 3459 0.0016922588112982383 2.6419507908337525e-05 8e-06,
   model 64 3 3526 4611 5.047010890484727e-05 7.885758619957526e-07 1.6e-07,
   model 64 4 4359 5763 1.5040454939350575e-06 2.3500693445798997e-08 3.2e-09,
   model 64 5 5192 6915 4.482058790996953e-08 7.003216706440841e-10 6.4e-11]

end PrismExamples.Brp
