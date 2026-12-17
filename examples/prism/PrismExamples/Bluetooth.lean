import PrismExamples.Model

/-! Transliterated from models/dtmcs/bluetooth of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; Bluetooth device discovery, Duflot, Kwiatkowska, Norman and Parker, STTT 2006). QVBS
(qcomp.org, CC-BY 4.0, benchmarks/dtmc/bluetooth) gives the value 8229 for `time` with mrec=1 (Storm, decision
diagrams with bisimulation), on 3,411,945,339 states.

One device in inquiry (the sender, hopping over two trains of 16 frequencies) and one in inquiry scan (the
receiver, changing frequency every 1.28 s and waiting a random back-off of up to 127 slots after replying).
`time` is the expected time (in slots) until the sender has received mrec replies, the most over the initial
states.

The suite's `models` comments out both instances (mrec=1 and mrec=2), so there are no PRISM counts, and they
cannot be built explicitly: the initial states alone (`init ... endinit` leaves the sender's clock, frequency,
train and repetition free) number 536,870,912, and the reachable ones over 3.4 billion. So `models` is empty and
the family is listed in `skipped`; the chain is here as the how-to (and evaluating `chain` at all builds its
initial list, which no machine holds).

How it is written in Lean. A state holds every variable of the four modules (`receiver1`, `frequency1`,
`sender_frequency`, `replies`). A module is a list of `Cmd`s (action label, guard, updates reading the old state
and writing the new one), and `step` composes them as PRISM does: `time` moves all four together, `reply` the
receiver, its frequency and the reply counter, the outcomes multiplying (`product`); unlabelled commands move
their module alone. The formulas `swap`, `swap2`, `sleep`, `hear` and `success` are Lean functions of the state,
`(a)?b:c` an `if`. The `init` block is a predicate over every valuation, enumerated in `init`. The reward
structure "time", `[time] receiver=0 & y1=1 : 2048; [time] receiver>0 : 1`, is an action reward on `time`. -/

namespace PrismExamples.Bluetooth
open LeanFM.Probabilistic

/-- A PRISM command: its action ("" for none), guard, and updates, each outcome a probability and a function
reading the old state and writing into the new one. -/
structure Cmd (σ : Type) where
  act : String := ""
  guard : σ → Bool
  upd : σ → List (Float × (σ → σ))

/-- A command with a single outcome: `f old new`. -/
def cmd {σ : Type} (act : String) (guard : σ → Bool) (f : σ → σ → σ) : Cmd σ :=
  { act, guard, upd := fun o => [(1.0, f o)] }

/-- Every way of taking one element from each list. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (cartesian rest).map (x :: ·)

/-- The parallel composition of modules (each a list of commands), as PRISM composes them. -/
def step {σ : Type} (mods : List (List (Cmd σ))) : σ → List (String × List (Float × σ)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  fun s =>
    let alone := mods.flatMap fun m => (m.filter fun c => c.act == "" && c.guard s).map fun c =>
      ("", (c.upd s).map fun (p, f) => (p, f s))
    let synced := acts.flatMap fun a =>
      let parts := (mods.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard s
      (cartesian parts).map fun cs =>
        (a, (product (cs.map (·.upd s))).map fun (p, fs) => (p, fs.foldl (fun t f => f t) s))
    alone ++ synced

def phase : Nat := 4096
def maxr : Nat := 127
def mrep : Nat := 128

structure St where
  y1 : Nat
  receiver : Nat
  freq1 : Nat
  train1 : Nat
  z1 : Nat
  f1 : Nat
  t1 : Nat
  send : Nat
  freq : Nat
  train : Nat
  c : Nat
  rep : Nat
  /-- replies received, PRISM's `rec` (a structure field cannot be named rec in Lean) -/
  nrec : Nat

def key (x : St) : String :=
  s!"{x.y1},{x.receiver},{x.freq1},{x.train1}|{x.z1},{x.f1},{x.t1}|{x.send},{x.freq},{x.train},{x.c},{x.rep}|{x.nrec}"

/-- The receiver swaps trains at the end of a sequence only when c is even. -/
def swap (x : St) : Bool := x.c % 2 == 0
/-- The receiver swaps trains when changing frequency set (when it sleeps). -/
def swap2 (x : St) : Bool :=
  (x.c % 2 == 0 && x.c ≤ 14 && x.freq == x.c + 1) || (x.c == 16 && x.freq == 1) ||
  (x.c % 2 == 1 && x.freq != x.c + 1)
/-- The receiver's next time step is the whole of a scan and sleep. -/
def sleep (x : St) : Bool := x.receiver == 0 && x.y1 == 1
/-- The receiver hears something. -/
def hear (x : St) : Bool := x.freq1 == x.freq && x.train1 == x.train && x.send == 1

/-- The receiver will hear something if it starts scanning now. -/
def success (x : St) : Bool :=
  let A := if x.freq ≤ x.c then x.train else 1 - x.train
  let B := if x.freq ≤ x.c then 1 - x.train else x.train
  let F := if x.f1 == 1 then 1 - x.train else x.train
  let near := (x.f1 == 1 && x.freq ≥ 15) || (x.f1 == 2 && x.freq == 16)
  let here := (x.t1 == A && x.f1 ≤ x.c) || (x.t1 == B && x.f1 > x.c)
  let nextS := (x.t1 == A && x.f1 ≤ x.c + 1) || (x.t1 == B && x.f1 > x.c + 1)
  let nextN := (x.t1 == B && x.f1 ≤ x.c + 1) || (x.t1 == A && x.f1 > x.c + 1)
  (x.rep < mrep && here)
  || (x.rep == mrep && ((x.send == 1 && x.freq ≤ x.f1) || (x.send > 1 && x.freq < x.f1)) && here)
  || (x.rep == mrep - 1 && x.c < 16 && swap x && nextS && near)
  || (x.rep == mrep - 1 && x.c < 16 && !swap x && nextN && near)
  || (x.rep == mrep - 1 && x.c == 16 && x.t1 == F && near)
  || (x.rep == mrep && x.c < 16 && swap x && nextS && x.f1 ≤ x.freq + 2)
  || (x.rep == mrep && x.c < 16 && !swap x && nextN && x.f1 ≤ x.freq + 2)
  || (x.rep == mrep && x.c == 16 && x.t1 == F && x.f1 ≤ x.freq + 2)

def receiver1 : List (Cmd St) :=
  [cmd "time" (fun x => x.receiver == 0 && x.y1 == 1) fun o n => { n with y1 := o.y1 - 1 },
   cmd "" (fun x => x.receiver == 0 && x.y1 == 0 && success x) fun o n =>
     { n with receiver := 1, freq1 := o.f1, train1 := o.t1 },
   cmd "" (fun x => x.receiver == 0 && x.y1 == 0 && !success x) fun _ n => { n with receiver := 0, y1 := 1 },
   cmd "time" (fun x => x.receiver == 1 && !hear x) fun o n => { n with y1 := o.y1 },
   cmd "" (fun x => x.receiver == 1 && hear x) fun _ n => { n with receiver := 2, y1 := 2, freq1 := 0, train1 := 0 },
   cmd "time" (fun x => x.receiver == 2 && x.y1 > 0) fun o n => { n with y1 := o.y1 - 1 },
   { act := "reply", guard := fun x => x.receiver == 2 && x.y1 == 0,
     upd := fun _ => (List.range (maxr + 1)).map fun d =>
       (1.0 / (maxr + 1).toFloat, fun n => { n with receiver := 3, y1 := 2 * d }) },
   cmd "time" (fun x => x.receiver == 3 && x.y1 > 0) fun o n => { n with y1 := o.y1 - 1 },
   cmd "" (fun x => x.receiver == 3 && x.y1 == 0 && success x) fun o n =>
     { n with receiver := 1, freq1 := o.f1, train1 := o.t1 },
   cmd "" (fun x => x.receiver == 3 && x.y1 == 0 && !success x) fun _ n => { n with receiver := 0, y1 := 1 }]

def frequency1 : List (Cmd St) :=
  [cmd "time" (fun x => !sleep x && x.z1 < phase) fun o n => { n with z1 := o.z1 + 1 },
   cmd "time" (fun x => !sleep x && x.z1 == phase && x.f1 < 16) fun o n => { n with z1 := 1, f1 := o.f1 + 1 },
   cmd "time" (fun x => !sleep x && x.z1 == phase && x.f1 == 16) fun o n => { n with z1 := 1, f1 := 1, t1 := 1 - o.t1 },
   cmd "time" (fun x => sleep x && x.z1 ≤ 2048) fun o n => { n with z1 := o.z1 + 2048 },
   cmd "time" (fun x => sleep x && x.z1 > 2048 && x.f1 < 16) fun o n => { n with z1 := o.z1 - 2048, f1 := o.f1 + 1 },
   cmd "time" (fun x => sleep x && x.z1 > 2048 && x.f1 == 16) fun o n =>
     { n with z1 := o.z1 - 2048, f1 := 1, t1 := 1 - o.t1 },
   cmd "reply" (fun _ => true) fun o n =>
     { n with f1 := if o.f1 < 16 then o.f1 + 1 else 1, t1 := if o.f1 < 16 then o.t1 else 1 - o.t1 }]

def senderFrequency : List (Cmd St) :=
  let odd := fun (x : St) => x.freq % 2 == 1
  [cmd "time" (fun x => !sleep x && x.send == 1 && odd x && x.freq != x.c) fun o n => { n with freq := o.freq + 1 },
   cmd "time" (fun x => !sleep x && x.send == 1 && odd x && x.freq == x.c) fun o n =>
     { n with freq := o.freq + 1, train := 1 - o.train },
   cmd "time" (fun x => !sleep x && x.send == 1 && !odd x) fun _ n => { n with send := 2 },
   cmd "time" (fun x => !sleep x && x.send == 2) fun _ n => { n with send := 3 },
   cmd "time" (fun x => !sleep x && x.send == 3 && x.freq < 16 && x.freq != x.c) fun o n =>
     { n with send := 1, freq := o.freq + 1 },
   cmd "time" (fun x => !sleep x && x.send == 3 && x.freq < 16 && x.freq == x.c) fun o n =>
     { n with send := 1, freq := o.freq + 1, train := 1 - o.train },
   cmd "time" (fun x => !sleep x && x.send == 3 && x.freq == 16 && x.rep < mrep && x.c != 16) fun o n =>
     { n with send := 1, freq := 1, train := 1 - o.train, rep := o.rep + 1 },
   cmd "time" (fun x => !sleep x && x.send == 3 && x.freq == 16 && x.rep < mrep && x.c == 16) fun o n =>
     { n with send := 1, freq := 1, rep := o.rep + 1 },
   cmd "time" (fun x => !sleep x && x.send == 3 && x.freq == 16 && x.rep == mrep) fun o n =>
     { n with send := 1, freq := 1, train := if swap o then 1 - o.train else o.train,
              c := if o.c == 16 then 1 else o.c + 1, rep := 1 },
   cmd "time" (fun x => sleep x && x.rep ≤ 64) fun o n => { n with rep := o.rep + 64 },
   cmd "time" (fun x => sleep x && x.rep > 64) fun o n =>
     { n with rep := o.rep - 64, c := if o.c == 16 then 1 else o.c + 1,
              train := if swap2 o then 1 - o.train else o.train }]

def replies (mrec : Nat) : List (Cmd St) :=
  [cmd "time" (·.nrec < mrec) fun o n => { n with nrec := o.nrec },
   cmd "reply" (·.nrec < mrec) fun o n => { n with nrec := min (o.nrec + 1) mrec },
   cmd "" (·.nrec == mrec) fun o n => { n with nrec := o.nrec }]

/-- `init receiver=0 & y1=0 & freq1=0 & train1=0 & rec=0 & f1=k & t1=T & (send=1 | freq even) endinit`: every
valuation of the remaining variables (z1, send, freq, train, c, rep) satisfying it. A function of the constants
k and T, so the compiler never evaluates the half-billion states as a closed term. -/
def init (k T : Nat) : List St :=
  (List.range phase).flatMap fun z => (List.range 3).flatMap fun sd => (List.range 16).flatMap fun fq =>
    if sd == 0 || (fq + 1) % 2 == 0 then
      (List.range 2).flatMap fun tr => (List.range 16).flatMap fun c => (List.range mrep).map fun rp =>
        { y1 := 0, receiver := 0, freq1 := 0, train1 := 0, z1 := z + 1, f1 := k, t1 := T, send := sd + 1,
          freq := fq + 1, train := tr, c := c + 1, rep := rp + 1, nrec := 0 }
    else []

/-- The constants mrec and, as the PRISM file fixes them, k = 1 (the receiver's first frequency) and T = 0 (its
first train). -/
def chain (mrec : Nat) (k : Nat := 1) (T : Nat := 0) : Chain St where
  init := init k T
  choices := step [receiver1, frequency1, senderFrequency, replies mrec]
  key := key

/-- filter(max, R=? [ F rec=mrec ], "init") with the reward structure "time". -/
def time (mrec : Nat) (ref : Option Float) : Property St :=
  { name := "time", prism := "filter(max, R=? [ F rec=mrec ], \"init\")",
    eval := R (·.nrec == mrec) (fun _ => 0)
      (fun x a => if a != "time" then 0 else if x.receiver == 0 && x.y1 == 1 then 2048
                  else if x.receiver > 0 then 1 else 0),
    filter := .max, reference := ref, source := "QVBS bluetooth, Storm (decision diagrams, bisimulation, exact)" }

/-- Empty: the suite comments out both instances, and neither can be built explicitly. -/
def models : List Model := []

def skipped : Skipped :=
  ⟨"dtmcs/bluetooth", "the suite's models comments out both instances (mrec=1, 2): 536,870,912 initial states and over 3.4 billion reachable (QVBS), beyond an explicit-state build"⟩

end PrismExamples.Bluetooth
