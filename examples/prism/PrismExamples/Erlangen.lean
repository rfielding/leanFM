import PrismExamples.Model

/-! Transliterated from models/ctmcs/erlangen of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the multiprocessor mainframe of Herzog and Mertsiotakis, "Stochastic process
algebras applied to failure modelling", 1994). The Quantitative Verification Benchmark Set has no values
for this family, so no property carries a reference.

A mainframe of four processors serves two queues, programmer (low priority, size1) and user (high priority,
size2) jobs; a low-priority job is delivered only while the user queue is empty. Job arrivals and failures
follow loads that cycle through low, high and idle phases together. A failure stops every processor and the
queues until a repair. Times are minutes.

How the PRISM model is written here:
- the state is every module's variables, `St`; `key` renders all of them (`LoadPhase` has none);
- a module is a `Module`: the action labels it takes part in and, per state, its enabled commands, each a
  label, a rate (PRISM's default rate 1 where a command gives none) and an update of its own variables.
  `Processor2`..`Processor4` are PRISM renamings of `Processor1`: one function given the processor's
  number, its variable's getter and setter, and its action names;
- `compose` is PRISM's parallel composition: a label moves every module that has it in its alphabet at
  once, one transition per combination of their enabled commands, with the product of their rates (a module
  with the label and no enabled command blocks it, as `FailQueue` blocks arrivals and deliveries while
  failed, and `UserJobQueue` low-priority deliveries while it holds a job);
- the label `avail` and the reward structure `thru_high` are Lean functions (a state reward).

The transient properties `avail_tr` (`F=T`) and `thru_hi_tr` (`I=T`) take a constant `T` that neither the
suite's `models` list nor QVBS gives, and are left out. -/

namespace PrismExamples.Erlangen
open LeanFM.Probabilistic

/-- A command: its action label (`""` unlabelled), its rate, and its update of the module's own
variables (applied to the successor being built; it reads the source state from its closure). -/
structure Cmd (σ : Type) where
  act : String
  rate : Float
  next : σ → σ

/-- A module: the labels it synchronises on, and its enabled commands in a state. -/
structure Module (σ : Type) where
  acts : List String
  cmds : σ → List (Cmd σ)

def cmd {σ : Type} (guard : Bool) (act : String) (rate : Float) (next : σ → σ) : List (Cmd σ) :=
  if guard then [⟨act, rate, next⟩] else []

/-- PRISM's parallel composition of modules, as a CTMC's choices in state `s`. -/
def compose {σ : Type} (ms : List (Module σ)) (s : σ) : List (String × List (Float × σ)) :=
  let en := ms.map fun m => (m.acts, m.cmds s)
  let solo := en.flatMap fun (_, cs) => (cs.filter (·.act == "")).map fun c => ("", [(c.rate, c.next s)])
  let labels := (ms.flatMap (·.acts)).eraseDups
  let synced := labels.flatMap fun l =>
    let parts := (en.filter (·.1.contains l)).map fun (_, cs) =>
      (cs.filter (·.act == l)).map fun c => (c.rate, c.next)
    (product parts).map fun (r, nexts) => (l, [(r, nexts.foldl (fun t f => f t) s)])
  solo ++ synced

structure St where
  pl : Nat
  ul : Nat
  fl : Nat
  pjq : Nat
  ujq : Nat
  fq : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat

def key (x : St) : String :=
  s!"{x.pl},{x.ul},{x.fl},{x.pjq},{x.ujq},{x.fq},{x.p1},{x.p2},{x.p3},{x.p4}"

def lInit : Nat := 1
def phi : Float := 0.00334
def lambda1 : Float := 0.01667
def lambda2 : Float := 0.16
def mu1 : Float := 0.033
def mu2 : Float := 2
def delta1 : Float := 0.00035
def delta2 : Float := 0.0007
def alpha : Float := 48
def beta : Float := 0.01
def xi : Float := 0.3
def nu : Float := 12

/-- The next phase, `mod(l,3)+1`. -/
def nextPhase (l : Nat) : Nat := l % 3 + 1

/-- `ProgLoad`, `UserLoad` and `FailLoad`: a phase, an event at the low or high phase's rate, and the
shared phase change `c`. -/
def load (event : String) (low high : Float) (l : St → Nat) (setL : St → Nat → St) : Module St where
  acts := [event, "c"]
  cmds x :=
    cmd (l x == 1) event low id ++ cmd (l x == 2) event high id ++ cmd true "c" 1 (setL · (nextPhase (l x)))

/-- `LoadPhase`: the rate of the phase change. -/
def loadPhase : Module St where
  acts := ["c"]
  cmds _ := cmd true "c" phi id

def procs : List Nat := [1, 2, 3, 4]
def getProg (i : Nat) : String := s!"get_prog_job{i}"
def getUser (i : Nat) : String := s!"get_user_job{i}"

def progJobQueue (size1 : Nat) : Module St where
  acts := "prog_job" :: procs.map getProg
  cmds x :=
    cmd (x.pjq < size1) "prog_job" 1 (fun t => { t with pjq := x.pjq + 1 }) ++
    procs.flatMap fun i => cmd (x.pjq > 0) (getProg i) alpha fun t => { t with pjq := x.pjq - 1 }

def userJobQueue (size2 : Nat) : Module St where
  acts := "user_job" :: procs.map getUser ++ procs.map getProg
  cmds x :=
    cmd (x.ujq < size2) "user_job" 1 (fun t => { t with ujq := x.ujq + 1 }) ++
    (procs.flatMap fun i => cmd (x.ujq > 0) (getUser i) alpha fun t => { t with ujq := x.ujq - 1 }) ++
    procs.flatMap fun i => cmd (x.ujq == 0) (getProg i) 1 id

def blocked : List String := ["prog_job", "user_job"] ++ procs.map getProg ++ procs.map getUser

def failQueue : Module St where
  acts := ["fail", "repair"] ++ blocked
  cmds x :=
    cmd (x.fq == 0) "fail" 1 (fun t => { t with fq := 1 }) ++
    cmd (x.fq == 1) "repair" beta (fun t => { t with fq := 0 }) ++
    blocked.flatMap fun a => cmd (x.fq == 0) a 1 id

/-- `Processor1` and its renamings: 0 idle, 1 user job, 2 programmer job, 3 failed. -/
def processor (i : Nat) (p : St → Nat) (setP : St → Nat → St) : Module St where
  acts := [getUser i, getProg i, s!"user_job_ready{i}", s!"prog_job_ready{i}", "fail", "repair"]
  cmds x :=
    cmd (p x == 0) (getUser i) 1 (setP · 1) ++
    cmd (p x == 0) (getProg i) 1 (setP · 2) ++
    cmd (p x == 1) s!"user_job_ready{i}" nu (setP · 0) ++
    cmd (p x == 2) s!"prog_job_ready{i}" xi (setP · 0) ++
    cmd (p x != 3) "fail" 1 (setP · 3) ++
    cmd (p x == 3) "repair" 1 (setP · 0)

def modules (size1 size2 : Nat) : List (Module St) :=
  [load "prog_job" lambda1 lambda2 (·.pl) (fun t v => { t with pl := v }),
   load "user_job" mu1 mu2 (·.ul) (fun t v => { t with ul := v }),
   load "fail" delta1 delta2 (·.fl) (fun t v => { t with fl := v }),
   loadPhase, progJobQueue size1, userJobQueue size2, failQueue,
   processor 1 (·.p1) (fun t v => { t with p1 := v }),
   processor 2 (·.p2) (fun t v => { t with p2 := v }),
   processor 3 (·.p3) (fun t v => { t with p3 := v }),
   processor 4 (·.p4) (fun t v => { t with p4 := v })]

def chain (size1 size2 : Nat) : Chain St where
  kind := .ctmc
  init := [{ pl := lInit, ul := lInit, fl := lInit, pjq := 0, ujq := 0, fq := 0, p1 := 0, p2 := 0, p3 := 0, p4 := 0 }]
  choices := compose (modules size1 size2)
  key := key

/-- The label `avail`: the mainframe has not failed. -/
def avail (x : St) : Bool := x.fq == 0

/-- The reward structure `thru_high`: the rate of `user_job_ready*`. -/
def thruHigh (x : St) : Float :=
  [x.p1, x.p2, x.p3, x.p4].foldl (fun a p => if p == 1 then a + nu else a) 0

def props : List (Property St) :=
  [{ name := "avail_ss", prism := "S=? [ \"avail\" ]", eval := S avail },
   { name := "thru_hi_ss", prism := "R{\"thru_high\"}=? [ S ]", eval := Rsteady thruHigh }]

def model (size1 size2 states transitions : Nat) : Model :=
  Model.ofChain "ctmcs/erlangen" "erlangen.prism" (chain size1 size2) props (some states) (some transitions)
    (params := s!"size1={size1},size2={size2}") (slow := states > 100000 || transitions > 1000000)
    (note := "QVBS has no erlangen benchmark; no reference values. The long-run analyses mix slowly: the phase change (rate 0.00334) against a uniformisation rate near 200 needs some 1.6 million power iterations, beyond longRun's 1,000,000, so they may report a limit")

/-- The suite's four models, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 10 4 13530 90969, model 20 5 30996 210384, model 30 8 68634 469449, model 40 10 110946 761109]

end PrismExamples.Erlangen
