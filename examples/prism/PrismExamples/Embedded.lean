import PrismExamples.Model

/-! Transliterated from models/ctmcs/embedded of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the embedded control system of Muppala, Ciardo and Trivedi, "Stochastic reward
nets for reliability prediction", 1994, as modelled by Kwiatkowska, Norman and Parker). Reference values from
the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/ctmc/embedded, computed
exactly by Storm.

An input processor reads three sensors, a main processor computes, and an output processor drives two
actuators, connected by a bus. Sensors, actuators and processors fail; the I/O processors have transient
faults they reboot from; the main processor skips cycles when the bus has nothing for it, and the system is
down once it skips more than MAX_COUNT in a row. Times are seconds; the rewards are in hours.

How the PRISM model is written here:
- the state is every module's variables, `St`; `key` renders all of them;
- a module is a `Module`: the action labels it takes part in and, per state, its enabled commands, each a
  label (`""` for an unlabelled command), a rate and an update of its own variables. `proco` is a PRISM
  renaming of `proci`: the same function given the other variables' getters and setters;
- `compose` is PRISM's parallel composition: an unlabelled command moves its module alone; a label moves
  every module that has it in its alphabet at once, one transition per combination of their enabled
  commands, with the product of their rates (a module with the label and no enabled command blocks it).
  The bus's updates read the source state, as PRISM's do;
- the formulas `down`, `danger`, `up` and the `fail_*` labels are Lean functions; the reward structures
  `up` and `danger` are state rewards (1/3600 per second, so hours);
- `!"down" U "fail_x"` is `U` (Model.lean, the checker's `untilProb`): the reachability of `fail_x` in the chain whose states satisfying
  neither `!down` nor `fail_x` are made absorbing.

The time-bounded properties (`*_T`) have no QVBS value at the suite's parameters and are left out. -/

namespace PrismExamples.Embedded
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
  s : Nat
  i : Nat
  a : Nat
  o : Nat
  m : Nat
  count : Nat
  comp : Bool
  reqi : Bool
  reqo : Bool
  deriving Inhabited

def b2s (b : Bool) : String := if b then "1" else "0"

def key (x : St) : String :=
  s!"{x.s},{x.i},{x.a},{x.o},{x.m},{x.count},{b2s x.comp},{b2s x.reqi},{b2s x.reqo}"

def lambdaP : Float := 1 / (365 * 24 * 60 * 60)
def lambdaS : Float := 1 / (30 * 24 * 60 * 60)
def lambdaA : Float := 1 / (2 * 30 * 24 * 60 * 60)
def tau : Float := 1 / 60
def deltaF : Float := 1 / (24 * 60 * 60)
def deltaR : Float := 1 / 30
def minSensors : Nat := 2
def minActuators : Nat := 1

/-- Module `sensors` (and `actuators`, with its own rate and lower bound): the number working. -/
def sensors : Module St where
  acts := []
  cmds x := cmd (x.s > 1) "" (x.s.toFloat * lambdaS) fun t => { t with s := x.s - 1 }

def actuators : Module St where
  acts := []
  cmds x := cmd (x.a > 0) "" (x.a.toFloat * lambdaA) fun t => { t with a := x.a - 1 }

/-- Module `proci` (and `proco`, renamed: `i=o, s=a, input_reboot=output_reboot`): 2 ok, 1 transient
fault, 0 failed. -/
def proc (reboot : String) (minDev : Nat) (p dev : St → Nat) (setP : St → Nat → St) : Module St where
  acts := [reboot]
  cmds x :=
    cmd (p x > 0 && dev x ≥ minDev) "" lambdaP (setP · 0) ++
    cmd (p x == 2 && dev x ≥ minDev) "" deltaF (setP · 1) ++
    cmd (p x == 1 && dev x ≥ minDev) reboot deltaR (setP · 2)

/-- Module `procm`: the main processor and its count of consecutive skipped cycles. -/
def procm (maxCount : Nat) : Module St where
  acts := ["timeout"]
  cmds x :=
    cmd (x.m == 1) "" lambdaP (fun t => { t with m := 0 }) ++
    cmd x.comp "timeout" tau (fun t => { t with count := 0 }) ++
    cmd (!x.comp) "timeout" tau (fun t => { t with count := min (x.count + 1) (maxCount + 1) })

/-- Module `bus`: its flags, updated on every reboot and timeout. -/
def bus : Module St where
  acts := ["input_reboot", "output_reboot", "timeout"]
  cmds x :=
    cmd true "input_reboot" 1 (fun t => { t with
      comp := x.comp || (x.m == 1 && !x.reqo), reqi := true,
      reqo := !(x.o == 2 && x.a ≥ 1) && (x.reqo || x.m == 1) }) ++
    cmd true "output_reboot" 1 (fun t => { t with
      comp := x.comp || (x.reqi && x.m == 1), reqi := (x.i == 2 && x.s ≥ 2) || (x.reqi && x.m == 0),
      reqo := false }) ++
    cmd true "timeout" 1 (fun t => { t with
      comp := x.reqi && !x.reqo && x.m == 1, reqi := (x.i == 2 && x.s ≥ 2) || (x.reqi && (x.reqo || x.m == 0)),
      reqo := !(x.o == 2 && x.a ≥ 1) && (x.reqo || (x.reqi && x.m == 1)) })

def modules (maxCount : Nat) : List (Module St) :=
  [sensors,
   proc "input_reboot" minSensors (·.i) (·.s) (fun t v => { t with i := v }),
   actuators,
   proc "output_reboot" minActuators (·.o) (·.a) (fun t v => { t with o := v }),
   procm maxCount, bus]

def chain (maxCount : Nat) : Chain St where
  kind := .ctmc
  init := [{ s := 3, i := 2, a := 2, o := 2, m := 1, count := 0, comp := true, reqi := true, reqo := false }]
  choices := compose (modules maxCount)
  key := key

def failSensors (x : St) : Bool := x.i == 2 && x.s < minSensors
def failActuators (x : St) : Bool := x.o == 2 && x.a < minActuators
def failIo (maxCount : Nat) (x : St) : Bool := x.count == maxCount + 1
def failMain (x : St) : Bool := x.m == 0

def down (maxCount : Nat) (x : St) : Bool :=
  failSensors x || failIo maxCount x || failActuators x || failMain x
def danger (maxCount : Nat) (x : St) : Bool := !down maxCount x && (x.i == 1 || x.o == 1)
def up (maxCount : Nat) (x : St) : Bool := !down maxCount x && !danger maxCount x

def src : String := "QVBS embedded, Storm (exact)"

def failure (name : String) (maxCount : Nat) (goal : St → Bool) (ref : Float) : Property St :=
  { name, prism := s!"P=? [ !\"down\" U \"fail_{name}\" ]", eval := U (fun x => !down maxCount x) goal,
    reference := some ref, source := src }

def time (name : String) (maxCount : Nat) (rew : St → Bool) (ref : Float) : Property St :=
  { name := s!"{name}_time", prism := s!"R\{\"{name}\"}=? [ F \"down\" ]",
    eval := R (down maxCount) (fun x => if rew x then 1 / 3600 else 0), reference := some ref, source := src }

/-- The QVBS values in order: actuators, danger_time, io, main, sensors, up_time. -/
def props (c : Nat) (actuators dangerTime io main sensors upTime : Float) : List (Property St) :=
  [failure "actuators" c failActuators actuators, time "danger" c (danger c) dangerTime,
   failure "io" c (failIo c) io, failure "main" c failMain main, failure "sensors" c failSensors sensors,
   time "up" c (up c) upTime]

def model (c : Nat) (refs : List (Property St)) (states transitions : Nat) : Model :=
  Model.ofChain "ctmcs/embedded" "embedded.sm" (chain c) refs (some states) (some transitions)
    (params := s!"MAX_COUNT={c}")

/-- MAX_COUNT=2 .. 8 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 2 (props 2 0.08767819037331588 0.2931856862419295 0.24252058277362362 0.048417523169789894
      0.6213837036832706 423.8443172811176) 3478 14639,
   model 3 (props 3 0.09892044350647212 0.317969995344141 0.15742845575423375 0.05236547159654829
      0.6912856291427458 458.4035611904189) 4323 18206,
   model 4 (props 4 0.10312926122118535 0.32705476062996386 0.1258538967768639 0.05381161669922276
      0.717205225302728 471.0627075245614) 5168 21773,
   model 5 (props 5 0.10458948657202274 0.33018695918299873 0.11493259284245175 0.05430970404821682
      0.7261682165373087 475.42282050319636) 6013 25340,
   model 6 (props 6 0.10508295336660899 0.3312461959430422 0.1112454767341058 0.05447769680610631
      0.7291938730931788 476.89337782554827) 6858 28907,
   model 7 (props 7 0.10524831756042505 0.3316042173636446 0.1100101298863911 0.05453403779124272
      0.7302075147619411 477.38656683392253) 7703 32474,
   model 8 (props 8 0.1053036557931282 0.3317273488638775 0.10959657935293707 0.05455297955850266
      0.730546785295432 477.55237358361944) 8548 36041]

end PrismExamples.Embedded
