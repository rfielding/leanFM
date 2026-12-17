import PrismExamples.Model

/-! Transliterated from models/ctmcs/cluster of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the workstation cluster of Haverkort, Hermanns and Katoen, "On the use of model
checking techniques for dependability evaluation", SRDS 2000). Reference values from the Quantitative
Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/ctmc/cluster, computed by Storm.

Two clusters of N workstations, each behind a switch, joined by a backbone line. Workstations, switches and
the line fail at their own rates; one repairman inspects (rate 10) and then repairs one broken component at
a time. Minimum quality of service needs 3/4 of N workstations connected, premium all N.

How the PRISM model is written here:
- the state is every module's variables, `St`; `key` renders all of them;
- a module is a `Module`: the action labels it takes part in and, per state, its enabled commands, each a
  label (`""` for an unlabelled command), a rate and an update of its own variables. `Right`, `ToLeft` and
  `ToRight` are PRISM module renamings: the same function given the other variables' getters and setters;
- `compose` is PRISM's parallel composition: an unlabelled command moves its module alone; a label moves
  every module that has it in its alphabet at once, one transition per combination of their enabled
  commands, with the product of their rates (a module with the label and no enabled command blocks it).
  Each transition is its own choice, and `build` adds the rates of a CTMC's choices;
- the formula `minimum` and the labels `minimum` and `premium` are Lean functions; the reward structure
  `time_not_min` is a state reward.

The `qos2`, `qos3` and `qos4` properties need an interval or a bounded until (`F[t,t]`, `U<=t`, `U>=t`),
which `LeanFM.Probabilistic` lacks; `operational` and `repairs` have no QVBS value and are left out
(`repairs` is an action reward, which needs per-action rates). -/

namespace PrismExamples.Cluster
open LeanFM.Probabilistic

/-- A command: its action label (`""` unlabelled), its rate, and its update of the module's own
variables (applied to the successor being built; it reads the source state from its closure). -/
structure Cmd (W σ : Type) where
  act : String
  rate : W
  next : σ → σ

/-- A module: the labels it synchronises on, and its enabled commands in a state. -/
structure Module (W σ : Type) where
  acts : List String
  cmds : σ → List (Cmd W σ)

def cmd {W σ : Type} (guard : Bool) (act : String) (rate : W) (next : σ → σ) : List (Cmd W σ) :=
  if guard then [⟨act, rate, next⟩] else []

/-- PRISM's parallel composition of modules, as a CTMC's choices in state `s`. -/
def compose {W σ : Type} [Weight W] (ms : List (Module W σ)) (s : σ) : List (String × List (W × σ)) :=
  let en := ms.map fun m => (m.acts, m.cmds s)
  let solo := en.flatMap fun (_, cs) => (cs.filter (·.act == "")).map fun c => ("", [(c.rate, c.next s)])
  let labels := (ms.flatMap (·.acts)).eraseDups
  let synced := labels.flatMap fun l =>
    let parts := (en.filter (·.1.contains l)).map fun (_, cs) =>
      (cs.filter (·.act == l)).map fun c => (c.rate, c.next)
    (product parts).map fun (r, nexts) => (l, [(r, nexts.foldl (fun t f => f t) s)])
  solo ++ synced

structure St where
  leftN : Nat
  left : Bool
  rightN : Nat
  right : Bool
  r : Bool
  line : Bool
  lineN : Bool
  toleft : Bool
  toleftN : Bool
  toright : Bool
  torightN : Bool
  deriving DecidableEq

def b2s (b : Bool) : String := if b then "1" else "0"

def key (s : St) : String :=
  s!"{s.leftN},{b2s s.left},{s.rightN},{b2s s.right},{b2s s.r},{b2s s.line},{b2s s.lineN},{b2s s.toleft},{b2s s.toleftN},{b2s s.toright},{b2s s.torightN}"

section
variable {W : Type} [Weight W]

def wsFail : W := 1 / 500
def switchFail : W := 1 / 4000
def lineFail : W := 1 / 5000

/-- Module `Left` (and `Right`, renamed): the operational workstations and whether they are being repaired. -/
def stations (mx : Nat) (start repair : String) (n : St → Nat) (rep : St → Bool)
    (setN : St → Nat → St) (setRep : St → Bool → St) : Module W St where
  acts := [start, repair]
  cmds s :=
    cmd (!rep s && n s < mx) start 1 (setRep · true) ++
    cmd (rep s && n s < mx) repair 1 (fun t => setN (setRep t false) (n s + 1)) ++
    cmd (n s > 0) "" (wsFail * Weight.ofNat (n s)) (setN · (n s - 1))

/-- Module `Line` (and the switches `ToLeft`, `ToRight`, renamed): working, and being repaired. -/
def component (fail : W) (start repair : String) (rep up : St → Bool)
    (setRep setUp : St → Bool → St) : Module W St where
  acts := [start, repair]
  cmds s :=
    cmd (!rep s && !up s) start 1 (setRep · true) ++
    cmd (rep s && !up s) repair 1 (fun t => setUp (setRep t false) true) ++
    cmd (up s) "" fail (setUp · false)

/-- Module `Repairman`: inspects at rate 10, repairs at the component's rate. -/
def repairman : Module W St where
  acts := ["startLeft", "startRight", "startToLeft", "startToRight", "startLine",
           "repairLeft", "repairRight", "repairToLeft", "repairToRight", "repairLine"]
  cmds s :=
    let busy := fun (t : St) => { t with r := true }
    let free := fun (t : St) => { t with r := false }
    (["startLeft", "startRight", "startToLeft", "startToRight", "startLine"].flatMap fun a => cmd (!s.r) a 10 busy) ++
    cmd s.r "repairLeft" 2 free ++ cmd s.r "repairRight" 2 free ++ cmd s.r "repairToLeft" 0.25 free ++
    cmd s.r "repairToRight" 0.25 free ++ cmd s.r "repairLine" 0.125 free

def modules (n : Nat) : List (Module W St) :=
  [stations n "startLeft" "repairLeft" (·.leftN) (·.left) (fun t v => { t with leftN := v }) (fun t v => { t with left := v }),
   stations n "startRight" "repairRight" (·.rightN) (·.right) (fun t v => { t with rightN := v }) (fun t v => { t with right := v }),
   repairman,
   component lineFail "startLine" "repairLine" (·.line) (·.lineN) (fun t v => { t with line := v }) (fun t v => { t with lineN := v }),
   component switchFail "startToLeft" "repairToLeft" (·.toleft) (·.toleftN) (fun t v => { t with toleft := v }) (fun t v => { t with toleftN := v }),
   component switchFail "startToRight" "repairToRight" (·.toright) (·.torightN) (fun t v => { t with toright := v }) (fun t v => { t with torightN := v })]

end

/-- The cluster over any weight type: `chain` (floats) is checked; its `Rat` instance has exact rates, for
proofs (LeanFM.ProbabilisticExactCtmc). -/
def chainOf (W : Type) [Weight W] (n : Nat) : ChainOf W St where
  kind := .ctmc
  init := [{ leftN := n, left := false, rightN := n, right := false, r := false, line := false, lineN := true,
             toleft := false, toleftN := true, toright := false, torightN := true }]
  choices := compose (modules (W := W) n)
  key := key

abbrev chain (n : Nat) : Chain St := chainOf Float n

/-- `k = floor(0.75*N)` and the label `minimum`: 3/4 of N workstations connected. -/
def minimum (n : Nat) (s : St) : Bool :=
  let k := 3 * n / 4
  (s.leftN ≥ k && s.toleftN) || (s.rightN ≥ k && s.torightN) ||
  (s.leftN + s.rightN ≥ k && s.toleftN && s.lineN && s.torightN)

/-- The label `premium`: all N workstations connected. -/
def premium (n : Nat) (s : St) : Bool :=
  (s.leftN ≥ n && s.toleftN) || (s.rightN ≥ n && s.torightN) ||
  (s.leftN + s.rightN ≥ n && s.toleftN && s.lineN && s.torightN)

def premiumSteady (n : Nat) (ref : Option Float) (src : String := "Storm (exact)") : Property St :=
  { name := "premium_steady", prism := "S=? [ \"premium\" ]", eval := S (premium n), reference := ref,
    source := s!"QVBS cluster, {src}" }

/-- `below_min` with T=2000: the expected time below minimum QoS within T (the reward `time_not_min`). -/
def belowMin (n : Nat) (ref : Float) : Property St :=
  { name := "below_min", prism := "R{\"time_not_min\"}=? [ C<=T ] (T=2000)",
    eval := Rtime (fun s => if minimum n s then 0 else 1) (T := 2000), reference := some ref,
    source := "QVBS cluster, Storm (interval 0.00421944367..0.00421944387)" }

/-- `qos1` with T=2000: QoS drops below minimum within T. -/
def qos1 (n : Nat) (ref : Float) : Property St :=
  { name := "qos1", prism := "P=? [ F<=T !\"minimum\" ] (T=2000)",
    eval := Ptime (fun s => !minimum n s) 2000, reference := some ref,
    source := "QVBS cluster, Storm (interval 0.001072402434..0.001072402634)" }

def model (n : Nat) (props : List (Property St)) (states transitions : Nat) (note := "") : Model :=
  Model.ofChain "ctmcs/cluster" "cluster.sm" (chain n) props (some states) (some transitions)
    (params := s!"N={n}") (slow := states > 100000 || transitions > 1000000) (note := note)

/-- N=2 .. N=512 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 2 [premiumSteady 2 (some 0.9999615335623628)] 276 1120,
   model 4 [premiumSteady 4 (some 0.9999212408513793)] 820 3616,
   model 8 [premiumSteady 8 none] 2772 12832 (note := "QVBS records no value for N=8"),
   model 16 [premiumSteady 16 none] 10132 48160 (note := "QVBS records no value for N=16"),
   model 32 [premiumSteady 32 none] 38676 186400 (note := "QVBS records no value for N=32"),
   model 64 [belowMin 64 0.00421944377] 151060 733216,
   model 128 [premiumSteady 128 (some 0.997937891) "Storm (sound, interval 0.9979378910002062..0.9979378911997938)",
              qos1 128 0.001072402534] 597012 2908192,
   model 256 [premiumSteady 256 none] 2373652 11583520 (note := "QVBS records no value for N=256"),
   model 512 [premiumSteady 512 none] 9465876 46235680 (note := "QVBS records no value for N=512")]

end PrismExamples.Cluster
