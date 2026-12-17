import PrismExamples.Model

/-! Transliterated from models/ctmcs/fms of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; the flexible manufacturing system of Ciardo and Trivedi, "A decomposition approach for
stochastic reward net models", Performance Evaluation 1993). Reference values from the Quantitative
Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/ctmc/fms, computed exactly by Storm.

Three machines process three kinds of part, n pallets of each; parts of kinds 1 and 2 are assembled into a
part of kind 12 on a fourth stage. A Petri net in origin: each variable counts the tokens of one place, and
a transition's rate grows with its place's tokens, scaled down by `min(1, np/r)` when more than `np = 3n/2`
parts are waiting. `productivity` is the long-run reward rate of finished parts, weighted by kind.

How the PRISM model is written here:
- the state is every module's variables, `St`; `key` renders all of them;
- a module is a `Module`: the action labels it takes part in and, per state, its enabled commands, each a
  label (`""` for an unlabelled command), a rate and an update of its own variables;
- `compose` is PRISM's parallel composition: an unlabelled command moves its module alone; a label moves
  every module that has it in its alphabet at once, one transition per combination of their enabled
  commands, with the product of their rates (a module with the label and no enabled command blocks it).
  `p1p2` joins three modules, two of which have three commands for it;
- the formula `r` and the constant `np` are Lean functions; PRISM's `np/r` divides as reals;
- the action rewards `[t1] true : 400` etc. of `productivity` are written as a state reward: in a CTMC, an
  action's reward per unit of time is its reward times its rate, so a state's is the sum over its enabled
  `t1`, `t2`, `t3`, `t12` transitions of reward times rate (`LeanFM.Probabilistic` merges a CTMC state's
  transitions into one choice, so it cannot weigh each action's reward by that action's own rate). -/

namespace PrismExamples.Fms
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
  P1 : Nat
  P1wM1 : Nat
  P1M1 : Nat
  P1d : Nat
  P1s : Nat
  P1wP2 : Nat
  M1 : Nat
  P2 : Nat
  P2wM2 : Nat
  P2M2 : Nat
  P2s : Nat
  P2wP1 : Nat
  M2 : Nat
  P3 : Nat
  P3M2 : Nat
  P3s : Nat
  P12 : Nat
  P12wM3 : Nat
  P12M3 : Nat
  P12s : Nat
  M3 : Nat
  deriving DecidableEq

def key (x : St) : String :=
  s!"{x.P1},{x.P1wM1},{x.P1M1},{x.P1d},{x.P1s},{x.P1wP2},{x.M1},{x.P2},{x.P2wM2},{x.P2M2},{x.P2s},{x.P2wP1},{x.M2},{x.P3},{x.P3M2},{x.P3s},{x.P12},{x.P12wM3},{x.P12M3},{x.P12s},{x.M3}"

/-- `np = floor(3n/2)` and the formula `r`. -/
def np (n : Nat) : Nat := 3 * n / 2
def r (x : St) : Nat := x.P1 + x.P2 + x.P3 + x.P12

section
variable {W : Type} [Weight W]

/-- A transition's rate scaled by `min(1, np/r)` (`np/r < 1` exactly when `np < r`). -/
def scaled (n tokens : Nat) (x : St) : W :=
  let q : W := Weight.ofNat (np n) / Weight.ofNat (r x)
  Weight.ofNat tokens * (if np n < r x then q else 1)

def machine1 (n : Nat) : Module W St where
  acts := ["t1", "p1p2", "fp12"]
  cmds x :=
    cmd (x.P1 > 0 && x.M1 > 0 && x.P1M1 < 3) "t1" (scaled n x.P1 x)
      (fun t => { t with P1 := x.P1 - 1, P1M1 := x.P1M1 + 1, M1 := x.M1 - 1 }) ++
    cmd (x.P1 > 0 && x.M1 == 0 && x.P1wM1 < n) "t1" (scaled n x.P1 x)
      (fun t => { t with P1 := x.P1 - 1, P1wM1 := x.P1wM1 + 1 }) ++
    cmd (x.P1M1 > 0 && x.P1wM1 == 0 && x.M1 < 3 && x.P1s < n) "" (0.2 * Weight.ofNat x.P1M1)
      (fun t => { t with P1M1 := x.P1M1 - 1, M1 := x.M1 + 1, P1s := x.P1s + 1 }) ++
    cmd (x.P1M1 > 0 && x.P1wM1 > 0 && x.P1s < n) "" (0.2 * Weight.ofNat x.P1M1)
      (fun t => { t with P1wM1 := x.P1wM1 - 1, P1s := x.P1s + 1 }) ++
    cmd (x.P1M1 > 0 && x.P2wP1 == 0 && x.P1wM1 == 0 && x.M1 < 3 && x.P1wP2 < n) "" (0.05 * Weight.ofNat x.P1M1)
      (fun t => { t with P1M1 := x.P1M1 - 1, M1 := x.M1 + 1, P1wP2 := x.P1wP2 + 1 }) ++
    cmd (x.P1M1 > 0 && x.P2wP1 == 0 && x.P1wM1 > 0 && x.P1wP2 < n) "" (0.05 * Weight.ofNat x.P1M1)
      (fun t => { t with P1wM1 := x.P1wM1 - 1, P1wP2 := x.P1wP2 + 1 }) ++
    cmd (x.P1M1 > 0 && x.P2wP1 > 0 && x.P1wM1 == 0 && x.M1 < 3) "p1p2" (0.05 * Weight.ofNat x.P1M1)
      (fun t => { t with P1M1 := x.P1M1 - 1, M1 := x.M1 + 1 }) ++
    cmd (x.P1M1 > 0 && x.P2wP1 > 0 && x.P1wM1 > 0) "p1p2" (0.05 * Weight.ofNat x.P1M1)
      (fun t => { t with P1wM1 := x.P1wM1 - 1 }) ++
    cmd (x.P1wP2 > 0) "p1p2" 1 (fun t => { t with P1wP2 := x.P1wP2 - 1 }) ++
    cmd (x.P1s > 0 && x.P1 + x.P1s ≤ n) "" (1 / 60) (fun t => { t with P1s := 0, P1 := x.P1 + x.P1s }) ++
    cmd (x.P1 + x.P12s ≤ n) "fp12" 1 (fun t => { t with P1 := x.P1 + x.P12s })

def machine2 (n : Nat) : Module W St where
  acts := ["t2", "p1p2", "fp12", "p2p3"]
  cmds x :=
    cmd (x.P2 > 0 && x.M2 > 0 && x.P2M2 < 1) "t2" (scaled n x.P2 x)
      (fun t => { t with P2 := x.P2 - 1, P2M2 := x.P2M2 + 1, M2 := x.M2 - 1 }) ++
    cmd (x.P2 > 0 && x.M2 == 0 && x.P2wM2 < n) "t2" (scaled n x.P2 x)
      (fun t => { t with P2 := x.P2 - 1, P2wM2 := x.P2wM2 + 1 }) ++
    cmd (x.P2M2 > 0 && x.P2wM2 == 0 && x.M2 < 1 && x.P2s < n) "" 0.1
      (fun t => { t with P2M2 := x.P2M2 - 1, M2 := x.M2 + 1, P2s := x.P2s + 1 }) ++
    cmd (x.P2M2 > 0 && x.P2wM2 > 0 && x.P2s < n) "" 0.1
      (fun t => { t with P2wM2 := x.P2wM2 - 1, P2s := x.P2s + 1 }) ++
    cmd (x.P2M2 > 0 && x.P1wP2 == 0 && x.P2wM2 == 0 && x.M2 < 1 && x.P2wP1 < n) "" (1 / 15)
      (fun t => { t with P2M2 := x.P2M2 - 1, M2 := x.M2 + 1, P2wP1 := x.P2wP1 + 1 }) ++
    cmd (x.P2M2 > 0 && x.P1wP2 == 0 && x.P2wM2 > 0 && x.P2wP1 < n) "" (1 / 15)
      (fun t => { t with P2wM2 := x.P2wM2 - 1, P2wP1 := x.P2wP1 + 1 }) ++
    cmd (x.P2M2 > 0 && x.P1wP2 > 0 && x.P2wM2 == 0 && x.M2 < 1) "p1p2" (1 / 15)
      (fun t => { t with P2M2 := x.P2M2 - 1, M2 := x.M2 + 1 }) ++
    cmd (x.P2M2 > 0 && x.P1wP2 > 0 && x.P2wM2 > 0) "p1p2" (1 / 15)
      (fun t => { t with P2wM2 := x.P2wM2 - 1 }) ++
    cmd (x.P2wP1 > 0) "p1p2" 1 (fun t => { t with P2wP1 := x.P2wP1 - 1 }) ++
    cmd (x.P2s > 0 && x.P2 + x.P2s ≤ n) "" (1 / 60) (fun t => { t with P2s := 0, P2 := x.P2 + x.P2s }) ++
    cmd (x.P2 + x.P12s ≤ n) "fp12" 1 (fun t => { t with P2 := x.P2 + x.P12s }) ++
    cmd (x.M2 > 0) "p2p3" 1 id

def machine3 (n : Nat) : Module W St where
  acts := ["t3", "p2p3"]
  cmds x :=
    cmd (x.P3 > 0 && x.P3M2 < n) "t3" (scaled n x.P3 x) (fun t => { t with P3 := x.P3 - 1, P3M2 := x.P3M2 + 1 }) ++
    cmd (x.P3M2 > 0 && x.P3s < n) "p2p3" (1 / 2) (fun t => { t with P3M2 := x.P3M2 - 1, P3s := x.P3s + 1 }) ++
    cmd (x.P3s > 0 && x.P3 + x.P3s ≤ n) "" (1 / 60) (fun t => { t with P3s := 0, P3 := x.P3 + x.P3s })

def machine12 (n : Nat) : Module W St where
  acts := ["p1p2", "t12", "fp12"]
  cmds x :=
    cmd (x.P12 < n) "p1p2" 1 (fun t => { t with P12 := x.P12 + 1 }) ++
    cmd (x.P12 > 0 && x.M3 > 0 && x.P12M3 < 2) "t12" (scaled n x.P12 x)
      (fun t => { t with P12 := x.P12 - 1, P12M3 := x.P12M3 + 1, M3 := x.M3 - 1 }) ++
    cmd (x.P12 > 0 && x.M3 == 0 && x.P12wM3 < n) "t12" (scaled n x.P12 x)
      (fun t => { t with P12 := x.P12 - 1, P12wM3 := x.P12wM3 + 1 }) ++
    cmd (x.P12M3 > 0 && x.P12wM3 == 0 && x.P12s < n && x.M3 < 2) "" (Weight.ofNat x.P12M3)
      (fun t => { t with P12M3 := x.P12M3 - 1, P12s := x.P12s + 1, M3 := x.M3 + 1 }) ++
    cmd (x.P12M3 > 0 && x.P12wM3 > 0 && x.P12s < n) "" (Weight.ofNat x.P12M3)
      (fun t => { t with P12wM3 := x.P12wM3 - 1, P12s := x.P12s + 1 }) ++
    cmd (x.P12s > 0) "fp12" (1 / 60) (fun t => { t with P12s := 0 })

def modules (n : Nat) : List (Module W St) := [machine1 n, machine2 n, machine3 n, machine12 n]

end

/-- The system over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Fms.lean proves. -/
def chainOf (W : Type) [Weight W] (n : Nat) : ChainOf W St where
  kind := .ctmc
  init := [{ P1 := n, P1wM1 := 0, P1M1 := 0, P1d := 0, P1s := 0, P1wP2 := 0, M1 := 3,
             P2 := n, P2wM2 := 0, P2M2 := 0, P2s := 0, P2wP1 := 0, M2 := 1,
             P3 := n, P3M2 := 0, P3s := 0, P12 := 0, P12wM3 := 0, P12M3 := 0, P12s := 0, M3 := 2 }]
  choices := compose (modules (W := W) n)
  key := key

abbrev chain (n : Nat) : Chain St := chainOf Float n

/-- The action rewards of `productivity`. -/
def weight {W : Type} [Weight W] : String → W
  | "t1" => 400 | "t2" => 600 | "t3" => 100 | "t12" => 1100 | _ => 0

/-- `productivity` per unit of time in a state: each enabled weighted action's reward times its rate. -/
def productivityRateOf (W : Type) [Weight W] (n : Nat) (x : St) : W :=
  (compose (modules (W := W) n) x).foldl (fun a (l, d) => a + weight l * d.foldl (fun b (p, _) => b + p) 0) 0

abbrev productivityRate (n : Nat) (x : St) : Float := productivityRateOf Float n x

def productivity (n : Nat) (ref : Option Float) : Property St :=
  { name := "productivity", prism := "R{\"productivity\"}=? [ S ]", eval := Rsteady (productivityRate n),
    reference := ref, source := "QVBS fms, Storm (exact)" }

def model (n : Nat) (ref : Option Float) (states transitions : Option Nat) (note := "") : Model :=
  Model.ofChain "ctmcs/fms" "fms.sm" (chain n) [productivity n ref] states transitions (params := s!"n={n}")
    (slow := (states.getD 0) > 100000 || (transitions.getD 0) > 1000000)
    (note := if ref.isNone then (if note == "" then s!"QVBS records no value for n={n}" else note) else note)

/-- n=1 .. 10 as the suite's `models` lists them, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 1 (some 13.85312833622229) (some 54) (some 155),
   model 2 (some 29.154698799657936) (some 810) (some 3699),
   model 3 none (some 6520) (some 37394),
   model 4 none (some 35910) (some 237120),
   model 5 none (some 152712) (some 1111482),
   model 6 none (some 537768) (some 4205670),
   model 7 none (some 1639440) (some 13552968),
   model 8 none (some 4459455) (some 38533968),
   model 9 none (some 11058190) (some 99075405),
   model 10 none (some 25397658) (some 234523289)]

end PrismExamples.Fms
