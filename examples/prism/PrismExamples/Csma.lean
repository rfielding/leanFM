import PrismExamples.Model

/-! Transliterated from models/mdps/csma of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; the IEEE 802.3 CSMA/CD protocol as a digital-clocks model, Kwiatkowska, Norman,
Sproston and Wang, Information and Computation 2007). Reference values from the Quantitative Verification
Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/csma, computed exactly by Storm.

N stations share a bus. A station sends; if another sends before the signal has propagated (`sigma`), the
bus is in collision, both detect it (`cd`) and back off a uniform number of slots in 0..2^cd−1, cd counting
the collisions up to the backoff limit K. Time passes in unit steps on the action `time`, which every module
must allow: a module with no `time` command enabled (a station that must send now, a bus awaiting collision
detection) stops time until it has moved. Which station moves, and whether time passes, is the scheduler's.

How the PRISM constructs are written:
* A state is every variable of every module: the bus's `b`, `y1`, `y2` and each station's `s`, `x`, `bc`,
  `cd`; `key` prints them all. csmaN_K.nm is generated from one template, so `chain n k` builds csmaN_K.
* A module is a list of guarded commands (`Cmd`): an action (empty when unlabelled), a guard, and outcomes,
  each a probability and an update. An update is a function on states whose new values are computed from the
  old state, so several modules' updates compose in any order, as PRISM's simultaneous assignment does.
* The MDP's choices follow PRISM: each enabled unlabelled command alone; for an action, every module using it
  must have an enabled command, and each combination of one enabled command per module is one choice (the
  product of their outcomes). `send1` is the bus's and station 1's; `time` and `cd` are everyone's.
* `label`s and `formula`s are Lean predicates and functions; the reward structure "time" (`[time] true : 1`)
  is an action reward of 1 on `time`.
* An until `c U b` is the probability of reaching `b` in the model where the states satisfying neither `c`
  nor `b` are made absorbing (`U` in Model.lean, the checker's `untilProb`): here `c` is
  `!"collision_max_backoff"`. -/

namespace PrismExamples.Csma
open LeanFM.Probabilistic

/-- The bus (`b`: 0 idle, 1 active, 2 collision; clocks `y1`, `y2`) and per station its state `s`, clock
`x`, backoff counter `bc` and collision counter `cd`. -/
structure St where
  b : Nat
  y1 : Nat
  y2 : Nat
  s : Array Nat
  x : Array Nat
  bc : Array Nat
  cd : Array Nat
  deriving Inhabited

/-- A guarded command: its action ("" when unlabelled), guard, and outcomes, each a probability and an
update whose new values are read from the old state. -/
structure Cmd (W : Type) where
  act : String := ""
  guard : St → Bool
  outcomes : St → List (W × (St → St))

/-- PRISM's MDP choices in a state, from the modules' commands. -/
def choicesOf {W : Type} [Weight W] (mods : List (List (Cmd W))) : St → List (String × List (W × St)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  fun s =>
  let unlabelled := mods.flatMap fun m =>
    (m.filter fun c => c.act == "" && c.guard s).map fun c => ("", (c.outcomes s).map fun (p, u) => (p, u s))
  let synced := acts.flatMap fun a =>
    let enabled := (mods.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard s
    let combos := (product (enabled.map (·.map fun c => ((1 : W), c)))).map (·.2)
    combos.map fun cs =>
      (a, (product (cs.map (·.outcomes s))).map fun (p, us) => (p, us.foldl (fun t u => u t) s))
  unlabelled ++ synced

def sigma := 1
def lambda := 30
def slot := 2 * sigma

/-- One certain outcome. -/
def det {W : Type} [Weight W] (u : St → St) : List (W × (St → St)) := [(1, u)]

/-- The bus, for `n` stations. -/
def bus (W : Type) [Weight W] (n : Nat) : List (Cmd W) :=
  (List.range n).flatMap (fun i =>
    [ -- a sender sends (ok: no other message being sent)
      { act := s!"send{i+1}", guard := fun s => s.b == 0, outcomes := fun _ => det fun t => { t with b := 1 } },
      -- a sender sends (bus busy: collision)
      { act := s!"send{i+1}", guard := fun s => (s.b == 1 || s.b == 2) && s.y1 < sigma,
        outcomes := fun _ => det fun t => { t with b := 2 } },
      -- finish sending
      { act := s!"end{i+1}", guard := fun s => s.b == 1, outcomes := fun _ => det fun t => { t with b := 0, y1 := 0 } },
      -- bus busy
      { act := s!"busy{i+1}", guard := fun s => (s.b == 1 || s.b == 2) && s.y1 ≥ sigma,
        outcomes := fun _ => det id } ]) ++
  [ -- collision detected
    { act := "cd", guard := fun s => s.b == 2 && s.y2 ≤ sigma,
      outcomes := fun _ => det fun t => { t with b := 0, y1 := 0, y2 := 0 } },
    -- time passage
    { act := "time", guard := fun s => s.b == 0, outcomes := fun _ => det fun t => { t with y1 := 0 } },
    { act := "time", guard := fun s => s.b == 1,
      outcomes := fun s => det fun t => { t with y1 := min (s.y1 + 1) (sigma + 1) } },
    { act := "time", guard := fun s => s.b == 2 && s.y2 < sigma,
      outcomes := fun s => det fun t => { t with y1 := min (s.y1 + 1) (sigma + 1), y2 := min (s.y2 + 1) (sigma + 1) } } ]

/-- Station `i` (0-based; station i+1 of the model), with backoff limit `k`. -/
def station (W : Type) [Weight W] (k i : Nat) : List (Cmd W) :=
  let st (s : St) := s.s[i]!
  let x (s : St) := s.x[i]!
  let bc (s : St) := s.bc[i]!
  let cd (s : St) := s.cd[i]!
  let upd (t : St) (s' x' : Nat) (bc' : Nat := t.bc[i]!) (cd' : Nat := t.cd[i]!) : St :=
    { t with s := t.s.set! i s', x := t.x.set! i x', bc := t.bc.set! i bc', cd := t.cd.set! i cd' }
  let send := s!"send{i+1}"
  let busy := s!"busy{i+1}"
  [ -- start sending
    { act := send, guard := fun s => st s == 0, outcomes := fun _ => det fun t => upd t 1 0 },
    -- detects the channel busy, so backs off
    { act := busy, guard := fun s => st s == 0,
      outcomes := fun s => det fun t => upd t 2 0 (cd' := min k (cd s + 1)) },
    -- transmitting
    { act := "time", guard := fun s => st s == 1 && x s < lambda,
      outcomes := fun s => det fun t => upd t 1 (min (x s + 1) lambda) },
    { act := s!"end{i+1}", guard := fun s => st s == 1 && x s == lambda, outcomes := fun _ => det fun t => upd t 4 0 },
    -- collision detected
    { act := "cd", guard := fun s => st s == 1,
      outcomes := fun s => det fun t => upd t 2 0 (cd' := min k (cd s + 1)) },
    { act := "cd", guard := fun s => st s != 1, outcomes := fun _ => det id } ] ++
  -- set the backoff: uniform over 0..2^cd−1 slots
  ((List.range k).map fun j =>
    let c := j + 1
    { guard := fun s => st s == 2 && cd s == c,
      outcomes := fun _ => (List.range (2 ^ c)).map fun v =>
        (((1 : W) / Weight.ofNat (2 ^ c)), fun t => upd t 3 (x t) (bc' := v)) }) ++
  [ -- wait until the backoff counter reaches 0, then send again
    { act := "time", guard := fun s => st s == 3 && x s < slot, outcomes := fun s => det fun t => upd t 3 (x s + 1) },
    { act := "time", guard := fun s => st s == 3 && x s == slot && bc s > 0,
      outcomes := fun s => det fun t => upd t 3 1 (bc' := bc s - 1) },
    { act := send, guard := fun s => st s == 3 && x s == slot && bc s == 0, outcomes := fun _ => det fun t => upd t 1 0 },
    { act := busy, guard := fun s => st s == 3 && x s == slot && bc s == 0,
      outcomes := fun s => det fun t => upd t 2 0 (cd' := min k (cd s + 1)) },
    -- once finished nothing matters
    { act := "time", guard := fun s => st s ≥ 4, outcomes := fun s => det fun t => upd t (st s) 0 } ]

/-- The model over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Csma.lean proves. -/
def chainOf (W : Type) [Weight W] (n k : Nat) : ChainOf W St where
  kind := .mdp
  init := [{ b := 0, y1 := 0, y2 := 0, s := .replicate n 0, x := .replicate n 0, bc := .replicate n 0,
             cd := .replicate n 0 }]
  choices := choicesOf (bus W n :: (List.range n).map (station W k))
  key := fun s => s!"{s.b},{s.y1},{s.y2}|" ++ String.intercalate "|" ((List.range s.s.size).map fun i =>
    s!"{s.s[i]!},{s.x[i]!},{s.bc[i]!},{s.cd[i]!}")

abbrev chain (n k : Nat) : Chain St := chainOf Float n k

def allDelivered (s : St) : Bool := s.s.all (· == 4)
def collisionMaxBackoff (k : Nat) (s : St) : Bool :=
  (List.range s.s.size).any fun i => s.cd[i]! == k && s.s[i]! == 1 && s.b == 2
/-- formula min_backoff_after_success -/
def minBackoffAfterSuccess (k : Nat) (s : St) : Nat :=
  (List.range s.s.size).foldl (fun m i => min m (if s.s[i]! == 4 then s.cd[i]! else k + 1)) (k + 1)

def source := "QVBS csma, Storm (exact)"

/-- The five properties, for backoff limit `k`; each reference when QVBS has one. -/
def props (k : Nat) (allMax allMin some_ timeMax timeMin : Option Float) : List (Property St) :=
  [{ name := "all_before_max", prism := "Pmax=? [ !\"collision_max_backoff\" U \"all_delivered\" ]",
     eval := U (fun s => !collisionMaxBackoff k s) allDelivered .max, reference := allMax, source },
   { name := "all_before_min", prism := "Pmin=? [ !\"collision_max_backoff\" U \"all_delivered\" ]",
     eval := U (fun s => !collisionMaxBackoff k s) allDelivered .min, reference := allMin, source },
   { name := "some_before", prism := "Pmin=? [ F min_backoff_after_success<K ]",
     eval := P (fun s => minBackoffAfterSuccess k s < k) .min, reference := some_, source },
   { name := "time_max", prism := "R{\"time\"}max=? [ F \"all_delivered\" ]",
     eval := R allDelivered (fun _ => 0) (fun _ a => if a == "time" then 1 else 0) .max, reference := timeMax, source },
   { name := "time_min", prism := "R{\"time\"}min=? [ F \"all_delivered\" ]",
     eval := R allDelivered (fun _ => 0) (fun _ a => if a == "time" then 1 else 0) .min, reference := timeMin, source }]

/-- The suite's `models` list (csmaN_K.nm), with PRISM's counts from its logs. -/
def models : List Model :=
  [Model.ofChain "mdps/csma" "csma2_2.nm" (chain 2 2)
     (props 2 (some 0.875) (some 0.875) (some 0.5) (some 70.66575976616393) (some 66.99932286267479))
     (some 1038) (some 1282) (choices := some 1054),
   Model.ofChain "mdps/csma" "csma2_4.nm" (chain 2 4)
     (props 4 (some 0.9990234375) (some 0.9990234375) (some 0.984375) (some 78.97127495477508)
       (some 75.6507832907687))
     (some 7958) (some 10594) (choices := some 7988),
   Model.ofChain "mdps/csma" "csma2_6.nm" (chain 2 6)
     (props 6 (some 0.9999995231628418) (some 0.9999995231628418) (some 0.999969482421875)
       (some 89.26394168264682) (some 84.59041297282278))
     (some 66718) (some 93072) (choices := some 66788),
   Model.ofChain "mdps/csma" "csma3_2.nm" (chain 3 2)
     (props 2 (some 0.8596150364756961) (some 0.43496662487687193) (some 0.5859375) (some 105.21135384074029)
       (some 93.62411801295093))
     (some 36850) (some 55862) (choices := some 38456),
   Model.ofChain "mdps/csma" "csma3_4.nm" (chain 3 4)
     (props 4 (some 0.9324469288458124) (some 0.9046914310341796) (some 0.9895225981437074)
       (some 116.81825582998482) (some 107.31147849578353))
     (some 1460287) (some 2396727) (choices := some 1471059) (slow := true),
   Model.ofChain "mdps/csma" "csma3_6.nm" (chain 3 6)
     (props 6 (some 0.9988350900161441) (some 0.9971509368647593) (some 0.9999940257337531) none none)
     (some 84856004) (some 147200984) (choices := some 84988757) (slow := true)
     (note := "QVBS records no time_max or time_min for N=3, K=6"),
   Model.ofChain "mdps/csma" "csma4_2.nm" (chain 4 2)
     (props 2 (some 0.7764601493129573) (some 0.0924505139147953) (some 0.35546875) (some 142.2121690974855)
       (some 124.46349552297544))
     (some 761962) (some 1327068) (choices := some 825504) (slow := true),
   Model.ofChain "mdps/csma" "csma4_4.nm" (chain 4 4)
     (props 4 none none (some 0.9754414320473948) none none)
     (some 133301572) (some 258474290) (choices := some 135347434) (slow := true)
     (note := "QVBS records only some_before for N=4, K=4"),
   Model.ofChain "mdps/csma" "csma4_6.nm" (chain 4 6) (props 6 none none none none none)
     (some 39051159469) (some 81502817431) (choices := some 39167424875) (slow := true)
     (note := "QVBS records no values for N=4, K=6")]

end PrismExamples.Csma
