import PrismExamples.Model

/-! Transliterated from models/mdps/consensus of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; Aspnes and Herlihy's randomised consensus protocol, J. Algorithms 1990, as modelled
by Kwiatkowska, Norman and Segala, CAV 2001). Reference values from the Quantitative Verification Benchmark
Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/consensus, computed exactly by Storm.

N processes share a counter, starting at (K+1)·N in the range 0..2(K+1)N. Each process flips a fair coin,
adds 1 to the counter for heads or takes 1 for tails, then reads it: at or below N it decides tails, at or above
2(K+1)N−N it decides heads, otherwise it flips again. Once every process has decided they all loop together on
the action `done`. The scheduler choosing which process moves is the MDP's nondeterminism.

How the PRISM constructs are written:
* A state is every variable of every module: the global `counter` and each process's `pc` and `coin`, kept
  in a structure; `key` prints them all.
* A module is a list of guarded commands (`Cmd`): an action (empty when unlabelled), a guard, and outcomes,
  each a probability and an update. An update is a function on states whose new values are computed from the
  old state, so several modules' updates compose in any order, as PRISM's simultaneous assignment does.
* The MDP's choices in a state follow PRISM: each enabled unlabelled command is one choice; for an action,
  every module using it must have an enabled command, and each combination of one enabled command per module
  is one choice whose outcomes are the product of theirs. Here only `done` synchronises (all N processes).
* `label`s are Lean predicates; the reward structure "steps" (`true : 1`) is a state reward of 1.
* `P>=1 [ F "finished" ]` is the least probability of finishing over all schedulers, with reference 1. -/

namespace PrismExamples.Consensus
open LeanFM.Probabilistic

/-- The global counter and each process's program counter and local coin. -/
structure St where
  counter : Nat
  pc : Array Nat
  coin : Array Nat
  deriving Inhabited, DecidableEq

/-- A guarded command: its action ("" when unlabelled), guard, and outcomes, each a probability and an
update whose new values are read from the old state. -/
structure Cmd (W : Type) where
  act : String := ""
  guard : St → Bool
  outcomes : St → List (W × (St → St))

/-- process1 of coinN.nm, renamed to process `i` (0-based); `range`, `left` and `right` are the model's
constants. -/
def process (W : Type) [Weight W] (n k i : Nat) : List (Cmd W) :=
  let range := 2 * (k + 1) * n
  let left := n
  let right := 2 * (k + 1) * n - n
  let set (t : St) (pc coin : Nat) : St := { t with pc := t.pc.set! i pc, coin := t.coin.set! i coin }
  [ -- flip coin
    { guard := fun s => s.pc[i]! == 0,
      outcomes := fun _ => [(0.5, fun t => set t 1 0), (0.5, fun t => set t 1 1)] },
    -- write tails −1 (resetting the coin)
    { guard := fun s => s.pc[i]! == 1 && s.coin[i]! == 0 && s.counter > 0,
      outcomes := fun s => [(1.0, fun t => { set t 2 0 with counter := s.counter - 1 })] },
    -- write heads +1 (resetting the coin)
    { guard := fun s => s.pc[i]! == 1 && s.coin[i]! == 1 && s.counter < range,
      outcomes := fun s => [(1.0, fun t => { set t 2 0 with counter := s.counter + 1 })] },
    -- decide tails
    { guard := fun s => s.pc[i]! == 2 && s.counter ≤ left, outcomes := fun _ => [(1.0, fun t => set t 3 0)] },
    -- decide heads
    { guard := fun s => s.pc[i]! == 2 && s.counter ≥ right, outcomes := fun _ => [(1.0, fun t => set t 3 1)] },
    -- flip again
    { guard := fun s => s.pc[i]! == 2 && s.counter > left && s.counter < right,
      outcomes := fun s => [(1.0, fun t => set t 0 s.coin[i]!)] },
    -- all loop together when done
    { act := "done", guard := fun s => s.pc[i]! == 3, outcomes := fun _ => [(1.0, id)] } ]

/-- PRISM's MDP choices in a state: each enabled unlabelled command alone; for each action, one choice per
combination of one enabled command from every module that uses it (none if one of them has no enabled
command), its outcomes the product of theirs, the modules' updates applied in turn. -/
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

/-- The model over any weight type: `chain` (floats) is checked, and its `Rat` instance is what
Proofs/Consensus.lean proves. -/
def chainOf (W : Type) [Weight W] (n k : Nat) : ChainOf W St where
  kind := .mdp
  init := [{ counter := (k + 1) * n, pc := .replicate n 0, coin := .replicate n 0 }]
  choices := choicesOf ((List.range n).map (process W n k))
  key := fun s => toString s.counter ++ "|" ++ String.intercalate "," ((List.range s.pc.size).map fun i =>
    s!"{s.pc[i]!}{s.coin[i]!}")

abbrev chain (n k : Nat) : Chain St := chainOf Float n k

def finished (s : St) : Bool := s.pc.all (· == 3)
def allCoinsEqual1 (s : St) : Bool := s.coin.all (· == 1)
def agree (s : St) : Bool := s.coin.all (· == s.coin[0]!)

def source := "QVBS consensus, Storm (exact)"

def props (c2 disagree stepsMax stepsMin : Float) : List (Property St) :=
  [{ name := "c1", prism := "P>=1 [ F \"finished\" ] (as Pmin=? [ F \"finished\" ], reference 1)",
     eval := P finished .min, reference := some 1.0, source },
   { name := "c2", prism := "Pmin=? [ F \"finished\"&\"all_coins_equal_1\" ]",
     eval := P (fun s => finished s && allCoinsEqual1 s) .min, reference := some c2, source },
   { name := "disagree", prism := "Pmax=? [ F \"finished\"&!\"agree\" ]",
     eval := P (fun s => finished s && !agree s) .max, reference := some disagree, source },
   { name := "steps_max", prism := "R{\"steps\"}max=? [ F \"finished\" ]",
     eval := R finished (fun _ => 1) (opt := .max), reference := some stepsMax, source },
   { name := "steps_min", prism := "R{\"steps\"}min=? [ F \"finished\" ]",
     eval := R finished (fun _ => 1) (opt := .min), reference := some stepsMin, source }]

/-- The suite's `models` list, with PRISM's counts from its logs. -/
def models : List Model :=
  [Model.ofChain "mdps/consensus" "coin2.nm" (chain 2 2) (props 0.3828125 0.10833333333333334 75 48)
     (some 272) (some 492) (params := "K=2") (choices := some 400),
   Model.ofChain "mdps/consensus" "coin2.nm" (chain 2 4) (props 0.437744140625 0.06151960784313725 243 192)
     (some 528) (some 972) (params := "K=4") (choices := some 784),
   Model.ofChain "mdps/consensus" "coin2.nm" (chain 2 8) (props 0.4687504768371582 0.031246185244525826 867 768)
     (some 1040) (some 1932) (params := "K=8") (choices := some 1552),
   Model.ofChain "mdps/consensus" "coin2.nm" (chain 2 16)
     (props 0.484375000003638 0.015624999941792339 3267 3072)
     (some 2064) (some 3852) (params := "K=16") (choices := some 3088),
   Model.ofChain "mdps/consensus" "coin4.nm" (chain 4 2) (props 0.3173828125 0.29443185428958624 363 192)
     (some 22656) (some 75232) (params := "K=2") (choices := some 60544),
   Model.ofChain "mdps/consensus" "coin4.nm" (chain 4 4)
     (props 0.40627527236938477 0.15607306398806395 1083 768)
     (some 43136) (some 144352) (params := "K=4") (choices := some 115840)]

end PrismExamples.Consensus
