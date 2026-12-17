import PrismExamples.Model

/-! Transliterated from models/mdps/wlan_dl of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; the IEEE 802.11 wireless LAN protocol with two stations and a deadline timer, from
Kwiatkowska, Norman and Sproston, "Probabilistic model checking of the IEEE 802.11 wireless local area
network protocol", PAPM/PROBMIV 2002). Reference values from the Quantitative Verification Benchmark Set
(qcomp.org, CC-BY 4.0), benchmarks/mdp/wlan_dl, computed exactly by Storm.

Two stations share one medium. A station senses the channel, and when it is busy, or after a collision,
backs off: it picks a slot uniformly at random from a window that doubles with each retry (up to
`MAX_BACKOFF` doublings, the number in the file name, `wlan_dl0` to `wlan_dl6`) and a backoff count from
0..15, counting both down while the channel is free. Messages sent at once are garbled; a station that sent
correctly waits for an acknowledgement. A timer counts time steps up to `deadline`, after which time stops.
The model is an MDP: the scheduler picks among the commands enabled (the timing nondeterminism of DIFS,
VULN, ACK and SIFS). `deadline` is the least probability, over the schedulers, that both stations send
correctly before the deadline.

How the PRISM constructs are written:
- The variables of all four modules form one structure `St`: the medium's c1, c2, then each station's x, s,
  slot, backoff, bc (`Station`), then the timer's t; `key` renders every variable. Each starts at its
  range's low bound, PRISM's default `init` (so s1 and s2 start at 1).
- `formula busy` and `formula free` are Lean functions of the state.
- A command is a `Cmd`: its action label (empty when unlabelled), its guard, and its updates, each a
  probability and a function writing the module's own variables from the old state.
- `station2 = station1[...]` is one function `station` taking which fields of `St` are its own (a getter
  and a setter), its channel variable (c1 or c2), and its actions (`send1`/`finish1` or `send2`/`finish2`).
  The six files differ only in `MAX_BACKOFF`, the argument `maxBackoff`: its `backoff counter k` commands
  for k = 0..MAX_BACKOFF pick slot uniformly from 0..2^k-1.
- `compose` is PRISM's parallel composition: each enabled unlabelled command is one choice; for each action,
  every module that uses it must have an enabled command with it, and each combination of one such command
  per module is one choice, its distribution the product of theirs (`product`). `send1` and `finish1` join
  station 1 with the medium; `time` joins both stations with the timer. -/

namespace PrismExamples.WlanDl
open LeanFM.Probabilistic

/-- A PRISM command: its action label ("" when unlabelled), guard, and updates, each a probability and a
function from the old state and the state being built to the new one. -/
structure Cmd (σ : Type) where
  act : String := ""
  guard : σ → Bool
  upd : List (Float × (σ → σ → σ))

/-- Every way of picking one element from each list. -/
def combos {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (combos rest).map (x :: ·)

/-- PRISM's parallel composition of modules as an MDP's choices in a state. -/
def compose {σ : Type} (mods : List (List (Cmd σ))) : σ → List (String × List (Float × σ)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  -- each action with, per module using it, that module's commands labelled with it
  let users := acts.map fun a => (a, (mods.filter (·.any (·.act == a))).map (·.filter (·.act == a)))
  let unlabelled := mods.flatMap (·.filter (·.act == ""))
  fun s =>
    let alone := (unlabelled.filter (·.guard s)).map fun c => ("", c.upd.map fun (p, f) => (p, f s s))
    let synced := users.flatMap fun (a, ms) =>
      let parts := ms.map (·.filter (·.guard s))
      if parts.any (·.isEmpty) then [] else
      (combos parts).map fun cs =>
        (a, (product (cs.map (·.upd))).map fun (p, fs) => (p, fs.foldl (fun acc f => f s acc) s))
    alone ++ synced

/-- Station 1's variables: its clock x1, state s1 (1..12), slot1, backoff1 and backoff counter bc1. -/
structure Station where
  x : Nat := 0
  s : Nat := 1
  slot : Nat := 0
  backoff : Nat := 0
  bc : Nat := 0

/-- All variables: c1, c2, station 1's, station 2's, and t. -/
structure St where
  c1 : Nat := 0
  c2 : Nat := 0
  st1 : Station := {}
  st2 : Station := {}
  t : Nat := 0

def key (s : St) : String :=
  let st (v : Station) := s!"{v.x},{v.s},{v.slot},{v.backoff},{v.bc}"
  s!"{s.c1},{s.c2},{st s.st1},{st s.st2},{s.t}"

/-- `formula busy` and `formula free`. -/
def busy (s : St) : Bool := s.c1 > 0 || s.c2 > 0
def free (s : St) : Bool := s.c1 == 0 && s.c2 == 0

-- the timing constants
def ASLOTTIME : Nat := 1
def DIFS : Nat := 3
def VULN : Nat := 1
def TRANS_TIME_MAX : Nat := 10
def TRANS_TIME_MIN : Nat := 4
def ACK_TO : Nat := 6
def ACK : Nat := 4
def SIFS : Nat := 1
def TIME_MAX : Nat := max ACK_TO TRANS_TIME_MAX + 1

/-- Module medium: what each station's message is (0 none, 1 correct, 2 garbled). -/
def medium : List (Cmd St) :=
  [{ act := "send1", guard := fun s => s.c1 == 0 && s.c2 == 0, upd := [(1.0, fun _ a => { a with c1 := 1 })] },
   { act := "send2", guard := fun s => s.c2 == 0 && s.c1 == 0, upd := [(1.0, fun _ a => { a with c2 := 1 })] },
   { act := "send1", guard := fun s => s.c1 == 0 && s.c2 > 0,
     upd := [(1.0, fun _ a => { a with c1 := 2, c2 := 2 })] },
   { act := "send2", guard := fun s => s.c2 == 0 && s.c1 > 0,
     upd := [(1.0, fun _ a => { a with c1 := 2, c2 := 2 })] },
   { act := "finish1", guard := fun s => s.c1 > 0, upd := [(1.0, fun _ a => { a with c1 := 0 })] },
   { act := "finish2", guard := fun s => s.c2 > 0, upd := [(1.0, fun _ a => { a with c2 := 0 })] }]

/-- Module station1 (and station2 by renaming): `get`/`set` give its own variables, `c` its channel
variable, `send` and `finish` its actions, `maxBackoff` the constant MAX_BACKOFF. -/
def station (get : St → Station) (set : St → Station → St) (c : St → Nat) (send finish : String)
    (maxBackoff : Nat) : List (Cmd St) :=
  let cmd (act : String) (g : St → Station → Bool) (u : List (Float × (Station → Station))) : Cmd St :=
    { act, guard := fun s => g s (get s), upd := u.map fun (p, f) => (p, fun o a => set a (f (get o))) }
  let go (act : String) (g : St → Station → Bool) (f : Station → Station) := cmd act g [(1.0, f)]
  let tick : Station → Station := fun v => { v with x := min (v.x + 1) TIME_MAX }
  let to (n : Nat) : Station → Station := fun v => { v with s := n }
  let reset (n : Nat) : Station → Station := fun v => { v with s := n, x := 0 }
  let at_ (n : Nat) (v : Station) := v.s == n
  let difs (v : Station) := v.x == DIFS || v.x + 1 == DIFS
  -- backoff counter k: slot uniformly from 0..2^k-1
  let setSlot := (List.range (maxBackoff + 1)).map fun k =>
    let n := 2 ^ k
    cmd "" (fun _ v => at_ 3 v && difs v && v.bc == k)
      ((List.range n).map fun i => (1.0 / n.toFloat,
        fun v => { v with s := 4, x := 0, slot := i, bc := min (v.bc + 1) maxBackoff }))
  -- sense
  [go "time" (fun s v => at_ 1 v && v.x < DIFS && free s) tick,
   go "" (fun _ v => at_ 1 v && difs v) (reset 8),
   go "" (fun s v => at_ 1 v && busy s) (reset 2),
  -- wait until free before setting backoff
   go "time" (fun s v => at_ 2 v && busy s) id,
   go "" (fun s v => at_ 2 v && free s) (to 3),
  -- wait for DIFS then set backoff
   go "time" (fun s v => at_ 3 v && v.x < DIFS && free s) tick,
   go "" (fun s v => at_ 3 v && busy s) (reset 2)] ++ setSlot ++
  -- set backoff
  [cmd "" (fun _ v => at_ 4 v) ((List.range 16).map fun i => (1.0 / 16.0, fun v => { v with s := 5, backoff := i })),
  -- backoff
   go "time" (fun s v => at_ 5 v && v.x < ASLOTTIME && free s) tick,
   go "" (fun _ v => at_ 5 v && v.x == ASLOTTIME && v.backoff > 0)
     (fun v => { v with x := 0, backoff := v.backoff - 1 }),
   go "" (fun _ v => at_ 5 v && v.x == ASLOTTIME && v.backoff == 0 && v.slot > 0)
     (fun v => { v with x := 0, backoff := 15, slot := v.slot - 1 }),
   go "" (fun _ v => at_ 5 v && v.x == ASLOTTIME && v.backoff == 0 && v.slot == 0) (reset 8),
   go "" (fun s v => at_ 5 v && busy s) (reset 6),
  -- wait until free in backoff
   go "time" (fun s v => at_ 6 v && busy s) id,
   go "" (fun s v => at_ 6 v && free s) (to 7),
  -- wait for DIFS then resume backoff
   go "time" (fun s v => at_ 7 v && v.x < DIFS && free s) tick,
   go "" (fun _ v => at_ 7 v && difs v) (reset 5),
   go "" (fun s v => at_ 7 v && busy s) (reset 6),
  -- vulnerable
   go "time" (fun _ v => at_ 8 v && v.x < VULN) tick,
   go send (fun _ v => at_ 8 v && (v.x == VULN || v.x + 1 == VULN)) (reset 9),
  -- transmit
   go "time" (fun _ v => at_ 9 v && v.x < TRANS_TIME_MAX) tick,
   go finish (fun s v => at_ 9 v && v.x ≥ TRANS_TIME_MIN && c s == 1) (reset 10),
   go finish (fun s v => at_ 9 v && v.x ≥ TRANS_TIME_MIN && c s == 2) (reset 11),
  -- wait for SIFS then for the ACK
   go "" (fun s v => at_ 10 v && c s == 0 && v.x == 0 && busy s) (to 2),
   go "time" (fun s v => at_ 10 v && c s == 0 && v.x == 0 && free s) tick,
   go send (fun s v => at_ 10 v && c s == 0 && (v.x == SIFS || (v.x + 1 == SIFS && free s))) (reset 10),
   go "time" (fun s v => at_ 10 v && c s == 1 && v.x < ACK) tick,
   go finish (fun s v => at_ 10 v && c s == 1 && (v.x == ACK || v.x + 1 == ACK))
     (fun v => { v with s := 12, x := 0, bc := 0 }),
  -- wait for ACK_TO
   go "" (fun s v => at_ 11 v && v.x == 0 && busy s) (to 2),
   go "time" (fun s v => at_ 11 v && v.x == 0 && free s) tick,
   go "time" (fun _ v => at_ 11 v && v.x > 0 && v.x < ACK_TO) tick,
   go "" (fun _ v => at_ 11 v && v.x == ACK_TO) (reset 3),
  -- done
   go "time" (fun _ v => at_ 12 v) id]

/-- Module timer: global time t counts `time` steps up to the deadline, then loops alone. -/
def timer (deadline : Nat) : List (Cmd St) :=
  [{ act := "time", guard := fun s => s.t < deadline,
     upd := [(1.0, fun o a => { a with t := min (o.t + 1) deadline })] },
   { guard := fun s => s.t ≥ deadline, upd := [(1.0, fun _ a => a)] }]

/-- The four modules composed: `maxBackoff` is the file's MAX_BACKOFF, `deadline` the constant. -/
def chain (maxBackoff deadline : Nat) : Chain St where
  kind := .mdp
  init := [{}]
  choices := compose
    [medium,
     station (·.st1) (fun s v => { s with st1 := v }) (·.c1) "send1" "finish1" maxBackoff,
     station (·.st2) (fun s v => { s with st2 := v }) (·.c2) "send2" "finish2" maxBackoff,
     timer deadline]
  key := key

def src : String := "QVBS wlan_dl, Storm (exact)"

def deadlineProp : Property St :=
  { name := "deadline", prism := "Pmin=? [ F s1=12 & s2=12 ]",
    eval := P (fun s => s.st1.s == 12 && s.st2.s == 12) .min, reference := some 0.81640625, source := src }

def model (k : Nat) (states transitions choices : Nat) (note := "") : Model :=
  Model.ofChain "mdps/wlan_dl" s!"wlan_dl{k}.nm" (chain k 80) [deadlineProp] (some states) (some transitions)
    (params := "deadline=80") (choices := some choices) (slow := true) (note := note)

def tooLarge : String := "over the build's limit of 5,000,000 states"

/-- The suite's seven models, MAX_BACKOFF 0 to 6, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 0 189703 333804 254964,
   model 1 450627 861993 594769,
   model 2 1148419 2337156 1498262,
   model 3 3041883 6453832 3951870,
   model 4 6959410 15393621 9075959 (note := tooLarge),
   model 5 9633089 22033878 13017822 (note := tooLarge),
   model 6 10131465 23343048 13817232 (note := tooLarge)]

end PrismExamples.WlanDl
