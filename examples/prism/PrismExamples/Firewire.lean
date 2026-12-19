import PrismExamples.Model

/-! Transliterated from models/mdps/firewire of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the IEEE 1394 FireWire root contention protocol with integer semantics, from
Kwiatkowska, Norman and Sproston, "Probabilistic model checking of deadline properties in the IEEE 1394
FireWire root contention protocol", Formal Aspects of Computing 2003). Reference values from the Quantitative
Verification Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/firewire, instance explicit_timer=false,
computed exactly by Storm.

Two nodes contend to be root of a bus, each joined to the other by a wire. A node in contention picks fast
or slow with probability 1/2 each, waits on its clock, and sends an idle or a request; the wires carry the
messages with a delay. The model is an MDP: time passing and the order of the nodes' moves are the
scheduler's choice. It is done when one node is almost root and the other almost child.

How the PRISM constructs are written:
- The variables of all four modules form one structure `St`, nested by module (`Wire` for w12, y1, y2 and
  w21, z1, z2; `Node` for x1, s1 and x2, s2); `key` renders every variable. Each starts at its range's low
  bound, PRISM's default `init`.
- A command is a `Cmd`: its action label (empty when unlabelled), its guard, and its updates, each a
  probability and a function writing the module's own variables from the old state.
- `wire21 = wire12[...]` and `node2 = node1[...]` renamings are one function per module type, `wire` and
  `node`, taking which fields of `St` are its own (a getter and a setter), the other node's state, and the
  action names it uses.
- `compose` is PRISM's parallel composition: each enabled unlabelled command is one choice; for each action,
  every module that uses it must have an enabled command with it, and each combination of one such command
  per module is one choice, its distribution the product of theirs (`product`).
- `label "done"` is `done`; `rewards "time"` (`[time] true : 1`) and `rewards "time_sending"` are action
  rewards on the choices named `time`.

The property `deadline` (`Pmin=? [ F^{rew{"time"}<=deadline} ... ]`, reward-bounded reachability) is left out:
`LeanFM.Probabilistic` has no reward-bounded reachability. The family's `firewire_dl` and `firewire_impl_dl`
answer the same question with a deadline clock in the model. -/

namespace PrismExamples.Firewire
open LeanFM.Probabilistic

/-- A PRISM command: its action label ("" when unlabelled), guard, and updates, each a probability and a
function from the old state and the state being built to the new one. -/
structure Cmd (W σ : Type) where
  act : String := ""
  guard : σ → Bool
  upd : List (W × (σ → σ → σ))

/-- Every way of picking one element from each list. -/
def combos {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (combos rest).map (x :: ·)

/-- PRISM's parallel composition of modules as an MDP's choices in a state. -/
def compose {W σ : Type} [Weight W] (mods : List (List (Cmd W σ))) : σ → List (String × List (W × σ)) :=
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

/-- wire12's variables: its state w12 and its clocks y1, y2. -/
structure Wire where
  w : Nat := 0
  y1 : Nat := 0
  y2 : Nat := 0
  deriving DecidableEq

/-- node1's variables: its clock x1 and its state s1. -/
structure Node where
  x : Nat := 0
  s : Nat := 0
  deriving DecidableEq

/-- All variables: w12, y1, y2, x1, s1, w21, z1, z2, x2, s2. -/
structure St where
  w12 : Wire := {}
  n1 : Node := {}
  w21 : Wire := {}
  n2 : Node := {}
  deriving DecidableEq

def key (s : St) : String :=
  s!"{s.w12.w},{s.w12.y1},{s.w12.y2},{s.n1.x},{s.n1.s},{s.w21.w},{s.w21.y1},{s.w21.y2},{s.n2.x},{s.n2.s}"

/-- The actions one wire carries: what its sender sends and its receiver receives. -/
structure Labels where
  sndReq : String
  sndAck : String
  sndIdle : String
  recReq : String
  recAck : String
  recIdle : String

def labels12 : Labels :=
  ⟨"snd_req12", "snd_ack12", "snd_idle12", "rec_req12", "rec_ack12", "rec_idle12"⟩
def labels21 : Labels :=
  ⟨"snd_req21", "snd_ack21", "snd_idle21", "rec_req21", "rec_ack21", "rec_idle21"⟩

/-- Module wire12 (and wire21 by renaming): `get`/`set` give its own variables, `L` its actions, `cap`
the clocks' bound (`delay+1`). -/
def wire (W : Type) [Weight W] (get : St → Wire) (set : St → Wire → St) (L : Labels) (delay cap : Nat) :
    List (Cmd W St) :=
  let go (act : String) (g : Wire → Bool) (f : Wire → Wire) : Cmd W St :=
    { act, guard := fun s => g (get s), upd := [(1.0, fun o a => set a (f (get o)))] }
  let to (n : Nat) : Wire → Wire := fun v => { v with w := n }
  let reset (n : Nat) : Wire → Wire := fun _ => { w := n, y1 := 0, y2 := 0 }
  let half (n : Nat) : Wire → Wire := fun v => { v with w := n, y2 := 0 }
  let tick : Wire → Wire := fun v => { v with y1 := min (v.y1 + 1) cap, y2 := min (v.y2 + 1) cap }
  let at_ (n : Nat) (v : Wire) := v.w == n
  [go L.sndReq (at_ 0) (reset 1), go L.sndAck (at_ 0) (reset 3), go L.sndIdle (at_ 0) (reset 5),
   go "time" (at_ 0) id,
   go L.sndReq (at_ 1) id, go L.recReq (at_ 1) (reset 0), go L.sndAck (at_ 1) (half 2),
   go L.sndIdle (at_ 1) (half 8), go "time" (fun v => at_ 1 v && v.y2 < delay) tick,
   go L.sndAck (at_ 2) id, go L.recReq (at_ 2) (to 3), go "time" (fun v => at_ 2 v && v.y1 < delay) tick,
   go L.sndAck (at_ 3) id, go L.recAck (at_ 3) (reset 0), go L.sndIdle (at_ 3) (half 4),
   go L.sndReq (at_ 3) (half 7), go "time" (fun v => at_ 3 v && v.y2 < delay) tick,
   go L.sndIdle (at_ 4) id, go L.recAck (at_ 4) (to 5), go "time" (fun v => at_ 4 v && v.y1 < delay) tick,
   go L.sndIdle (at_ 5) id, go L.recIdle (at_ 5) (reset 0), go L.sndReq (at_ 5) (half 6),
   go L.sndAck (at_ 5) (half 9), go "time" (fun v => at_ 5 v && v.y2 < delay) tick,
   go L.sndReq (at_ 6) id, go L.recIdle (at_ 6) (to 1), go "time" (fun v => at_ 6 v && v.y1 < delay) tick,
   go L.sndReq (at_ 7) id, go L.recAck (at_ 7) (to 1), go "time" (fun v => at_ 7 v && v.y1 < delay) tick,
   go L.sndIdle (at_ 8) id, go L.recReq (at_ 8) (to 5), go "time" (fun v => at_ 8 v && v.y1 < delay) tick,
   go L.sndAck (at_ 9) id, go L.recIdle (at_ 9) (to 3), go "time" (fun v => at_ 9 v && v.y1 < delay) tick]

def rcFastMax : Nat := 85
def rcFastMin : Nat := 76
def rcSlowMax : Nat := 167
def rcSlowMin : Nat := 159
def fast (W : Type) [Weight W] : W := 0.5
def slow (W : Type) [Weight W] : W := 1 - fast W

/-- Module node1 (and node2 by renaming): `get`/`set` give its own variables, `other` the other node's
state, `snd` the wire it sends on and `rec` the wire it receives from. -/
def node (W : Type) [Weight W] (get : St → Node) (set : St → Node → St) (other : St → Nat) (snd rec : Labels) :
    List (Cmd W St) :=
  let cmd (act : String) (g : Node → Bool) (u : List (W × (Node → Node))) : Cmd W St :=
    { act, guard := fun s => g (get s), upd := u.map fun (p, f) => (p, fun o a => set a (f (get o))) }
  let go (act : String) (g : Node → Bool) (f : Node → Node) := cmd act g [(1.0, f)]
  let to (n : Nat) : Node → Node := fun v => { v with s := n }
  let reset (n : Nat) : Node → Node := fun _ => { s := n, x := 0 }
  let tick : Node → Node := fun v => { v with x := min (v.x + 1) 168 }
  let at_ (n : Nat) (v : Node) := v.s == n
  [cmd snd.sndIdle (at_ 0) [(fast W, reset 2), (slow W, reset 3)], go rec.recIdle (at_ 0) (to 1),
   cmd snd.sndIdle (at_ 1) [(fast W, reset 4), (slow W, reset 5)], go rec.recReq (at_ 1) (to 0),
   go rec.recIdle (at_ 2) (to 4), go snd.sndAck (fun v => at_ 2 v && v.x ≥ rcFastMin) (reset 7),
   go "time" (fun v => at_ 2 v && v.x < rcFastMax) tick,
   go rec.recIdle (at_ 3) (to 5), go snd.sndAck (fun v => at_ 3 v && v.x ≥ rcSlowMin) (reset 7),
   go "time" (fun v => at_ 3 v && v.x < rcSlowMax) tick,
   go rec.recReq (at_ 4) (to 2), go snd.sndReq (fun v => at_ 4 v && v.x ≥ rcFastMin) (reset 6),
   go "time" (fun v => at_ 4 v && v.x < rcFastMax) tick,
   go rec.recReq (at_ 5) (to 3), go snd.sndReq (fun v => at_ 5 v && v.x ≥ rcSlowMin) (reset 6),
   go "time" (fun v => at_ 5 v && v.x < rcSlowMax) tick,
   go rec.recReq (at_ 6) (to 0), go rec.recAck (at_ 6) (to 8), go "time" (at_ 6) id,
   { guard := fun s => (get s).s == 7 && other s == 8, upd := [(1.0, fun _ a => a)] },
   { guard := fun s => (get s).s == 8 && other s == 7, upd := [(1.0, fun _ a => a)] },
   go "time" (at_ 7) id, go "time" (at_ 8) id]

/-- The four modules composed; `delay` is the wire's delay. Over any weight type: `chain` (floats) is
checked, and its `Rat` instance is what Proofs/Firewire.lean proves. -/
def chainOf (W : Type) [Weight W] (delay : Nat) : ChainOf W St where
  kind := .mdp
  init := [{}]
  choices := compose
    [wire W (·.w12) (fun s v => { s with w12 := v }) labels12 delay (delay + 1),
     node W (·.n1) (fun s v => { s with n1 := v }) (·.n2.s) labels12 labels21,
     wire W (·.w21) (fun s v => { s with w21 := v }) labels21 delay (delay + 1),
     node W (·.n2) (fun s v => { s with n2 := v }) (·.n1.s) labels21 labels12]
  key := key

abbrev chain (delay : Nat) : Chain St := chainOf Float delay

/-- `label "done"`: one node almost child (8), the other almost root (7). -/
def done (s : St) : Bool := (s.n1.s == 8 && s.n2.s == 7) || (s.n1.s == 7 && s.n2.s == 8)

/-- `rewards "time"`: 1 on each `time` step. -/
def time (_ : St) (a : String) : Float := if a == "time" then 1 else 0

/-- `rewards "time_sending"`: 1 on each `time` step while either wire carries a message. -/
def timeSending (s : St) (a : String) : Float :=
  if a == "time" && (s.w12.w > 0 || s.w21.w > 0) then 1 else 0

def src : String := "QVBS firewire (explicit_timer=false), Storm (exact)"

def props (timeMax timeMin sending : Float) : List (Property St) :=
  [{ name := "elected", prism := "P>=1 [ F \"done\" ] (qualitative: Pmin, reference 1)",
     eval := P done .min, reference := some 1.0, source := src },
   { name := "time_max", prism := "R{\"time\"}max=? [ F \"done\" ]",
     eval := R done (fun _ => 0) time .max, reference := some timeMax, source := src },
   { name := "time_min", prism := "R{\"time\"}min=? [ F \"done\" ]",
     eval := R done (fun _ => 0) time .min, reference := some timeMin, source := src },
   { name := "time_sending", prism := "R{\"time_sending\"}max=? [ F \"done\" ]",
     eval := R done (fun _ => 0) timeSending .max, reference := some sending, source := src }]

def note : String :=
  "deadline (Pmin=? [ F^{rew{\"time\"}<=deadline} ... ]) left out: reward-bounded reachability"

/-- The suite's two models, delay 3 and 36, with PRISM's counts from their logs. -/
def models : List Model :=
  [Model.ofChain "mdps/firewire" "firewire.nm" (chain 3) (props 299 138.25 18) (some 4093) (some 5585)
     (params := "delay=3") (choices := some 5519) (note := note),
   Model.ofChain "mdps/firewire" "firewire.nm" (chain 36) (props 365 138.25 202.25) (some 212268) (some 481792)
     (params := "delay=36") (choices := some 478756) (slow := true) (note := note)]

end PrismExamples.Firewire
