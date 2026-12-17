import PrismExamples.Model

/-! Transliterated from models/mdps/firewire_impl_dl of github.com/prismmodelchecker/prism-benchmarks (CC-BY
4.0, the PRISM benchmark suite; the full IEEE 1394 FireWire root contention protocol with integer semantics
and a global timer for deadline properties, from Kwiatkowska, Norman and Sproston, "Probabilistic model
checking of deadline properties in the IEEE 1394 FireWire root contention protocol", Formal Aspects of
Computing 2003). Reference values from the Quantitative Verification Benchmark Set (qcomp.org, CC-BY 4.0),
benchmarks/mdp/firewire, instance explicit_timer=true, computed exactly by Storm: a variant of this model
with a global clock `t` and the property `Pmin=? [ F "done" & t<=deadline ]`, the same question (its state
count differs: 82,979 against 80,980 here for delay=3, deadline=200).

Two nodes contend to be root of a bus, each joined to the other by a wire. A node in contention picks fast
or slow with probability 1/2 each, waits on its clock, and sends an idle or a request; the wires carry the
messages with a delay. The model is an MDP: time passing and the order of the nodes' moves are the
scheduler's choice. A fifth module, `timer`, counts global time `t` on every `time` step up to `deadline`;
there time stops, and only an unlabelled self-loop of the timer is left besides the untimed moves.
`deadline` is the least probability, over the schedulers, of electing a root before then.

How the PRISM constructs are written:
- The variables of all five modules form one structure `St`, nested by module (`Wire` for w12, y1, y2 and
  w21, z1, z2; `Node` for x1, s1 and x2, s2; then t); `key` renders every variable. Each starts at its
  range's low bound, PRISM's default `init`.
- A command is a `Cmd`: its action label (empty when unlabelled), its guard, and its updates, each a
  probability and a function writing the module's own variables from the old state.
- `wire21 = wire12[...]` and `node2 = node1[...]` renamings are one function per module type, `wire` and
  `node`, taking which fields of `St` are its own (a getter and a setter), the other node's state, and the
  action names it uses.
- `compose` is PRISM's parallel composition: each enabled unlabelled command is one choice; for each action,
  every module that uses it must have an enabled command with it, and each combination of one such command
  per module is one choice, its distribution the product of theirs (`product`). `time` is shared by all five
  modules, so the timer blocks it at the deadline.
- The wires' clocks range over [0..37] here (`min(y1+1,37)`), not [0..delay+1] as in `firewire`. -/

namespace PrismExamples.FirewireImplDl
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

/-- wire12's variables: its state w12 and its clocks y1, y2. -/
structure Wire where
  w : Nat := 0
  y1 : Nat := 0
  y2 : Nat := 0

/-- node1's variables: its clock x1 and its state s1. -/
structure Node where
  x : Nat := 0
  s : Nat := 0

/-- All variables: w12, y1, y2, x1, s1, w21, z1, z2, x2, s2, t. -/
structure St where
  w12 : Wire := {}
  n1 : Node := {}
  w21 : Wire := {}
  n2 : Node := {}
  t : Nat := 0

def key (s : St) : String :=
  s!"{s.w12.w},{s.w12.y1},{s.w12.y2},{s.n1.x},{s.n1.s},{s.w21.w},{s.w21.y1},{s.w21.y2},{s.n2.x},{s.n2.s},{s.t}"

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
the clocks' bound (37). -/
def wire (get : St → Wire) (set : St → Wire → St) (L : Labels) (delay cap : Nat) : List (Cmd St) :=
  let go (act : String) (g : Wire → Bool) (f : Wire → Wire) : Cmd St :=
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
def fast : Float := 0.5
def slow : Float := 1 - fast

/-- Module node1 (and node2 by renaming): `get`/`set` give its own variables, `other` the other node's
state, `snd` the wire it sends on and `rec` the wire it receives from. -/
def node (get : St → Node) (set : St → Node → St) (other : St → Nat) (snd rec : Labels) : List (Cmd St) :=
  let cmd (act : String) (g : Node → Bool) (u : List (Float × (Node → Node))) : Cmd St :=
    { act, guard := fun s => g (get s), upd := u.map fun (p, f) => (p, fun o a => set a (f (get o))) }
  let go (act : String) (g : Node → Bool) (f : Node → Node) := cmd act g [(1.0, f)]
  let to (n : Nat) : Node → Node := fun v => { v with s := n }
  let reset (n : Nat) : Node → Node := fun _ => { s := n, x := 0 }
  let tick : Node → Node := fun v => { v with x := min (v.x + 1) 168 }
  let at_ (n : Nat) (v : Node) := v.s == n
  [cmd snd.sndIdle (at_ 0) [(fast, reset 2), (slow, reset 3)], go rec.recIdle (at_ 0) (to 1),
   cmd snd.sndIdle (at_ 1) [(fast, reset 4), (slow, reset 5)], go rec.recReq (at_ 1) (to 0),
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

/-- Module timer: global time t counts `time` steps up to the deadline, then loops alone. -/
def timer (deadline : Nat) : List (Cmd St) :=
  [{ act := "time", guard := fun s => s.t < deadline,
     upd := [(1.0, fun o a => { a with t := min (o.t + 1) (deadline + 1) })] },
   { guard := fun s => s.t ≥ deadline, upd := [(1.0, fun _ a => a)] }]

/-- The five modules composed; `delay` is the wire's delay. -/
def chain (delay deadline : Nat) : Chain St where
  kind := .mdp
  init := [{}]
  choices := compose
    [wire (·.w12) (fun s v => { s with w12 := v }) labels12 delay 37,
     node (·.n1) (fun s v => { s with n1 := v }) (·.n2.s) labels12 labels21,
     wire (·.w21) (fun s v => { s with w21 := v }) labels21 delay 37,
     node (·.n2) (fun s v => { s with n2 := v }) (·.n1.s) labels21 labels12,
     timer deadline]
  key := key

/-- One node almost child (8), the other almost root (7). -/
def done (s : St) : Bool := (s.n1.s == 8 && s.n2.s == 7) || (s.n1.s == 7 && s.n2.s == 8)

def src : String := "QVBS firewire (explicit_timer=true, the property's t<=deadline the timer here), Storm (exact)"

def deadlineProp (ref : Option Float) : Property St :=
  { name := "deadline", prism := "Pmin=? [ F ((s1=8) & (s2=7)) | ((s1=7) & (s2=8)) ]", eval := P done .min,
    reference := ref, source := if ref.isSome then src else "" }

def model (delay deadline : Nat) (ref : Option Float) (states transitions choices : Nat) (note := "") : Model :=
  Model.ofChain "mdps/firewire_impl_dl" "firewire_impl_dl.nm" (chain delay deadline) [deadlineProp ref]
    (some states) (some transitions) (params := s!"delay={delay},deadline={deadline}") (choices := some choices)
    (slow := states > 100000 || transitions > 1000000) (note := note)

def tooLarge : String := "over the build's limit of 5,000,000 states"

/-- The suite's eight models, with PRISM's counts from their logs. -/
def models : List Model :=
  [model 3 200 (some 0.5) 80980 113242 111036,
   model 3 400 (some 0.78125) 434364 594887 586047,
   model 3 600 (some 0.931640625) 1093658 1504347 1483807,
   model 3 800 (some 0.975494384765625) 1915291 2626957 2593217,
   model 36 200 (some 0) 6719773 15306501 15195971 (note := tooLarge),
   model 36 400 (some 0.625) 44366235 100933951 100277667 (note := tooLarge),
   model 36 600 none 86813479 197277287 196013803 (note := tooLarge ++ "; QVBS records no value"),
   model 36 800 none 129267079 293635687 291765003 (note := tooLarge ++ "; QVBS records no value")]

end PrismExamples.FirewireImplDl
