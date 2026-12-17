import PrismExamples.Model

/-! Transliterated from models/mdps/wlan of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; the IEEE 802.11 wireless LAN protocol's two-way handshake as a digital-clocks model,
Kwiatkowska, Norman and Sproston, PAPM-PROBMIV 2002). Reference values from the Quantitative Verification
Benchmark Set (qcomp.org, CC-BY 4.0), benchmarks/mdp/wlan, computed exactly by Storm.

Two stations each send one packet over a shared medium. A station senses the channel for DIFS, sends, and
waits for an acknowledgement; if the channel is busy, or the packet collided, it backs off: a random slot
count from a contention window doubling with each backoff (up to MAX_BACKOFF doublings), then 16 random
slots of countdown. Timing constants are scaled to slots, and where scaling makes one of two values right
(DIFS 2 or 3, ACK 3 or 4, VULN and SIFS 0 or 1) both are allowed, as the scheduler's choice. wlanM.nm is
MAX_BACKOFF = M; COL bounds the collision counter, and the suite's models all use COL = 0.

How the PRISM constructs are written:
* A state is every variable of every module: the medium's `col`, `c1`, `c2` and each station's `x`, `s`,
  `slot`, `backoff`, `bc`; `key` prints them all. station2 is station1 renamed with `c1` and `c2` (and
  `s1`, `s2`) swapped, so `station i` reads its own channel variable as `c[i]` and the other's as `c[1-i]`.
* A module is a list of guarded commands (`Cmd`): an action (empty when unlabelled), a guard, and outcomes,
  each a probability and an update. An update is a function on states whose new values are computed from the
  old state, so several modules' updates compose in any order, as PRISM's simultaneous assignment does.
* The MDP's choices follow PRISM: each enabled unlabelled command alone; for an action, every module using it
  must have an enabled command, and each combination of one enabled command per module is one choice (the
  product of their outcomes). `send1` and `finish1` are the medium's and station 1's; `time` is the two
  stations' (the medium has none).
* The `formula`s `busy` and `free` are Lean predicates; each reward structure is an action reward function
  (its items summed where several apply, as PRISM does): "time" 50 per `time` step, "cost" by the channel's
  state, "collisions" 1 per `send` onto a busy channel.
* `P>=1 [ F s1=12 & s2=12 ]` is the least probability over all schedulers, with reference 1. -/

namespace PrismExamples.Wlan
open LeanFM.Probabilistic

/-- The medium's collision counter and channel states, then each station's clock, state, slot count,
backoff countdown and backoff counter. -/
structure St where
  col : Nat
  c : Array Nat
  x : Array Nat
  s : Array Nat
  slot : Array Nat
  backoff : Array Nat
  bc : Array Nat
  deriving Inhabited

/-- A guarded command: its action ("" when unlabelled), guard, and outcomes, each a probability and an
update whose new values are read from the old state. -/
structure Cmd where
  act : String := ""
  guard : St → Bool
  outcomes : St → List (Float × (St → St))

/-- PRISM's MDP choices in a state: each enabled unlabelled command alone; for each action, one choice per
combination of one enabled command from every module that uses it (none if one of them has no enabled
command), its outcomes the product of theirs, the modules' updates applied in turn. -/
def choicesOf (mods : List (List Cmd)) : St → List (String × List (Float × St)) :=
  let acts := (mods.flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups
  fun s =>
  let unlabelled := mods.flatMap fun m =>
    (m.filter fun c => c.act == "" && c.guard s).map fun c => ("", (c.outcomes s).map fun (p, u) => (p, u s))
  let synced := acts.flatMap fun a =>
    let enabled := (mods.filter fun m => m.any (·.act == a)).map fun m => m.filter fun c => c.act == a && c.guard s
    let combos := (product (enabled.map (·.map fun c => (1.0, c)))).map (·.2)
    combos.map fun cs =>
      (a, (product (cs.map (·.outcomes s))).map fun (p, us) => (p, us.foldl (fun t u => u t) s))
  unlabelled ++ synced

/-- One certain outcome. -/
def det (u : St → St) : List (Float × (St → St)) := [(1.0, u)]

def ASLOTTIME := 1
def DIFS := 3
def VULN := 1
def TRANS_TIME_MAX := 10
def TRANS_TIME_MIN := 4
def ACK_TO := 6
def ACK := 4
def SIFS := 1
def TIME_MAX := max ACK_TO TRANS_TIME_MAX + 1

def busy (s : St) : Bool := s.c[0]! > 0 || s.c[1]! > 0
def free (s : St) : Bool := s.c[0]! == 0 && s.c[1]! == 0

/-- The medium, with collision bound `col`. -/
def medium (colMax : Nat) : List Cmd :=
  ((List.range 2).flatMap fun i =>
    let o := 1 - i
    [ { act := s!"send{i+1}", guard := fun s => s.c[i]! == 0 && s.c[o]! == 0,
        outcomes := fun _ => det fun t => { t with c := t.c.set! i 1 } },
      { act := s!"send{i+1}", guard := fun s => s.c[i]! == 0 && s.c[o]! > 0,
        outcomes := fun s => det fun t => { t with c := #[2, 2], col := min (s.col + 1) colMax } } ]) ++
  (List.range 2).map fun i =>
    { act := s!"finish{i+1}", guard := fun s => s.c[i]! > 0, outcomes := fun _ => det fun t => { t with c := t.c.set! i 0 } }

/-- Station `i` (0-based), with `maxBackoff` the model's MAX_BACKOFF. -/
def station (maxBackoff i : Nat) : List Cmd :=
  let x (s : St) := s.x[i]!
  let st (s : St) := s.s[i]!
  let c (s : St) := s.c[i]!
  let go (s' x' : Nat) : St → St := fun t => { t with s := t.s.set! i s', x := t.x.set! i x' }
  let tick : St → List (Float × (St → St)) := fun s => det fun t => { t with x := t.x.set! i (min (x s + 1) TIME_MAX) }
  let send := s!"send{i+1}"
  let finish := s!"finish{i+1}"
  [ -- SENSE: let time pass; ready to transmit; channel busy, so wait until free
    { act := "time", guard := fun s => st s == 1 && x s < DIFS && free s, outcomes := tick },
    { guard := fun s => st s == 1 && (x s == DIFS || x s == DIFS - 1), outcomes := fun _ => det (go 8 0) },
    { guard := fun s => st s == 1 && busy s, outcomes := fun _ => det (go 2 0) },
    -- WAIT UNTIL FREE BEFORE SETTING BACKOFF
    { act := "time", guard := fun s => st s == 2 && busy s, outcomes := fun _ => det id },
    { guard := fun s => st s == 2 && free s, outcomes := fun s => det (go 3 (x s)) },
    -- WAIT FOR DIFS THEN SET BACKOFF
    { act := "time", guard := fun s => st s == 3 && x s < DIFS && free s, outcomes := tick },
    { guard := fun s => st s == 3 && busy s, outcomes := fun _ => det (go 2 0) } ] ++
  -- set the slot count, uniform over 0..2^bc−1, and count the backoff
  ((List.range (maxBackoff + 1)).map fun k =>
    { guard := fun s => st s == 3 && (x s == DIFS || x s == DIFS - 1) && s.bc[i]! == k,
      outcomes := fun s => (List.range (2 ^ k)).map fun v => (1.0 / (2 ^ k).toFloat, fun t =>
        { go 4 0 t with slot := t.slot.set! i v, bc := t.bc.set! i (min (s.bc[i]! + 1) maxBackoff) }) }) ++
  [ -- SET BACKOFF: uniform over 0..15
    { guard := fun s => st s == 4,
      outcomes := fun s => (List.range 16).map fun v =>
        (1 / 16, fun t => { go 5 (x s) t with backoff := t.backoff.set! i v }) },
    -- BACKOFF: count down slots while the channel is free
    { act := "time", guard := fun s => st s == 5 && x s < ASLOTTIME && free s, outcomes := tick },
    { guard := fun s => st s == 5 && x s == ASLOTTIME && s.backoff[i]! > 0,
      outcomes := fun s => det fun t => { go 5 0 t with backoff := t.backoff.set! i (s.backoff[i]! - 1) } },
    { guard := fun s => st s == 5 && x s == ASLOTTIME && s.backoff[i]! == 0 && s.slot[i]! > 0,
      outcomes := fun s => det fun t =>
        { go 5 0 t with backoff := t.backoff.set! i 15, slot := t.slot.set! i (s.slot[i]! - 1) } },
    { guard := fun s => st s == 5 && x s == ASLOTTIME && s.backoff[i]! == 0 && s.slot[i]! == 0,
      outcomes := fun _ => det (go 8 0) },
    { guard := fun s => st s == 5 && busy s, outcomes := fun _ => det (go 6 0) },
    -- BACKOFF FROZEN: wait until free, then for DIFS
    { act := "time", guard := fun s => st s == 6 && busy s, outcomes := fun _ => det id },
    { guard := fun s => st s == 6 && free s, outcomes := fun s => det (go 7 (x s)) },
    { act := "time", guard := fun s => st s == 7 && x s < DIFS && free s, outcomes := tick },
    { guard := fun s => st s == 7 && (x s == DIFS || x s == DIFS - 1), outcomes := fun _ => det (go 5 0) },
    { guard := fun s => st s == 7 && busy s, outcomes := fun _ => det (go 6 0) },
    -- VULNERABLE, then TRANSMIT
    { act := "time", guard := fun s => st s == 8 && x s < VULN, outcomes := tick },
    { act := send, guard := fun s => st s == 8 && (x s == VULN || x s == VULN - 1), outcomes := fun _ => det (go 9 0) },
    { act := "time", guard := fun s => st s == 9 && x s < TRANS_TIME_MAX, outcomes := tick },
    { act := finish, guard := fun s => st s == 9 && x s ≥ TRANS_TIME_MIN && c s == 1, outcomes := fun _ => det (go 10 0) },
    { act := finish, guard := fun s => st s == 9 && x s ≥ TRANS_TIME_MIN && c s == 2, outcomes := fun _ => det (go 11 0) },
    -- RECEIVE THE ACK (packet sent correctly)
    { guard := fun s => st s == 10 && c s == 0 && x s == 0 && busy s, outcomes := fun s => det (go 2 (x s)) },
    { act := "time", guard := fun s => st s == 10 && c s == 0 && x s == 0 && free s, outcomes := tick },
    { act := send, guard := fun s => st s == 10 && c s == 0 && (x s == SIFS || (x s == SIFS - 1 && free s)),
      outcomes := fun _ => det (go 10 0) },
    { act := "time", guard := fun s => st s == 10 && c s == 1 && x s < ACK, outcomes := tick },
    { act := finish, guard := fun s => st s == 10 && c s == 1 && (x s == ACK || x s == ACK - 1),
      outcomes := fun _ => det fun t => { go 12 0 t with bc := t.bc.set! i 0 } },
    -- WAIT FOR THE ACK TIMEOUT (packet collided)
    { guard := fun s => st s == 11 && x s == 0 && busy s, outcomes := fun s => det (go 2 (x s)) },
    { act := "time", guard := fun s => st s == 11 && x s == 0 && free s, outcomes := tick },
    { act := "time", guard := fun s => st s == 11 && x s > 0 && x s < ACK_TO, outcomes := tick },
    { guard := fun s => st s == 11 && x s == ACK_TO, outcomes := fun _ => det (go 3 0) },
    -- DONE
    { act := "time", guard := fun s => st s == 12, outcomes := fun _ => det id } ]

/-- wlanM.nm (`maxBackoff` = M) with constant COL. -/
def chain (maxBackoff colMax : Nat) : Chain St where
  kind := .mdp
  init := [{ col := 0, c := #[0, 0], x := #[0, 0], s := #[1, 1], slot := #[0, 0], backoff := #[0, 0], bc := #[0, 0] }]
  choices := choicesOf [medium colMax, station maxBackoff 0, station maxBackoff 1]
  key := fun s => s!"{s.col},{s.c[0]!},{s.c[1]!}" ++ String.join ((List.range 2).map fun i =>
    s!"|{s.x[i]!},{s.s[i]!},{s.slot[i]!},{s.backoff[i]!},{s.bc[i]!}")

def bothSent (s : St) : Bool := s.s[0]! == 12 && s.s[1]! == 12

/-- rewards "collisions": a send onto a busy channel. -/
def collisionsRew (s : St) (a : String) : Float :=
  (if a == "send1" && s.c[0]! == 0 && s.c[1]! > 0 then 1 else 0) +
  (if a == "send2" && s.c[1]! == 0 && s.c[0]! > 0 then 1 else 0)

/-- rewards "time": 50 per time step (a slot is 50 μs). -/
def timeRew (_ : St) (a : String) : Float := if a == "time" then 50 else 0

/-- rewards "cost": per time step, by the channel's state (every item that applies, summed). -/
def costRew (s : St) (a : String) : Float :=
  if a != "time" then 0 else
  let c1 := s.c[0]!
  let c2 := s.c[1]!
  let bcz := s.bc[0]! == 0 && s.bc[1]! == 0
  let bcp := s.bc[0]! > 0 || s.bc[1]! > 0
  [(c1 == 0 && c2 == 0, 50), (c1 + c2 == 1, 50 * 10), (c1 == 1 && c2 == 1, 50 * 20),
   (c1 == 0 && c2 == 2 && bcz, 50 * 10), (c1 == 2 && c2 == 0 && bcz, 50 * 10), (c1 == 2 && c2 == 2 && bcz, 50 * 20),
   (c1 == 0 && c2 == 2 && bcp, 50 * 1000), (c1 == 2 && c2 == 0 && bcp, 50 * 1000),
   (c1 == 2 && c2 == 2 && bcp, 50 * 2000)].foldl (fun acc (g, v) => if g then acc + v else acc) 0

def source := "QVBS wlan, Storm (exact)"

/-- The seven properties with COL = 0. -/
def props (costMax numCollisions timeMax : Float) : List (Property St) :=
  let R' (rew : St → String → Float) (opt : Opt) := R bothSent (fun _ => 0) rew opt
  [{ name := "collisions", prism := "Pmax=? [ F col=COL ]", eval := P (fun s => s.col == 0) .max,
     reference := some 1, source },
   { name := "cost_max", prism := "R{\"cost\"}max=? [ F s1=12 & s2=12 ]", eval := R' costRew .max,
     reference := some costMax, source },
   { name := "cost_min", prism := "R{\"cost\"}min=? [ F s1=12 & s2=12 ]", eval := R' costRew .min,
     reference := some 7625, source },
   { name := "num_collisions", prism := "R{\"collisions\"}max=? [ F s1=12 & s2=12 ]",
     eval := R' collisionsRew .max, reference := some numCollisions, source },
   { name := "sent", prism := "P>=1 [ F s1=12 & s2=12 ] (as Pmin=? [ F s1=12 & s2=12 ], reference 1)",
     eval := P bothSent .min, reference := some 1, source },
   { name := "time_max", prism := "R{\"time\"}max=? [ F s1=12 & s2=12 ]", eval := R' timeRew .max,
     reference := some timeMax, source },
   { name := "time_min", prism := "R{\"time\"}min=? [ F s1=12 & s2=12 ]", eval := R' timeRew .min,
     reference := some 1325, source }]

/-- The suite's `models` list (wlan0.nm .. wlan6.nm, COL=0), with PRISM's counts from its logs. -/
def models : List Model :=
  [Model.ofChain "mdps/wlan" "wlan0.nm" (chain 0 0) (props 28000.956937799045 1.2248803827751196 3791.904761904762)
     (some 2954) (some 5202) (params := "COL=0") (choices := some 3972),
   Model.ofChain "mdps/wlan" "wlan1.nm" (chain 1 0) (props 228206.30718514533 1.202368137782562 3865.1377688172042)
     (some 8625) (some 16196) (params := "COL=0") (choices := some 11356),
   Model.ofChain "mdps/wlan" "wlan2.nm" (chain 2 0) (props 227315.32459918424 1.2014594670294494 3881.809882707493)
     (some 28480) (some 57164) (params := "COL=0") (choices := some 36982),
   Model.ofChain "mdps/wlan" "wlan3.nm" (chain 3 0) (props 227297.17171181348 1.2014396302246033 3883.4219613957)
     (some 96302) (some 204576) (params := "COL=0") (choices := some 123730),
   Model.ofChain "mdps/wlan" "wlan4.nm" (chain 4 0) (props 227297.0264498327 1.2014394056809146 3883.4978474255736)
     (some 345000) (some 762252) (params := "COL=0") (choices := some 440206) (slow := true),
   Model.ofChain "mdps/wlan" "wlan5.nm" (chain 5 0) (props 227297.02701182602 1.2014394043875687 3883.49962540938)
     (some 1295218) (some 2929960) (params := "COL=0") (choices := some 1646074) (slow := true),
   Model.ofChain "mdps/wlan" "wlan6.nm" (chain 6 0) (props 227297.02702975084 1.2014394043838117 3883.499646229621)
     (some 5007548) (some 11475748) (params := "COL=0") (choices := some 6350470) (slow := true)]

end PrismExamples.Wlan
