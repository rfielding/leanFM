import PrismExamples.Model

/-! Transliterated from models/mdps/zeroconf_dl of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0,
the PRISM benchmark suite; the IPv4 Zeroconf protocol as a digital-clocks model with a deadline, Kwiatkowska,
Norman, Parker and Sproston, FORMATS 2003). Reference values from the Quantitative Verification Benchmark Set
(qcomp.org, CC-BY 4.0), benchmarks/mdp/zeroconf_dl, computed exactly by Storm.

The zeroconf model (Zeroconf.lean, repeated here so that this file stands alone) with a third module, a timer
`t` counting time steps up to `deadline + 1`, set there at once when the host starts using an address (the
timer's own action `done`). The questions: the most and the least probability, over the schedulers, that the
deadline passes before the host uses a fresh address. Once `t` passes the deadline the timer allows no `time`
step, so many states have no enabled command; PRISM and `build` both give them a self-loop.

One concrete host picks an IP address at random when N other hosts already hold addresses (picking one in
use with probability N/65024), sends K probes and waits; a reply carrying its address sends it back to pick
again. The environment holds the host's output buffer (up to 8 messages, each tagged with an abstract address:
0 an old one, 1 one in use, 2 a fresh one), the messages the other hosts will send it, and the medium, which
loses a message with probability 0.1. With `reset` the host's buffer is emptied when it reconfigures.

How the PRISM constructs are written:
* A state is every variable of the three modules (`b_ip0..b_ip7` as an array); `key` prints them all.
* A module is a list of guarded commands (`Cmd`): an action (empty when unlabelled), a guard, and outcomes,
  each a probability and an update. An update is a function on states whose new values are computed from the
  old state (the environment's `send` reads the host's `ip`), so the modules' updates compose in any order,
  as PRISM's simultaneous assignment does.
* The MDP's choices follow PRISM: each enabled unlabelled command alone; for an action, every module using it
  must have an enabled command, and each combination of one enabled command per module is one choice (the
  product of their outcomes). `time` is all three modules'; `done` only the timer's, so it moves alone.
* The constants `reset`, `N`, `K` and `deadline` are arguments of `chain`; `old` and `new` are computed from
  `N` as PRISM does, in double precision.
* An until `c U b` is the probability of reaching `b` in the model where the states satisfying neither `c`
  nor `b` are made absorbing (`U` in Model.lean, the checker's `untilProb`). -/

namespace PrismExamples.ZeroconfDl
open LeanFM.Probabilistic

/-- The environment's variables, the host's, then the timer's. -/
structure St where
  /-- b_ip0..b_ip7: the address of each message in the host's buffer -/
  bip : Array Nat
  n : Nat
  n0 : Nat
  n1 : Nat
  b : Nat
  z : Nat
  ipMess : Nat
  x : Nat
  y : Nat
  coll : Nat
  probes : Nat
  mess : Nat
  defend : Nat
  ip : Nat
  l : Nat
  /-- the timer -/
  t : Nat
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

def loss : Float := 0.1
def LONGWAIT := 60
def DEFEND := 10
def TIME_MAX_X := 60
def MAXCOLL := 10
def B0 := 20
def B1 := 8

/-- The buffer shifted down one place, b_ip7 cleared. -/
def shift (bip : Array Nat) : Array Nat := (bip.extract 1 8).push 0

/-- The environment: the host's output buffer, the other hosts' messages, and the medium. -/
def environment (reset : Bool) : List Cmd :=
  [ -- reconfiguration: every message now carries an old address
    { act := "reset", guard := fun _ => true,
      outcomes := fun s => det fun t =>
        { t with n1 := 0, n0 := min B0 (s.n0 + s.n1), ipMess := 0, n := (if reset then 0 else s.n),
                 bip := .replicate 8 0 } },
    -- time passage (only with no message to send, or while sending one)
    { act := "time", guard := fun s => s.l > 0 && s.b == 0 && s.n == 0 && s.n0 == 0 && s.n1 == 0,
      outcomes := fun _ => det id },
    { act := "time", guard := fun s => s.l > 0 && s.b > 0 && s.z < 1,
      outcomes := fun s => det fun t => { t with z := min (s.z + 1) 1 } } ] ++
  -- take a message to send, tagged with the host's address
  ((List.range 8).map fun j =>
    { act := "send", guard := fun s => s.l > 0 && s.n == j,
      outcomes := fun s => det fun t => { t with bip := t.bip.set! j s.ip, n := s.n + 1 } }) ++
  [ -- buffer full: the message is lost
    { act := "send", guard := fun s => s.l > 0 && s.n == 8, outcomes := fun _ => det id },
    -- start sending a message from the host
    { guard := fun s => s.l > 0 && s.b == 0 && s.n > 0,
      outcomes := fun s =>
        [(1 - loss, fun t => { t with b := 1, ipMess := s.bip[0]!, n := s.n - 1, bip := shift s.bip }),
         (loss, fun t => { t with n := s.n - 1, bip := shift s.bip })] },
    -- start sending a message to the host (a different address, then the same)
    { guard := fun s => s.l > 0 && s.b == 0 && s.n0 > 0,
      outcomes := fun s => [(1 - loss, fun t => { t with b := 2, ipMess := 0, n0 := s.n0 - 1 }),
                            (loss, fun t => { t with n0 := s.n0 - 1 })] },
    { guard := fun s => s.l > 0 && s.b == 0 && s.n1 > 0,
      outcomes := fun s => [(1 - loss, fun t => { t with b := 2, ipMess := 1, n1 := s.n1 - 1 }),
                            (loss, fun t => { t with n1 := s.n1 - 1 })] },
    -- finish sending a message from the host
    { guard := fun s => s.l > 0 && s.b == 1 && s.ipMess == 0,
      outcomes := fun s => det fun t => { t with b := 0, z := 0, n0 := min (s.n0 + 1) B0, ipMess := 0 } },
    { guard := fun s => s.l > 0 && s.b == 1 && s.ipMess == 1,
      outcomes := fun s => det fun t => { t with b := 0, z := 0, n1 := min (s.n1 + 1) B1, ipMess := 0 } },
    { guard := fun s => s.l > 0 && s.b == 1 && s.ipMess == 2,
      outcomes := fun _ => det fun t => { t with b := 0, z := 0, ipMess := 0 } },
    -- finish sending a message to the host
    { act := "rec", guard := fun s => s.l > 0 && s.b == 2,
      outcomes := fun _ => det fun t => { t with b := 0, z := 0, ipMess := 0 } } ]

/-- The host picks an address: in use with probability `old`, fresh with `new`, its clock starting at 0, 1
or 2 with equal probability. -/
def pick (old : Float) : List (Float × (St → St)) :=
  let new := 1 - old
  [(1/3 * old, 1, 0), (1/3 * old, 1, 1), (1/3 * old, 1, 2), (1/3 * new, 2, 0), (1/3 * new, 2, 1),
   (1/3 * new, 2, 2)].map fun (p, ip, x) => (p, fun t => { t with l := 2, ip, x })

/-- The concrete host, with `old` the probability of picking an address in use and `k` probes. -/
def host (old : Float) (k : Nat) : List Cmd :=
  [ -- RECONFIGURE
    { act := "reset", guard := fun s => s.l == 0, outcomes := fun _ => det fun t => { t with l := 1 } },
    -- RANDOM: ignore messages; pick at once, or after LONGWAIT once collisions reach MAXCOLL
    { act := "rec", guard := fun s => s.l == 1, outcomes := fun _ => det id },
    { guard := fun s => s.l == 1 && s.coll < MAXCOLL, outcomes := fun _ => pick old },
    { act := "time", guard := fun s => s.l == 1 && s.coll == MAXCOLL && s.x < LONGWAIT,
      outcomes := fun s => det fun t => { t with x := min (s.x + 1) TIME_MAX_X } },
    { guard := fun s => s.l == 1 && s.coll == MAXCOLL && s.x == LONGWAIT, outcomes := fun _ => pick old },
    -- WAITSP: let time pass, send probes, then wait 2 more
    { act := "time", guard := fun s => s.l == 2 && s.x < 2, outcomes := fun s => det fun t => { t with x := min (s.x + 1) 2 } },
    { act := "send", guard := fun s => s.l == 2 && s.x == 2 && s.probes < k,
      outcomes := fun s => det fun t => { t with x := 0, probes := s.probes + 1 } },
    { guard := fun s => s.l == 2 && s.x == 2 && s.probes == k,
      outcomes := fun _ => det fun t => { t with l := 3, probes := 0, coll := 0, x := 0 } },
    -- a message for another address is ignored; one for its own sends it back to reconfigure
    { act := "rec", guard := fun s => s.l == 2 && s.ipMess != s.ip, outcomes := fun _ => det id },
    { act := "rec", guard := fun s => s.l == 2 && s.ipMess == s.ip,
      outcomes := fun s => det fun t => { t with l := 0, coll := min (s.coll + 1) MAXCOLL, x := 0, probes := 0 } },
    -- WAITSG: time passes
    { act := "time", guard := fun s => s.l == 3 && s.mess == 0 && s.defend == 0 && s.x < 2,
      outcomes := fun s => det fun t => { t with x := min (s.x + 1) TIME_MAX_X } },
    { act := "time", guard := fun s => s.l == 3 && s.mess == 0 && s.defend == 1 && s.x < 2,
      outcomes := fun s => det fun t => { t with x := min (s.x + 1) TIME_MAX_X, y := min (s.y + 1) DEFEND } },
    -- a message for its own address: defend, or defer (both enabled when it has not defended yet)
    { act := "rec", guard := fun s => s.l == 3 && s.mess == 0 && s.ipMess == s.ip && (s.defend == 0 || s.y ≥ DEFEND),
      outcomes := fun _ => det fun t => { t with defend := 1, mess := 1, y := 0 } },
    { act := "rec", guard := fun s => s.l == 3 && s.mess == 0 && s.ipMess == s.ip && (s.defend == 0 || s.y < DEFEND),
      outcomes := fun _ => det fun t => { t with l := 0, probes := 0, defend := 0, x := 0, y := 0 } },
    { act := "rec", guard := fun s => s.l == 3 && s.mess == 0 && s.ipMess != s.ip, outcomes := fun _ => det id },
    -- send the defence, then two gratuitous ARP messages (and move to USE)
    { act := "send", guard := fun s => s.l == 3 && s.mess == 1, outcomes := fun _ => det fun t => { t with mess := 0 } },
    { act := "send", guard := fun s => s.l == 3 && s.mess == 0 && s.x == 2 && s.probes < 1,
      outcomes := fun s => det fun t => { t with x := 0, probes := s.probes + 1 } },
    { act := "send", guard := fun s => s.l == 3 && s.mess == 0 && s.x == 2 && s.probes == 1,
      outcomes := fun _ => det fun t => { t with l := 4, x := 0, y := 0, probes := 0 } },
    -- USE
    { guard := fun s => s.l == 4, outcomes := fun _ => det id } ]

/-- The timer: time steps counted to `deadline + 1`, set there when the host uses its address. -/
def timer (deadline : Nat) : List Cmd :=
  [{ act := "time", guard := fun s => s.t ≤ deadline, outcomes := fun s => det fun t => { t with t := min (s.t + 1) (deadline + 1) } },
   { act := "done", guard := fun s => s.l == 4, outcomes := fun _ => det fun t => { t with t := deadline + 1 } }]

/-- zeroconf_dl.nm with constants `reset`, `N` (`hosts`), `K` and `deadline`. -/
def chain (reset : Bool) (hosts k deadline : Nat) : Chain St where
  kind := .mdp
  init := [{ bip := .replicate 8 0, n := 0, n0 := 0, n1 := 0, b := 0, z := 0, ipMess := 0, x := 0, y := 0,
             coll := 0, probes := 0, mess := 0, defend := 0, ip := 1, l := 1, t := 0 }]
  choices := choicesOf [environment reset, host (hosts.toFloat / 65024) k, timer deadline]
  key := fun s => String.intercalate "," (s.bip.toList.map toString) ++
    s!"|{s.n},{s.n0},{s.n1},{s.b},{s.z},{s.ipMess}|{s.x},{s.y},{s.coll},{s.probes},{s.mess},{s.defend},{s.ip},{s.l}|{s.t}"

def usingFresh (s : St) : Bool := s.l == 4 && s.ip == 2

def source := "QVBS zeroconf_dl, Storm (exact)"

def props (deadline : Nat) (dmax dmin : Float) : List (Property St) :=
  [{ name := "deadline_max", prism := "Pmax=? [ !(l=4 & ip=2) U t>=deadline ]",
     eval := U (fun s => !usingFresh s) (fun s => s.t ≥ deadline) .max, reference := some dmax, source },
   { name := "deadline_min", prism := "Pmin=? [ !(l=4 & ip=2) U t>=deadline ]",
     eval := U (fun s => !usingFresh s) (fun s => s.t ≥ deadline) .min, reference := some dmin, source }]

/-- The suite's `models` list (N=1000, K=1), with PRISM's counts from its logs. -/
def models : List Model :=
  [Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain true 1000 1 10)
     (props 10 0.015378937007874016 0.001424816450729849)
     (some 3835) (some 6067) (params := "N=1000,K=1,reset=true,deadline=10") (choices := some 4810),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain true 1000 1 20)
     (props 20 0.005347397303343828 2.021342209573459e-15)
     (some 7670) (some 12272) (params := "N=1000,K=1,reset=true,deadline=20") (choices := some 9845),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain true 1000 1 30)
     (props 30 0.005342726153241991 5.760746777645765e-25)
     (some 11605) (some 18577) (params := "N=1000,K=1,reset=true,deadline=30") (choices := some 14980),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain true 1000 1 40)
     (props 40 0.005342725178372541 9.235667160147246e-37)
     (some 15640) (some 24982) (params := "N=1000,K=1,reset=true,deadline=40") (choices := some 20215),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain true 1000 1 50)
     (props 50 0.005342725178233269 1.608212289858971e-46)
     (some 19775) (some 31487) (params := "N=1000,K=1,reset=true,deadline=50") (choices := some 25550),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain false 1000 1 10)
     (props 10 0.015378937007874016 0.001424816450729849)
     (some 12240) (some 24069) (params := "N=1000,K=1,reset=false,deadline=10") (choices := some 18220),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain false 1000 1 20)
     (props 20 0.005401891691617551 2.021342209573459e-15)
     (some 53620) (some 113949) (params := "N=1000,K=1,reset=false,deadline=20") (choices := some 87613),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain false 1000 1 30)
     (props 30 0.005397648051019144 5.760746777645765e-25)
     (some 132806) (some 293328) (params := "N=1000,K=1,reset=false,deadline=30") (choices := some 227811)
     (slow := true),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain false 1000 1 40)
     (props 40 0.005397647597968093 9.235667160147246e-37)
     (some 251740) (some 567092) (params := "N=1000,K=1,reset=false,deadline=40") (choices := some 442354)
     (slow := true),
   Model.ofChain "mdps/zeroconf_dl" "zeroconf_dl.nm" (chain false 1000 1 50)
     (props 50 0.005397647597948924 1.608212289858971e-46)
     (some 411031) (some 937536) (params := "N=1000,K=1,reset=false,deadline=50") (choices := some 733578)
     (slow := true)]

end PrismExamples.ZeroconfDl
