import PrismExamples.Model

/-! Transliterated from models/mdps/zeroconf of github.com/prismmodelchecker/prism-benchmarks (CC-BY 4.0, the
PRISM benchmark suite; the IPv4 Zeroconf protocol as a digital-clocks model, Kwiatkowska, Norman, Parker and
Sproston, FORMATS 2003). Reference values from the Quantitative Verification Benchmark Set (qcomp.org,
CC-BY 4.0), benchmarks/mdp/zeroconf, computed exactly by Storm.

One concrete host picks an IP address at random when N other hosts already hold addresses (picking one in
use with probability N/65024), sends K probes and waits; a reply carrying its address sends it back to pick
again. The environment holds the host's output buffer (up to 8 messages, each tagged with an abstract address:
0 an old one, 1 one in use, 2 a fresh one), the messages the other hosts will send it, and the medium, which
loses a message with probability 0.1. With `reset` the host's buffer is emptied when it reconfigures. Time
passes in unit steps on `time`; the scheduler resolves message order and timing.

How the PRISM constructs are written:
* A state is every variable of both modules (`b_ip0..b_ip7` as an array); `key` prints them all.
* A module is a list of guarded commands (`Cmd`): an action (empty when unlabelled), a guard, and outcomes,
  each a probability and an update. An update is a function on states whose new values are computed from the
  old state (the environment's `send` reads the host's `ip`), so the two modules' updates compose in any order,
  as PRISM's simultaneous assignment does.
* The MDP's choices follow PRISM: each enabled unlabelled command alone; for an action, every module using it
  must have an enabled command, and each combination of one enabled command per module is one choice (the
  product of their outcomes). The host's two `rec` commands for a matching address overlap when it has not
  defended yet, so that state has two `rec` choices.
* The constants `reset`, `N` and `K` are arguments of `chain`; `old` and `new` are computed from `N` as PRISM
  does, in double precision.
* `Pmax=? [ F (l=4 & ip=1) ]` is `P` with `Opt.max` on that predicate. -/

namespace PrismExamples.Zeroconf
open LeanFM.Probabilistic

/-- The environment's variables, then the host's. -/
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
  deriving Inhabited, DecidableEq

/-- A guarded command: its action ("" when unlabelled), guard, and outcomes, each a probability and an
update whose new values are read from the old state. -/
structure Cmd (W : Type) where
  act : String := ""
  guard : St → Bool
  outcomes : St → List (W × (St → St))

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

/-- One certain outcome. -/
def det {W : Type} [Weight W] (u : St → St) : List (W × (St → St)) := [(1.0, u)]

/-- The medium loses a message with probability 0.1. -/
def loss (W : Type) [Weight W] : W := 0.1
def LONGWAIT := 60
def DEFEND := 10
def TIME_MAX_X := 60
def MAXCOLL := 10
def B0 := 20
def B1 := 8

/-- The buffer shifted down one place, b_ip7 cleared. -/
def shift (bip : Array Nat) : Array Nat := (bip.extract 1 8).push 0

/-- The environment: the host's output buffer, the other hosts' messages, and the medium. -/
def environment (W : Type) [Weight W] (reset : Bool) : List (Cmd W) :=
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
        [(1 - loss W, fun t => { t with b := 1, ipMess := s.bip[0]!, n := s.n - 1, bip := shift s.bip }),
         (loss W, fun t => { t with n := s.n - 1, bip := shift s.bip })] },
    -- start sending a message to the host (a different address, then the same)
    { guard := fun s => s.l > 0 && s.b == 0 && s.n0 > 0,
      outcomes := fun s => [(1 - loss W, fun t => { t with b := 2, ipMess := 0, n0 := s.n0 - 1 }),
                            (loss W, fun t => { t with n0 := s.n0 - 1 })] },
    { guard := fun s => s.l > 0 && s.b == 0 && s.n1 > 0,
      outcomes := fun s => [(1 - loss W, fun t => { t with b := 2, ipMess := 1, n1 := s.n1 - 1 }),
                            (loss W, fun t => { t with n1 := s.n1 - 1 })] },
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
def pick {W : Type} [Weight W] (old : W) : List (W × (St → St)) :=
  let new := 1 - old
  [(1/3 * old, 1, 0), (1/3 * old, 1, 1), (1/3 * old, 1, 2), (1/3 * new, 2, 0), (1/3 * new, 2, 1),
   (1/3 * new, 2, 2)].map fun (p, ip, x) => (p, fun t => { t with l := 2, ip, x })

/-- The concrete host, with `old` the probability of picking an address in use and `k` probes. -/
def host {W : Type} [Weight W] (old : W) (k : Nat) : List (Cmd W) :=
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

/-- zeroconf.nm with constants `reset`, `N` (`hosts`) and `K`, over any weight type: `chain` (floats) is
checked, and its `Rat` instance is what Proofs/Zeroconf.lean proves. -/
def chainOf (W : Type) [Weight W] (reset : Bool) (hosts k : Nat) : ChainOf W St where
  kind := .mdp
  init := [{ bip := .replicate 8 0, n := 0, n0 := 0, n1 := 0, b := 0, z := 0, ipMess := 0, x := 0, y := 0,
             coll := 0, probes := 0, mess := 0, defend := 0, ip := 1, l := 1 }]
  choices := choicesOf [environment W reset, host (Weight.ofNat hosts / 65024 : W) k]
  key := fun s => String.intercalate "," (s.bip.toList.map toString) ++
    s!"|{s.n},{s.n0},{s.n1},{s.b},{s.z},{s.ipMess}|{s.x},{s.y},{s.coll},{s.probes},{s.mess},{s.defend},{s.ip},{s.l}"

abbrev chain (reset : Bool) (hosts k : Nat) : Chain St := chainOf Float reset hosts k

def correct (s : St) : Bool := s.l == 4 && s.ip == 1

def source := "QVBS zeroconf, Storm (exact)"

def props (cmax cmin : Option Float) : List (Property St) :=
  [{ name := "correct_max", prism := "Pmax=? [ F (l=4 & ip=1) ]", eval := P correct .max, reference := cmax, source },
   { name := "correct_min", prism := "Pmin=? [ F (l=4 & ip=1) ]", eval := P correct .min, reference := cmin, source }]

/-- The suite's `models` list, with PRISM's counts from its logs. -/
def models : List Model :=
  [Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 20 2)
     (props (some 2.0103281776956928e-05) (some 2.110327218406747e-06))
     (some 670) (some 997) (params := "N=20,K=2,reset=true") (choices := some 827),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 20 4)
     (props (some 7.257425352628078e-07) (some 7.618296755164084e-08))
     (some 1088) (some 1613) (params := "N=20,K=4,reset=true") (choices := some 1355),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 20 6)
     (props (some 2.6199323850546985e-08) (some 2.7502053305694086e-09))
     (some 1506) (some 2229) (params := "N=20,K=6,reset=true") (choices := some 1883),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 20 8)
     (props (some 9.457956148894225e-10) (some 9.928241269674567e-11))
     (some 1924) (some 2845) (params := "N=20,K=8,reset=true") (choices := some 2411),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 1000 2)
     (props (some 0.001019529909037448) (some 0.0001071202246404347))
     (some 670) (some 997) (params := "N=1000,K=2,reset=true") (choices := some 827),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 1000 4)
     (props (some 3.684123451399369e-05) (some 3.867439434957333e-06))
     (some 1088) (some 1613) (params := "N=1000,K=4,reset=true") (choices := some 1355),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 1000 6)
     (props (some 1.3300157964998368e-06) (some 1.396150840625425e-07))
     (some 1506) (some 2229) (params := "N=1000,K=6,reset=true") (choices := some 1883),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain true 1000 8)
     (props (some 4.801363180722697e-08) (some 5.040105212929839e-09))
     (some 1924) (some 2845) (params := "N=1000,K=8,reset=true") (choices := some 2411),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 20 2)
     (props (some 2.0119576888287857e-05) (some 2.110327218406747e-06))
     (some 89586) (some 207825) (params := "N=20,K=2,reset=false") (choices := some 164169),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 20 4)
     (props (some 7.257432765695758e-07) (some 7.618296755164084e-08))
     (some 307768) (some 712132) (params := "N=20,K=4,reset=false") (choices := some 569227) (slow := true),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 20 6)
     (props none (some 2.7502053305694086e-09))
     (some 798471) (some 1833673) (params := "N=20,K=6,reset=false") (choices := some 1478204) (slow := true)
     (note := "QVBS records no correct_max for N=20, K=6, reset=false"),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 20 8)
     (props none (some 9.928241269674567e-11))
     (some 1870338) (some 4245554) (params := "N=20,K=8,reset=false") (choices := some 3443961) (slow := true)
     (note := "QVBS records no correct_max for N=20, K=8, reset=false"),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 1000 2)
     (props (some 0.001060796942774321) (some 0.0001071202246404347))
     (some 89586) (some 207825) (params := "N=1000,K=2,reset=false") (choices := some 164169),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 1000 4)
     (props (some 3.6937735268431015e-05) (some 3.867439434957333e-06))
     (some 307768) (some 712132) (params := "N=1000,K=4,reset=false") (choices := some 569227) (slow := true),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 1000 6)
     (props none (some 1.396150840625425e-07))
     (some 798471) (some 1833673) (params := "N=1000,K=6,reset=false") (choices := some 1478204) (slow := true)
     (note := "QVBS records no correct_max for N=1000, K=6, reset=false"),
   Model.ofChain "mdps/zeroconf" "zeroconf.nm" (chain false 1000 8)
     (props (some 4.80141363507243e-08) (some 5.040105212929839e-09))
     (some 1870338) (some 4245554) (params := "N=1000,K=8,reset=false") (choices := some 3443961) (slow := true)]

end PrismExamples.Zeroconf
