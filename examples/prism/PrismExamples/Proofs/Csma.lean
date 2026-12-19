import PrismExamples.Csma
import LeanFM.ProbabilisticExactMdp
import LeanFM.ProbabilisticExactCtmc

/-! # csma: two stations' delivery probabilities for every backoff limit

Every property is proved over `chainOf Rat 2 K`, the definition the check runs over floats (csma2_K.nm).
For two stations and every backoff limit `K ≥ 1`, from the initial state:
* `all_before_max`, `all_before_min`: `Pmax=?` and `Pmin=? [ !"collision_max_backoff" U "all_delivered" ]`
  are both `1 - 2^-(K(K+1)/2)`;
* `some_before`: `Pmin=? [ F min_backoff_after_success<K ]` is `1 - 2^-(K(K-1)/2)`.
PRISM checks these one `K` at a time, over a state space that grows with `2^K`; the suite's K = 2, 4, 6 give
7/8, 1023/1024, 1 - 2^-21 and 1/2, 63/64, 1 - 2^-15, QVBS's values.

Why: the first collision is forced (a station that has not sent has no `time` command, so the second must
send into the first's signal). After the `c`-th collision both stations draw a backoff in 0..2^c-1; equal
draws collide again (probability `2^-c`), and once the draws differ the later station only ever finds the
bus busy, so no collision follows and both deliver. Every scheduler gets the same values.

The proof is by hand, for every `K`:
* `bus_eq`, `station0`, `station1`: the model's modules restated with their action names, equal by `rfl`;
  `ch_*`, `g1a_*` and the rest compute each kind of reachable state's choices with `K` symbolic (`chs`).
* `Inv`: the reachable states, by kind: the start, the first send, a collision, drawing, the synchronised
  countdown, and once the draws differ, one station sending (`g1a`, `g1b`), then the other (`g2*`, `g3*`),
  and both delivered.
* `val`: a property's value in each state, from three functions of the collision counter (`Vals`): `D c`
  while drawing, `W c` before a collision, `Div c` once the draws differ, tied by one equation,
  `D c = (1 - 2^-c) Div c + 2^-c W c` (`Vals.recur`); `Vab` and `Vsb` give them for the two properties.
* `rank`: lowered by every choice with probability at least `2^-K`, and bounded by `M K`.
* `step`: every choice of every reachable state stays in `Inv`, has `val` as its expectation, and lowers
  `rank` (`ChOK`); `Local.minCert` and `Local.maxCert` turn that into PRISM's `Pmin` and `Pmax`.
The until is reachability with the states satisfying neither side made absorbing (`PmaxUntil`, `PminUntil`),
as the checker's `untilProb` builds it.

Not proved: `time_max` and `time_min` (expected time), and the models with three or four stations, where
draws need not be pairwise equal to collide. -/

open LeanFM.Probabilistic LeanFM.Probabilistic.Exact LeanFM.Probabilistic.Exact.Mdp PrismExamples PrismExamples.Csma

namespace PrismExamples.Proofs.Csma

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

def busCmds (send «end» busy : String) : List (Cmd Rat) :=
    [ { act := send, guard := fun s => s.b == 0, outcomes := fun _ => det fun t => { t with b := 1 } },
      { act := send, guard := fun s => (s.b == 1 || s.b == 2) && s.y1 < sigma,
        outcomes := fun _ => det fun t => { t with b := 2 } },
      { act := «end», guard := fun s => s.b == 1, outcomes := fun _ => det fun t => { t with b := 0, y1 := 0 } },
      { act := busy, guard := fun s => (s.b == 1 || s.b == 2) && s.y1 ≥ sigma,
        outcomes := fun _ => det id } ]

def busTail : List (Cmd Rat) :=
  [ { act := "cd", guard := fun s => s.b == 2 && s.y2 ≤ sigma,
      outcomes := fun _ => det fun t => { t with b := 0, y1 := 0, y2 := 0 } },
    { act := "time", guard := fun s => s.b == 0, outcomes := fun _ => det fun t => { t with y1 := 0 } },
    { act := "time", guard := fun s => s.b == 1,
      outcomes := fun s => det fun t => { t with y1 := min (s.y1 + 1) (sigma + 1) } },
    { act := "time", guard := fun s => s.b == 2 && s.y2 < sigma,
      outcomes := fun s => det fun t => { t with y1 := min (s.y1 + 1) (sigma + 1), y2 := min (s.y2 + 1) (sigma + 1) } } ]

theorem bus_eq : bus Rat 2 = busCmds "send1" "end1" "busy1" ++ busCmds "send2" "end2" "busy2" ++ busTail := rfl

def upd (i : Nat) (t : St) (s' x' bc' cd' : Nat) : St :=
  { t with s := t.s.set! i s', x := t.x.set! i x', bc := t.bc.set! i bc', cd := t.cd.set! i cd' }

def pre (k i : Nat) (send busy «end» : String) : List (Cmd Rat) :=
  [ { act := send, guard := fun s => s.s[i]! == 0, outcomes := fun _ => det fun t => upd i t 1 0 t.bc[i]! t.cd[i]! },
    { act := busy, guard := fun s => s.s[i]! == 0,
      outcomes := fun s => det fun t => upd i t 2 0 t.bc[i]! (min k (s.cd[i]! + 1)) },
    { act := "time", guard := fun s => s.s[i]! == 1 && s.x[i]! < lambda,
      outcomes := fun s => det fun t => upd i t 1 (min (s.x[i]! + 1) lambda) t.bc[i]! t.cd[i]! },
    { act := «end», guard := fun s => s.s[i]! == 1 && s.x[i]! == lambda,
      outcomes := fun _ => det fun t => upd i t 4 0 t.bc[i]! t.cd[i]! },
    { act := "cd", guard := fun s => s.s[i]! == 1,
      outcomes := fun s => det fun t => upd i t 2 0 t.bc[i]! (min k (s.cd[i]! + 1)) },
    { act := "cd", guard := fun s => s.s[i]! != 1, outcomes := fun _ => det id } ]

def bo (i j : Nat) : Cmd Rat :=
  { guard := fun s => s.s[i]! == 2 && s.cd[i]! == j + 1,
    outcomes := fun _ => (List.range (2 ^ (j + 1))).map fun v =>
      (((1 : Rat) / Weight.ofNat (2 ^ (j + 1))), fun t => upd i t 3 t.x[i]! v t.cd[i]!) }

def post (k i : Nat) (send busy : String) : List (Cmd Rat) :=
  [ { act := "time", guard := fun s => s.s[i]! == 3 && s.x[i]! < slot,
      outcomes := fun s => det fun t => upd i t 3 (s.x[i]! + 1) t.bc[i]! t.cd[i]! },
    { act := "time", guard := fun s => s.s[i]! == 3 && s.x[i]! == slot && s.bc[i]! > 0,
      outcomes := fun s => det fun t => upd i t 3 1 (s.bc[i]! - 1) t.cd[i]! },
    { act := send, guard := fun s => s.s[i]! == 3 && s.x[i]! == slot && s.bc[i]! == 0,
      outcomes := fun _ => det fun t => upd i t 1 0 t.bc[i]! t.cd[i]! },
    { act := busy, guard := fun s => s.s[i]! == 3 && s.x[i]! == slot && s.bc[i]! == 0,
      outcomes := fun s => det fun t => upd i t 2 0 t.bc[i]! (min k (s.cd[i]! + 1)) },
    { act := "time", guard := fun s => s.s[i]! ≥ 4, outcomes := fun s => det fun t => upd i t s.s[i]! 0 t.bc[i]! t.cd[i]! } ]

def stationN (k i : Nat) (send busy «end» : String) : List (Cmd Rat) :=
  pre k i send busy «end» ++ (List.range k).map (bo i) ++ post k i send busy

theorem station0 (k : Nat) : station Rat k 0 = stationN k 0 "send1" "busy1" "end1" := rfl
theorem station1 (k : Nat) : station Rat k 1 = stationN k 1 "send2" "busy2" "end2" := rfl

theorem bo_unl (k i : Nat) (s : St) :
    ((List.range k).map (bo i)).filter (fun c => c.act == "" && c.guard s) =
      if s.s[i]! = 2 ∧ 1 ≤ s.cd[i]! ∧ s.cd[i]! ≤ k then [bo i (s.cd[i]! - 1)] else [] := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.filter_append, ih]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, bo]
    by_cases h2 : s.s[i]! = 2 <;> by_cases hc : s.cd[i]! = k + 1 <;> simp [h2, hc] <;> split <;> grind

theorem bo_act (k i : Nat) (s : St) (a : String) :
    ((List.range k).map (bo i)).filter (fun c => c.act == a && c.guard s) =
      if a = "" then ((List.range k).map (bo i)).filter (fun c => c.guard s) else [] := by
  split
  · subst_vars; apply List.filter_congr; intro c hc
    simp only [List.mem_map] at hc; obtain ⟨j, _, rfl⟩ := hc; simp [bo]
  · rename_i ha; simp [List.filter_eq_nil_iff, bo]; intro _ _ h; simp_all

theorem bo_acts (k i : Nat) :
    ((List.range k).map (bo i)).filterMap (fun c => if c.act == "" then none else some c.act) = [] := by
  simp [bo]

def mods (k : Nat) : List (List (Cmd Rat)) :=
  [busCmds "send1" "end1" "busy1" ++ busCmds "send2" "end2" "busy2" ++ busTail,
   stationN k 0 "send1" "busy1" "end1", stationN k 1 "send2" "busy2" "end2"]

theorem choices_mods (k : Nat) : (chainOf Rat 2 k).choices = choicesOf (mods k) := by
  show choicesOf (bus Rat 2 :: (List.range 2).map (station Rat k)) = _
  rw [bus_eq, show List.range 2 = [0, 1] from rfl]; simp only [List.map_cons, List.map_nil, station0, station1]; rfl

def actsL : List String := ["send1", "end1", "busy1", "send2", "end2", "busy2", "cd", "time"]

theorem acts_eq (k : Nat) :
    ((mods k).flatMap fun m => m.filterMap fun c => if c.act == "" then none else some c.act).eraseDups = actsL := by
  simp only [mods, stationN, List.flatMap_cons, List.flatMap_nil, List.filterMap_append, bo_acts, pre, post,
    busCmds, busTail, List.filterMap_cons, List.filterMap_nil]
  decide

def mk (b y1 y2 s0 s1 x0 x1 bc0 bc1 cd0 cd1 : Nat) : St :=
  { b, y1, y2, s := #[s0, s1], x := #[x0, x1], bc := #[bc0, bc1], cd := #[cd0, cd1] }

def pw (c : Nat) : Rat := 1 / Weight.ofNat (2 ^ c)

theorem flatMap_nil_fun {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

macro "chs" : tactic => `(tactic| (
  unfold choicesOf; rw [acts_eq]
  simp only [mods, stationN, List.flatMap_cons, List.flatMap_nil, List.filter_append, bo_unl]
  simp [*, bo_act, bo, actsL, busCmds, busTail, pre, post, mk, product, det, upd, sigma, lambda, slot, pw, flatMap_nil_fun]))

/-! ## Each kind of reachable state's choices -/

section
variable {K : Nat}

theorem ch_init : choicesOf (mods K) (mk 0 0 0 0 0 0 0 0 0 0 0) =
    [("send1", [(1, mk 1 0 0 1 0 0 0 0 0 0 0)]), ("send2", [(1, mk 1 0 0 0 1 0 0 0 0 0 0)])] := by chs
theorem ch_si0 : choicesOf (mods K) (mk 1 0 0 1 0 0 0 0 0 0 0) = [("send2", [(1, mk 2 0 0 1 1 0 0 0 0 0 0)])] := by chs
theorem ch_si1 : choicesOf (mods K) (mk 1 0 0 0 1 0 0 0 0 0 0) = [("send1", [(1, mk 2 0 0 1 1 0 0 0 0 0 0)])] := by chs
theorem ch_col0 (c : Nat) : choicesOf (mods K) (mk 2 0 0 1 1 0 0 0 0 c c) =
    [("cd", [(1, mk 0 0 0 2 2 0 0 0 0 (min K (c + 1)) (min K (c + 1)))]),
     ("time", [(1, mk 2 1 1 1 1 1 1 0 0 c c)])] := by chs
theorem ch_col1 (c : Nat) : choicesOf (mods K) (mk 2 1 1 1 1 1 1 0 0 c c) =
    [("cd", [(1, mk 0 0 0 2 2 0 0 0 0 (min K (c + 1)) (min K (c + 1)))])] := by chs
theorem ch_d22 (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) : choicesOf (mods K) (mk 0 0 0 2 2 0 0 0 0 c c) =
    [("", (List.range (2 ^ c)).map fun u => (pw c, mk 0 0 0 3 2 0 0 u 0 c c)),
     ("", (List.range (2 ^ c)).map fun u => (pw c, mk 0 0 0 2 3 0 0 0 u c c))] := by chs
theorem ch_d32 (v c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) : choicesOf (mods K) (mk 0 0 0 3 2 0 0 v 0 c c) =
    [("", (List.range (2 ^ c)).map fun u => (pw c, mk 0 0 0 3 3 0 0 v u c c))] := by chs
theorem ch_d23 (v c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) : choicesOf (mods K) (mk 0 0 0 2 3 0 0 0 v c c) =
    [("", (List.range (2 ^ c)).map fun u => (pw c, mk 0 0 0 3 3 0 0 u v c c))] := by chs
theorem ch_e_lt (t v0 v1 c : Nat) (ht : t < 2) : choicesOf (mods K) (mk 0 0 0 3 3 t t v0 v1 c c) =
    [("time", [(1, mk 0 0 0 3 3 (t + 1) (t + 1) v0 v1 c c)])] := by
  have : t ≠ 2 := by omega
  chs
theorem ch_e_pos (v0 v1 c : Nat) (h0 : 0 < v0) (h1 : 0 < v1) : choicesOf (mods K) (mk 0 0 0 3 3 2 2 v0 v1 c c) =
    [("time", [(1, mk 0 0 0 3 3 1 1 (v0 - 1) (v1 - 1) c c)])] := by
  have : v0 ≠ 0 := by omega
  have : v1 ≠ 0 := by omega
  chs
theorem ch_e_00 (c : Nat) : choicesOf (mods K) (mk 0 0 0 3 3 2 2 0 0 c c) =
    [("send1", [(1, mk 1 0 0 1 3 0 2 0 0 c c)]), ("send2", [(1, mk 1 0 0 3 1 2 0 0 0 c c)])] := by chs
theorem ch_e_0p (v1 c : Nat) (h1 : 0 < v1) : choicesOf (mods K) (mk 0 0 0 3 3 2 2 0 v1 c c) =
    [("send1", [(1, mk 1 0 0 1 3 0 2 0 v1 c c)])] := by
  have : v1 ≠ 0 := by omega
  chs
theorem ch_e_p0 (v0 c : Nat) (h0 : 0 < v0) : choicesOf (mods K) (mk 0 0 0 3 3 2 2 v0 0 c c) =
    [("send2", [(1, mk 1 0 0 3 1 2 0 v0 0 c c)])] := by
  have : v0 ≠ 0 := by omega
  chs
theorem ch_s0 (c : Nat) : choicesOf (mods K) (mk 1 0 0 1 3 0 2 0 0 c c) =
    [("send2", [(1, mk 2 0 0 1 1 0 0 0 0 c c)])] := by chs
theorem ch_s1 (c : Nat) : choicesOf (mods K) (mk 1 0 0 3 1 2 0 0 0 c c) =
    [("send1", [(1, mk 2 0 0 1 1 0 0 0 0 c c)])] := by chs


/-! Diverged: station 0 ahead (a), station 1 behind (b). -/
theorem g1a_time0 (y1 xa xw bcw c cdw : Nat) (h1 : xa < 30) (h2 : xw < 2) :
    choicesOf (mods K) (mk 1 y1 0 1 3 xa xw 0 bcw c cdw) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 1 3 (min (xa + 1) 30) (xw + 1) 0 bcw c cdw)])] := by
  have : xa ≠ 30 := by omega
  have : xw ≠ 2 := by omega
  chs
theorem g1a_time1 (y1 xa bcw c cdw : Nat) (h1 : xa < 30) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 1 3 xa 2 0 bcw c cdw) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 1 3 (min (xa + 1) 30) 1 0 (bcw - 1) c cdw)])] := by
  have : 0 < bcw := by omega
  have : xa ≠ 30 := by omega
  chs
theorem g1a_end0 (y1 xw bcw c cdw : Nat) (h2 : xw < 2) :
    choicesOf (mods K) (mk 1 y1 0 1 3 30 xw 0 bcw c cdw) = [("end1", [(1, mk 0 0 0 4 3 0 xw 0 bcw c cdw)])] := by
  have : xw ≠ 2 := by omega
  chs
theorem g1a_end1 (y1 bcw c cdw : Nat) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 1 3 30 2 0 bcw c cdw) = [("end1", [(1, mk 0 0 0 4 3 0 2 0 bcw c cdw)])] := by
  have : 0 < bcw := by omega
  chs
theorem g1a_busy (y1 xa c cdw : Nat) (h1 : xa < 30) (hy : 1 ≤ y1) :
    choicesOf (mods K) (mk 1 y1 0 1 3 xa 2 0 0 c cdw) =
    [("busy2", [(1, mk 1 y1 0 1 2 xa 0 0 0 c (min K (cdw + 1)))])] := by
  have : xa ≠ 30 := by omega
  have : ¬ y1 < 1 := by omega
  have : y1 ≠ 0 := by omega
  chs
theorem g1a_endbusy (y1 c cdw : Nat) (hy : 1 ≤ y1) :
    choicesOf (mods K) (mk 1 y1 0 1 3 30 2 0 0 c cdw) =
    [("end1", [(1, mk 0 0 0 4 3 0 2 0 0 c cdw)]), ("busy2", [(1, mk 1 y1 0 1 2 30 0 0 0 c (min K (cdw + 1)))])] := by
  have : ¬ y1 < 1 := by omega
  have : y1 ≠ 0 := by omega
  chs
theorem g1a_draw (y1 xa bcw c cdw : Nat) (h1 : xa < 30) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 1 2 xa 0 0 bcw c cdw) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 1 3 xa 0 0 u c cdw))] := by
  have : xa ≠ 30 := by omega
  chs
theorem g1a_drawend (y1 bcw c cdw : Nat) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 1 2 30 0 0 bcw c cdw) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 1 3 30 0 0 u c cdw)),
     ("end1", [(1, mk 0 0 0 4 2 0 0 0 bcw c cdw)])] := by
  chs
theorem g1b_time0 (y1 xa xw bcw c cdw : Nat) (h1 : xa < 30) (h2 : xw < 2) :
    choicesOf (mods K) (mk 1 y1 0 3 1 xw xa bcw 0 cdw c) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 3 1 (xw + 1) (min (xa + 1) 30) bcw 0 cdw c)])] := by
  have : xa ≠ 30 := by omega
  have : xw ≠ 2 := by omega
  chs
theorem g1b_time1 (y1 xa bcw c cdw : Nat) (h1 : xa < 30) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 3 1 2 xa bcw 0 cdw c) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 3 1 1 (min (xa + 1) 30) (bcw - 1) 0 cdw c)])] := by
  have : 0 < bcw := by omega
  have : xa ≠ 30 := by omega
  chs
theorem g1b_end0 (y1 xw bcw c cdw : Nat) (h2 : xw < 2) :
    choicesOf (mods K) (mk 1 y1 0 3 1 xw 30 bcw 0 cdw c) = [("end2", [(1, mk 0 0 0 3 4 xw 0 bcw 0 cdw c)])] := by
  have : xw ≠ 2 := by omega
  chs
theorem g1b_end1 (y1 bcw c cdw : Nat) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 3 1 2 30 bcw 0 cdw c) = [("end2", [(1, mk 0 0 0 3 4 2 0 bcw 0 cdw c)])] := by
  have : 0 < bcw := by omega
  chs
theorem g1b_busy (y1 xa c cdw : Nat) (h1 : xa < 30) (hy : 1 ≤ y1) :
    choicesOf (mods K) (mk 1 y1 0 3 1 2 xa 0 0 cdw c) =
    [("busy1", [(1, mk 1 y1 0 2 1 0 xa 0 0 (min K (cdw + 1)) c)])] := by
  have : xa ≠ 30 := by omega
  have : ¬ y1 < 1 := by omega
  have : y1 ≠ 0 := by omega
  chs
theorem g1b_endbusy (y1 c cdw : Nat) (hy : 1 ≤ y1) :
    choicesOf (mods K) (mk 1 y1 0 3 1 2 30 0 0 cdw c) =
    [("busy1", [(1, mk 1 y1 0 2 1 0 30 0 0 (min K (cdw + 1)) c)]), ("end2", [(1, mk 0 0 0 3 4 2 0 0 0 cdw c)])] := by
  have : ¬ y1 < 1 := by omega
  have : y1 ≠ 0 := by omega
  chs
theorem g1b_draw (y1 xa bcw c cdw : Nat) (h1 : xa < 30) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 2 1 0 xa bcw 0 cdw c) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 3 1 0 xa u 0 cdw c))] := by
  have : xa ≠ 30 := by omega
  chs
theorem g1b_drawend (y1 bcw c cdw : Nat) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 2 1 0 30 bcw 0 cdw c) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 3 1 0 30 u 0 cdw c)),
     ("end2", [(1, mk 0 0 0 2 4 0 0 bcw 0 cdw c)])] := by
  chs
theorem g2a_time0 (xw bcw c cdw : Nat) (h2 : xw < 2) :
    choicesOf (mods K) (mk 0 0 0 4 3 0 xw 0 bcw c cdw) = [("time", [(1, mk 0 0 0 4 3 0 (xw + 1) 0 bcw c cdw)])] := by
  have : xw ≠ 2 := by omega
  chs
theorem g2a_time1 (bcw c cdw : Nat) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 0 0 0 4 3 0 2 0 bcw c cdw) = [("time", [(1, mk 0 0 0 4 3 0 1 0 (bcw - 1) c cdw)])] := by
  have : 0 < bcw := by omega
  chs
theorem g2a_send (c cdw : Nat) :
    choicesOf (mods K) (mk 0 0 0 4 3 0 2 0 0 c cdw) = [("send2", [(1, mk 1 0 0 4 1 0 0 0 0 c cdw)])] := by
  chs
theorem g2a_draw (bcw c cdw : Nat) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 0 0 0 4 2 0 0 0 bcw c cdw) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 0 0 0 4 3 0 0 0 u c cdw))] := by
  chs
theorem g2b_time0 (xw bcw c cdw : Nat) (h2 : xw < 2) :
    choicesOf (mods K) (mk 0 0 0 3 4 xw 0 bcw 0 cdw c) = [("time", [(1, mk 0 0 0 3 4 (xw + 1) 0 bcw 0 cdw c)])] := by
  have : xw ≠ 2 := by omega
  chs
theorem g2b_time1 (bcw c cdw : Nat) (h2 : bcw ≠ 0) :
    choicesOf (mods K) (mk 0 0 0 3 4 2 0 bcw 0 cdw c) = [("time", [(1, mk 0 0 0 3 4 1 0 (bcw - 1) 0 cdw c)])] := by
  have : 0 < bcw := by omega
  chs
theorem g2b_send (c cdw : Nat) :
    choicesOf (mods K) (mk 0 0 0 3 4 2 0 0 0 cdw c) = [("send1", [(1, mk 1 0 0 1 4 0 0 0 0 cdw c)])] := by
  chs
theorem g2b_draw (bcw c cdw : Nat) (hc1 : 1 ≤ cdw) (hc2 : cdw ≤ K) :
    choicesOf (mods K) (mk 0 0 0 2 4 0 0 bcw 0 cdw c) =
    [("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 0 0 0 3 4 0 0 u 0 cdw c))] := by
  chs
theorem g3a_time (y1 xw c cdw : Nat) (h2 : xw < 30) :
    choicesOf (mods K) (mk 1 y1 0 4 1 0 xw 0 0 c cdw) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 4 1 0 (min (xw + 1) 30) 0 0 c cdw)])] := by
  have : xw ≠ 30 := by omega
  chs
theorem g3a_end (y1 c cdw : Nat) :
    choicesOf (mods K) (mk 1 y1 0 4 1 0 30 0 0 c cdw) = [("end2", [(1, mk 0 0 0 4 4 0 0 0 0 c cdw)])] := by
  chs
theorem g3b_time (y1 xw c cdw : Nat) (h2 : xw < 30) :
    choicesOf (mods K) (mk 1 y1 0 1 4 xw 0 0 0 cdw c) =
    [("time", [(1, mk 1 (min (y1 + 1) 2) 0 1 4 (min (xw + 1) 30) 0 0 0 cdw c)])] := by
  have : xw ≠ 30 := by omega
  chs
theorem g3b_end (y1 c cdw : Nat) :
    choicesOf (mods K) (mk 1 y1 0 1 4 30 0 0 0 cdw c) = [("end1", [(1, mk 0 0 0 4 4 0 0 0 0 cdw c)])] := by
  chs
theorem ch_done (c0 c1 : Nat) :
    choicesOf (mods K) (mk 0 0 0 4 4 0 0 0 0 c0 c1) = [("time", [(1, mk 0 0 0 4 4 0 0 0 0 c0 c1)])] := by
  chs

end

/-! ## Weights -/

theorem pw_def (c : Nat) : pw c = 1 / (2 : Rat) ^ c := by
  show 1 / ((2 ^ c : Nat) : Rat) = _
  rw [Rat.natCast_pow]; rfl

theorem two_pow_pos (c : Nat) : (0 : Rat) < 2 ^ c := Rat.pow_pos (by decide)

theorem pw_pos (c : Nat) : 0 < pw c := by
  rw [pw_def, Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (two_pow_pos c)

theorem pw_mul (c : Nat) : pw c * ((2 ^ c : Nat) : Rat) = 1 := by
  show 1 / ((2 ^ c : Nat) : Rat) * _ = 1
  have : (0 : Rat) < ((2 ^ c : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos c)
  rw [Rat.div_mul_cancel (by grind)]

theorem pw_succ (c : Nat) : pw (c + 1) = pw c * (1 / 2) := by
  simp only [pw_def, Rat.pow_succ]; have := two_pow_pos c; grind

theorem pw_add (a b : Nat) : pw (a + b) = pw a * pw b := by
  induction b with
  | zero => simp only [Nat.add_zero, pw_def, Rat.pow_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, pw_succ, pw_succ, ih]; grind

theorem pw_le_one (c : Nat) : pw c ≤ 1 := by
  induction c with
  | zero => rw [pw_def]; decide +kernel
  | succ c ih => rw [pw_succ]; have := pw_pos c; grind

theorem pw_anti {a b : Nat} (h : a ≤ b) : pw b ≤ pw a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [pw_add]; have := pw_le_one k
  have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt (pw_pos a)); grind

/-! ## Sums over a uniform draw -/

theorem wsum_append (l₁ l₂ : List (Rat × St)) (f : St → Rat) : wsum (l₁ ++ l₂) f = wsum l₁ f + wsum l₂ f := by
  induction l₁ with
  | nil => simp only [List.nil_append, wsum_nil]; grind
  | cons pt l ih => simp only [List.cons_append, wsum_cons, ih]; grind

theorem wsum_draw_const (n : Nat) (p a : Rat) (f : Nat → St) (g : St → Rat) (h : ∀ u < n, g (f u) = a) :
    wsum ((List.range n).map fun u => (p, f u)) g = p * n * a := by
  induction n with
  | zero => simp [wsum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, wsum_append, ih (fun u hu => h u (by omega))]
    simp only [List.map_cons, List.map_nil, wsum_cons, wsum_nil, h n (by omega), Rat.natCast_add]
    grind

theorem wsum_draw_if (n v : Nat) (hv : v < n) (p a b : Rat) (f : Nat → St) (g : St → Rat)
    (h : ∀ u < n, g (f u) = if u = v then a else b) :
    wsum ((List.range n).map fun u => (p, f u)) g = p * (n * b + (a - b)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, wsum_append]
    simp only [List.map_cons, List.map_nil, wsum_cons, wsum_nil, h n (by omega), Rat.natCast_add]
    by_cases hn : v = n
    · subst hn
      rw [wsum_draw_const v p b f g (fun u hu => by rw [h u (by omega)]; simp; omega)]
      simp; grind
    · rw [ih (by omega) (fun u hu => h u (by omega))]
      simp [show ¬ n = v from fun e => hn e.symm]; grind

theorem wsum_one_det (t : St) (f : St → Rat) : wsum [((1 : Rat), t)] f = f t := by
  simp only [wsum_cons, wsum_nil]; grind

/-! ## The reachable states -/

/-- Station `w` behind a sender: drawing (state 2, clock 0) or waiting (state 3, clock at most 2), its
backoff below `2^cdw`. -/
def Behind (K c sw xw bcw cdw : Nat) : Prop :=
  1 ≤ c ∧ c ≤ cdw ∧ cdw ≤ K ∧ ((sw = 2 ∧ xw = 0) ∨ (sw = 3 ∧ xw ≤ 2)) ∧ bcw < 2 ^ cdw

inductive Inv (K : Nat) : St → Prop
  | init : Inv K (mk 0 0 0 0 0 0 0 0 0 0 0)
  | si0 : Inv K (mk 1 0 0 1 0 0 0 0 0 0 0)
  | si1 : Inv K (mk 1 0 0 0 1 0 0 0 0 0 0)
  | col0 (c : Nat) : c ≤ K → Inv K (mk 2 0 0 1 1 0 0 0 0 c c)
  | col1 (c : Nat) : c ≤ K → Inv K (mk 2 1 1 1 1 1 1 0 0 c c)
  | d22 (c : Nat) : 1 ≤ c → c ≤ K → Inv K (mk 0 0 0 2 2 0 0 0 0 c c)
  | d32 (v c : Nat) : 1 ≤ c → c ≤ K → v < 2 ^ c → Inv K (mk 0 0 0 3 2 0 0 v 0 c c)
  | d23 (v c : Nat) : 1 ≤ c → c ≤ K → v < 2 ^ c → Inv K (mk 0 0 0 2 3 0 0 0 v c c)
  | e (t v0 v1 c : Nat) : t ≤ 2 → 1 ≤ c → c ≤ K → v0 < 2 ^ c → v1 < 2 ^ c →
      Inv K (mk 0 0 0 3 3 t t v0 v1 c c)
  | s0 (c : Nat) : 1 ≤ c → c ≤ K → Inv K (mk 1 0 0 1 3 0 2 0 0 c c)
  | s1 (c : Nat) : 1 ≤ c → c ≤ K → Inv K (mk 1 0 0 3 1 2 0 0 0 c c)
  | g1a (y1 xa sw xw bcw c cdw : Nat) : xa ≤ 30 → (1 ≤ xa → 1 ≤ y1) → Behind K c sw xw bcw cdw →
      (xa = 0 → sw = 3 ∧ xw = 2 ∧ bcw ≠ 0) → Inv K (mk 1 y1 0 1 sw xa xw 0 bcw c cdw)
  | g1b (y1 xa sw xw bcw c cdw : Nat) : xa ≤ 30 → (1 ≤ xa → 1 ≤ y1) → Behind K c sw xw bcw cdw →
      (xa = 0 → sw = 3 ∧ xw = 2 ∧ bcw ≠ 0) → Inv K (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c)
  | g2a (sw xw bcw c cdw : Nat) : Behind K c sw xw bcw cdw → Inv K (mk 0 0 0 4 sw 0 xw 0 bcw c cdw)
  | g2b (sw xw bcw c cdw : Nat) : Behind K c sw xw bcw cdw → Inv K (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c)
  | g3a (y1 xw c cdw : Nat) : xw ≤ 30 → 1 ≤ c → c ≤ cdw → cdw ≤ K → Inv K (mk 1 y1 0 4 1 0 xw 0 0 c cdw)
  | g3b (y1 xw c cdw : Nat) : xw ≤ 30 → 1 ≤ c → c ≤ cdw → cdw ≤ K → Inv K (mk 1 y1 0 1 4 xw 0 0 0 cdw c)
  | done (c0 c1 : Nat) : 1 ≤ c0 → c0 ≤ K → 1 ≤ c1 → c1 ≤ K → Inv K (mk 0 0 0 4 4 0 0 0 0 c0 c1)

/-! ## Values and ranks -/

/-- The value of a property in each kind of state, from three functions of the collision counter `c`:
`Div c` once the stations have drawn different backoffs, `W c` when they are about to collide (the first
collision has `c = 0`), `D c` while they draw. -/
structure Vals (K : Nat) where
  Div : Nat → Rat
  W : Nat → Rat
  D : Nat → Rat
  recur : ∀ c, 1 ≤ c → c ≤ K → D c = (1 - pw c) * Div c + pw c * W c
  wd : ∀ c, c < K → W c = D (c + 1)
  pos : ∀ c, 1 ≤ c → c ≤ K → 0 < D c → 0 < Div c
  Div01 : ∀ c, 0 ≤ Div c ∧ Div c ≤ 1
  W01 : ∀ c, 0 ≤ W c ∧ W c ≤ 1
  D01 : ∀ c, 0 ≤ D c ∧ D c ≤ 1

def val {K : Nat} (V : Vals K) (s : St) : Rat :=
  let s0 := s.s[0]!; let s1 := s.s[1]!
  if s0 = 0 ∨ s1 = 0 then V.W 0
  else if s0 = 1 ∧ s1 = 1 then V.W s.cd[0]!
  else if s0 = 3 ∧ s1 = 3 then (if s.bc[0]! = s.bc[1]! then V.W s.cd[0]! else V.Div s.cd[0]!)
  else if (s0 = 2 ∨ s0 = 3) ∧ (s1 = 2 ∨ s1 = 3) then V.D s.cd[0]!
  else if s0 = 1 ∧ s1 = 3 ∧ s.x[0]! = 0 ∧ s.x[1]! = 2 ∧ s.bc[1]! = 0 then V.W s.cd[0]!
  else if s0 = 3 ∧ s1 = 1 ∧ s.x[1]! = 0 ∧ s.x[0]! = 2 ∧ s.bc[0]! = 0 then V.W s.cd[0]!
  else V.Div (min s.cd[0]! s.cd[1]!)

/-- `2^(K+1)`, which bounds a station's countdown. -/
def pK (K : Nat) : Nat := 2 ^ (K + 1)

/-- Steps until a waiting station (state 3) may send, or 3 while it draws. -/
def cntW (sw xw bcw : Nat) : Nat := if sw = 2 then 3 else if xw < 2 then (2 - xw) + 2 * bcw else 2 * bcw
/-- The behind station's part of the rank while the other sends. -/
def wp (sw xw bcw : Nat) : Nat := if sw = 2 then 2 else if xw = 2 ∧ bcw = 0 then 3 else 0
/-- Steps until the first of two synchronised countdowns at clock `t` with least backoff `m` ends. -/
def cntE (t m : Nat) : Nat := if t < 2 then (2 - t) + 2 * m else 2 * m

def rank (K : Nat) (s : St) : Nat :=
  let s0 := s.s[0]!; let s1 := s.s[1]!; let x0 := s.x[0]!; let x1 := s.x[1]!
  let bc0 := s.bc[0]!; let bc1 := s.bc[1]!
  let P := pK K
  if s0 = 4 ∧ s1 = 4 then 0
  else if s0 = 4 ∧ s1 = 1 then 1 + (30 - x1)
  else if s0 = 1 ∧ s1 = 4 then 1 + (30 - x0)
  else if s0 = 4 then 32 + cntW s1 x1 bc1
  else if s1 = 4 then 32 + cntW s0 x0 bc0
  else if s0 = 0 ∧ s1 = 0 then 164 + 2 * P
  else if s0 = 0 ∨ s1 = 0 then 163 + 2 * P
  else if s0 = 1 ∧ s1 = 1 then (if x0 = 1 then 161 + 2 * P else 162 + 2 * P)
  else if s0 = 2 ∧ s1 = 2 then 160 + 2 * P
  else if s0 = 3 ∧ s1 = 3 then
    (if bc0 = bc1 then 165 + 2 * P + cntE x0 bc0 else 158 + P + cntE x0 (min bc0 bc1))
  else if (s0 = 3 ∧ s1 = 2) ∨ (s0 = 2 ∧ s1 = 3) then 159 + 2 * P
  else if s0 = 1 then
    (if s1 = 3 ∧ x0 = 0 ∧ x1 = 2 ∧ bc1 = 0 then 163 + 2 * P else 33 + P + 4 * (30 - x0) + wp s1 x1 bc1)
  else (if s0 = 3 ∧ x1 = 0 ∧ x0 = 2 ∧ bc0 = 0 then 163 + 2 * P else 33 + P + 4 * (30 - x1) + wp s0 x0 bc0)

/-- What every choice of a reachable state (other than both delivered) satisfies, for the values `V`:
its successors are reachable with weights at least 0 summing to 1, `V` is its expectation, and some
successor of weight at least `pw K` has a lower rank (and a positive value when `s` has one). -/
def ChOK (K : Nat) (V : Vals K) (s : St) (ch : String × List (Rat × St)) : Prop :=
  (∀ pt ∈ ch.2, Inv K pt.2 ∧ 0 ≤ pt.1) ∧ wsum ch.2 (fun _ => 1) = 1 ∧ wsum ch.2 (val V) = val V s ∧
  ∃ pt ∈ ch.2, pw K ≤ pt.1 ∧ rank K pt.2 < rank K s ∧ (0 < val V s → 0 < val V pt.2)

theorem det_ok {K : Nat} (V : Vals K) {s t : St} (n : String) (hI : Inv K t) (hr : rank K t < rank K s)
    (hv : val V t = val V s) : ChOK K V s (n, [(1, t)]) := by
  refine ⟨?_, by simp only [wsum_one_det], by simp only [wsum_one_det, hv], ⟨(1, t), by simp, pw_le_one K, hr,
    fun h => by rw [hv]; exact h⟩⟩
  intro pt hpt; simp at hpt; subst hpt; exact ⟨hI, show (0 : Rat) ≤ 1 by decide +kernel⟩

theorem draw_ok {K : Nat} (V : Vals K) {s : St} (n : String) {c : Nat} (f : Nat → St) (hcK : c ≤ K)
    (hI : ∀ u < 2 ^ c, Inv K (f u)) (hh : wsum ((List.range (2 ^ c)).map fun u => (pw c, f u)) (val V) = val V s)
    (u0 : Nat) (hu0 : u0 < 2 ^ c) (hr : rank K (f u0) < rank K s) (hp : 0 < val V s → 0 < val V (f u0)) :
    ChOK K V s (n, (List.range (2 ^ c)).map fun u => (pw c, f u)) := by
  refine ⟨?_, ?_, hh, ⟨(pw c, f u0), by simp; exact ⟨u0, hu0, rfl⟩, pw_anti hcK, hr, hp⟩⟩
  · intro pt hpt; simp at hpt; obtain ⟨u, hu, rfl⟩ := hpt; exact ⟨hI u hu, Rat.le_of_lt (pw_pos c)⟩
  · rw [wsum_draw_const _ _ 1 f _ (fun _ _ => rfl), Rat.mul_one, pw_mul]

theorem det_ok' {K : Nat} (V : Vals K) {s t : St} (n : String) {v : Rat} {r : Nat} (hvs : val V s = v)
    (hrs : rank K s = r) (hI : Inv K t) (hr : rank K t < r) (hv : val V t = v) : ChOK K V s (n, [(1, t)]) :=
  det_ok V n hI (by rw [hrs]; exact hr) (by rw [hvs]; exact hv)

theorem draw_ok' {K : Nat} (V : Vals K) {s : St} (n : String) {c : Nat} (f : Nat → St) (hcK : c ≤ K) {v : Rat}
    {r : Nat} (hvs : val V s = v) (hrs : rank K s = r)
    (hI : ∀ u < 2 ^ c, Inv K (f u)) (hh : wsum ((List.range (2 ^ c)).map fun u => (pw c, f u)) (val V) = v)
    (u0 : Nat) (hu0 : u0 < 2 ^ c) (hr : rank K (f u0) < r) (hp : 0 < v → 0 < val V (f u0)) :
    ChOK K V s (n, (List.range (2 ^ c)).map fun u => (pw c, f u)) :=
  draw_ok V n f hcK hI (by rw [hvs]; exact hh) u0 hu0 (by rw [hrs]; exact hr) (by rw [hvs]; exact hp)

/-! ## Every choice of every reachable state -/

theorem pK_eq (K : Nat) : pK K = 2 * 2 ^ K := by unfold pK; rw [Nat.pow_succ]; omega
theorem pK_ge {K : Nat} (hK : 1 ≤ K) : 4 ≤ pK K := by
  rw [pK_eq]; have := Nat.pow_le_pow_right (show 0 < 2 by omega) hK; simp at this; omega
theorem pow_le_K {c K : Nat} (h : c ≤ K) : 2 ^ c ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) h
theorem two_le_pow {c : Nat} (h : 1 ≤ c) : 2 ≤ 2 ^ c := by
  have := Nat.pow_le_pow_right (show 0 < 2 by omega) h; simpa using this

macro "rk" : tactic => `(tactic| (simp [rank, mk, cntW, wp, cntE]; try omega))
macro "vl" : tactic => `(tactic| (simp [val, mk]))

section
variable {K : Nat} (V : Vals K) (hK : 1 ≤ K)
include hK

theorem step_init : choicesOf (mods K) (mk 0 0 0 0 0 0 0 0 0 0 0) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 0 0 0 0 0 0 0 0), ChOK K V (mk 0 0 0 0 0 0 0 0 0 0 0) ch := by
  rw [ch_init]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
  · exact det_ok V _ .si0 (by rk) (by vl)
  · exact det_ok V _ .si1 (by rk) (by vl)

theorem step_si0 : choicesOf (mods K) (mk 1 0 0 1 0 0 0 0 0 0 0) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 0 0 1 0 0 0 0 0 0 0), ChOK K V (mk 1 0 0 1 0 0 0 0 0 0 0) ch := by
  rw [ch_si0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  exact det_ok V _ (.col0 0 (by omega)) (by rk) (by vl)

theorem step_si1 : choicesOf (mods K) (mk 1 0 0 0 1 0 0 0 0 0 0) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 0 0 0 1 0 0 0 0 0 0), ChOK K V (mk 1 0 0 0 1 0 0 0 0 0 0) ch := by
  rw [ch_si1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  exact det_ok V _ (.col0 0 (by omega)) (by rk) (by vl)

theorem w_next {c : Nat} (hc : c ≤ K) (hV : c < K ∨ V.W K = V.D K) : V.D (min K (c + 1)) = V.W c := by
  by_cases h : c < K
  · rw [V.wd c h, Nat.min_eq_right (by omega)]
  · have : c = K := by omega
    subst this
    rcases hV with h' | h'
    · omega
    · rw [Nat.min_eq_left (by omega)]; exact h'.symm

theorem step_col0 (c : Nat) (hc : c ≤ K) (hV : c < K ∨ V.W K = V.D K) :
    choicesOf (mods K) (mk 2 0 0 1 1 0 0 0 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 2 0 0 1 1 0 0 0 0 c c), ChOK K V (mk 2 0 0 1 1 0 0 0 0 c c) ch := by
  rw [ch_col0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
  · exact det_ok V _ (.d22 _ (by omega) (by omega)) (by rk) (by vl; exact w_next V hK hc hV)
  · exact det_ok V _ (.col1 c hc) (by rk) (by vl)

theorem step_col1 (c : Nat) (hc : c ≤ K) (hV : c < K ∨ V.W K = V.D K) :
    choicesOf (mods K) (mk 2 1 1 1 1 1 1 0 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 2 1 1 1 1 1 1 0 0 c c), ChOK K V (mk 2 1 1 1 1 1 1 0 0 c c) ch := by
  rw [ch_col1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  exact det_ok V _ (.d22 _ (by omega) (by omega)) (by rk) (by vl; exact w_next V hK hc hV)

theorem step_d22 (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) :
    choicesOf (mods K) (mk 0 0 0 2 2 0 0 0 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 2 2 0 0 0 0 c c), ChOK K V (mk 0 0 0 2 2 0 0 0 0 c c) ch := by
  rw [ch_d22 c h1 h2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
  · refine draw_ok V _ _ h2 (fun u hu => .d32 u c h1 h2 hu) ?_ 0 (Nat.two_pow_pos c) (by rk) (by vl)
    rw [wsum_draw_const _ _ (V.D c) _ _ (fun u _ => by vl), pw_mul, Rat.one_mul]; vl
  · refine draw_ok V _ _ h2 (fun u hu => .d23 u c h1 h2 hu) ?_ 0 (Nat.two_pow_pos c) (by rk) (by vl)
    rw [wsum_draw_const _ _ (V.D c) _ _ (fun u _ => by vl), pw_mul, Rat.one_mul]; vl

theorem draw_mix (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) :
    pw c * (((2 ^ c : Nat) : Rat) * V.Div c + (V.W c - V.Div c)) = V.D c := by
  rw [V.recur c h1 h2]
  have := pw_mul c
  have e : pw c * (((2 ^ c : Nat) : Rat) * V.Div c + (V.W c - V.Div c)) =
      (pw c * ((2 ^ c : Nat) : Rat)) * V.Div c + pw c * (V.W c - V.Div c) := by grind
  rw [e, this]; grind

theorem step_d32 (v c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) (hv : v < 2 ^ c) :
    choicesOf (mods K) (mk 0 0 0 3 2 0 0 v 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 3 2 0 0 v 0 c c), ChOK K V (mk 0 0 0 3 2 0 0 v 0 c c) ch := by
  have h22 := two_le_pow h1
  have hP := pK_ge hK
  rw [ch_d32 v c h1 h2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  refine draw_ok V _ _ h2 (fun u hu => .e 0 v u c (by omega) h1 h2 hv hu) ?_ (if v = 0 then 1 else 0)
    (by split <;> omega) ?_ ?_
  · rw [wsum_draw_if _ v hv _ (V.W c) (V.Div c) _ _ (fun u _ => by
      simp only [val, mk]; by_cases h : u = v <;> simp [h, @eq_comm _ v u]), draw_mix V hK c h1 h2]; vl
  · by_cases h : v = 0 <;> simp [h, rank, mk, cntE] <;> omega
  · intro hp; by_cases h : v = 0 <;> simp [h, val, mk] <;> (simp [val, mk] at hp; exact V.pos c h1 h2 hp)

theorem step_d23 (v c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) (hv : v < 2 ^ c) :
    choicesOf (mods K) (mk 0 0 0 2 3 0 0 0 v c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 2 3 0 0 0 v c c), ChOK K V (mk 0 0 0 2 3 0 0 0 v c c) ch := by
  have h22 := two_le_pow h1
  have hP := pK_ge hK
  rw [ch_d23 v c h1 h2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  refine draw_ok V _ _ h2 (fun u hu => .e 0 u v c (by omega) h1 h2 hu hv) ?_ (if v = 0 then 1 else 0)
    (by split <;> omega) ?_ ?_
  · rw [wsum_draw_if _ v hv _ (V.W c) (V.Div c) _ _ (fun u _ => by
      simp only [val, mk]; by_cases h : u = v <;> simp [h]), draw_mix V hK c h1 h2]; vl
  · by_cases h : v = 0 <;> simp [h, @eq_comm _ 0 v, rank, mk, cntE] <;> omega
  · intro hp; by_cases h : v = 0 <;> simp [h, @eq_comm _ 0 v, val, mk] <;> (simp [val, mk] at hp; exact V.pos c h1 h2 hp)

theorem step_e (t v0 v1 c : Nat) (ht : t ≤ 2) (h1 : 1 ≤ c) (h2 : c ≤ K) (hv0 : v0 < 2 ^ c) (hv1 : v1 < 2 ^ c) :
    choicesOf (mods K) (mk 0 0 0 3 3 t t v0 v1 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 3 3 t t v0 v1 c c), ChOK K V (mk 0 0 0 3 3 t t v0 v1 c c) ch := by
  have hP := pK_ge hK
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · rw [ch_e_lt t v0 v1 c ht2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    refine det_ok V _ (.e _ v0 v1 c (by omega) h1 h2 hv0 hv1) ?_ (by vl)
    by_cases hb : v0 = v1 <;> simp [hb, rank, mk, cntE, ht2] <;> split <;> omega
  obtain rfl : t = 2 := by omega
  rcases Nat.eq_zero_or_pos v0 with rfl | p0 <;> rcases Nat.eq_zero_or_pos v1 with rfl | p1
  · rw [ch_e_00]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
    · exact det_ok V _ (.s0 c h1 h2) (by rk) (by vl)
    · exact det_ok V _ (.s1 c h1 h2) (by rk) (by vl)
  · rw [ch_e_0p v1 c p1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    have : v1 ≠ 0 := by omega
    refine det_ok V _ (.g1a 0 0 3 2 v1 c c (by omega) (by omega)
      ⟨h1, by omega, h2, Or.inr ⟨rfl, by omega⟩, hv1⟩ (fun _ => ⟨rfl, rfl, this⟩)) ?_ ?_
    · simp [rank, mk, cntE, wp, this, @eq_comm _ 0 v1]; omega
    · simp [val, mk, this, @eq_comm _ 0 v1]
  · rw [ch_e_p0 v0 c p0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    have : v0 ≠ 0 := by omega
    refine det_ok V _ (.g1b 0 0 3 2 v0 c c (by omega) (by omega)
      ⟨h1, by omega, h2, Or.inr ⟨rfl, by omega⟩, hv0⟩ (fun _ => ⟨rfl, rfl, this⟩)) ?_ ?_
    · simp [rank, mk, cntE, wp, this]; omega
    · simp [val, mk, this]
  · rw [ch_e_pos v0 v1 c p0 p1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    have hb : (v0 - 1 = v1 - 1) ↔ (v0 = v1) := by omega
    refine det_ok V _ (.e 1 _ _ c (by omega) h1 h2 (by omega) (by omega)) ?_ (by simp [val, mk, hb])
    by_cases h : v0 = v1
    · subst h; simp [rank, mk, cntE]; omega
    · simp [rank, mk, cntE, h, hb]; omega

theorem step_s0 (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) :
    choicesOf (mods K) (mk 1 0 0 1 3 0 2 0 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 0 0 1 3 0 2 0 0 c c), ChOK K V (mk 1 0 0 1 3 0 2 0 0 c c) ch := by
  rw [ch_s0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  exact det_ok V _ (.col0 c h2) (by rk) (by vl)

theorem step_s1 (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ K) :
    choicesOf (mods K) (mk 1 0 0 3 1 2 0 0 0 c c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 0 0 3 1 2 0 0 0 c c), ChOK K V (mk 1 0 0 3 1 2 0 0 0 c c) ch := by
  rw [ch_s1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
  exact det_ok V _ (.col0 c h2) (by rk) (by vl)

end

/-! ### Once the stations have drawn differently -/

section
variable {K : Nat} (V : Vals K)

theorem val_g1a {y1 xa sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hcc : c ≤ cdw)
    (hn : xa = 0 → xw = 2 → bcw ≠ 0) : val V (mk 1 y1 0 1 sw xa xw 0 bcw c cdw) = V.Div c := by
  rcases hs with rfl | rfl <;> simp [val, mk, Nat.min_eq_left hcc]
  intro h1 h2 h3; exact absurd h3 (hn h1 h2)
theorem val_g1b {y1 xa sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hcc : c ≤ cdw)
    (hn : xa = 0 → xw = 2 → bcw ≠ 0) : val V (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c) = V.Div c := by
  rcases hs with rfl | rfl <;> simp [val, mk, Nat.min_eq_right hcc]
  intro h1 h2 h3; exact absurd h3 (hn h1 h2)
theorem val_g2a {sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hcc : c ≤ cdw) :
    val V (mk 0 0 0 4 sw 0 xw 0 bcw c cdw) = V.Div c := by
  rcases hs with rfl | rfl <;> simp [val, mk, Nat.min_eq_left hcc]
theorem val_g2b {sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hcc : c ≤ cdw) :
    val V (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c) = V.Div c := by
  rcases hs with rfl | rfl <;> simp [val, mk, Nat.min_eq_right hcc]
theorem val_g3a {y1 xw c cdw : Nat} (hcc : c ≤ cdw) : val V (mk 1 y1 0 4 1 0 xw 0 0 c cdw) = V.Div c := by
  simp [val, mk, Nat.min_eq_left hcc]
theorem val_g3b {y1 xw c cdw : Nat} (hcc : c ≤ cdw) : val V (mk 1 y1 0 1 4 xw 0 0 0 cdw c) = V.Div c := by
  simp [val, mk, Nat.min_eq_right hcc]
theorem val_done {c0 c1 : Nat} : val V (mk 0 0 0 4 4 0 0 0 0 c0 c1) = V.Div (min c0 c1) := by
  simp [val, mk]

theorem rank_g1a {y1 xa sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hn : xa = 0 → xw = 2 → bcw ≠ 0) :
    rank K (mk 1 y1 0 1 sw xa xw 0 bcw c cdw) = 33 + pK K + 4 * (30 - xa) + wp sw xw bcw := by
  rcases hs with rfl | rfl <;> simp [rank, mk]
  intro h1 h2 h3; exact absurd h3 (hn h1 h2)
theorem rank_g1b {y1 xa sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) (hn : xa = 0 → xw = 2 → bcw ≠ 0) :
    rank K (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c) = 33 + pK K + 4 * (30 - xa) + wp sw xw bcw := by
  rcases hs with rfl | rfl <;> simp [rank, mk]
  intro h1 h2 h3; exact absurd h3 (hn h1 h2)
theorem rank_g2a {sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) :
    rank K (mk 0 0 0 4 sw 0 xw 0 bcw c cdw) = 32 + cntW sw xw bcw := by
  rcases hs with rfl | rfl <;> simp [rank, mk]
theorem rank_g2b {sw xw bcw c cdw : Nat} (hs : sw = 2 ∨ sw = 3) :
    rank K (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c) = 32 + cntW sw xw bcw := by
  rcases hs with rfl | rfl <;> simp [rank, mk]
theorem rank_g3a {y1 xw c cdw : Nat} : rank K (mk 1 y1 0 4 1 0 xw 0 0 c cdw) = 1 + (30 - xw) := by
  simp [rank, mk]
theorem rank_g3b {y1 xw c cdw : Nat} : rank K (mk 1 y1 0 1 4 xw 0 0 0 cdw c) = 1 + (30 - xw) := by
  simp [rank, mk]
theorem rank_done {c0 c1 : Nat} : rank K (mk 0 0 0 4 4 0 0 0 0 c0 c1) = 0 := by simp [rank, mk]

theorem cntW_le {c sw xw bcw cdw : Nat} (hK : 1 ≤ K) (hB : Behind K c sw xw bcw cdw) : cntW sw xw bcw ≤ pK K := by
  obtain ⟨_, _, hcK, hsx, hbc⟩ := hB
  have := pow_le_K hcK; have := pK_eq K; have := pK_ge hK
  unfold cntW; split
  · omega
  · split <;> omega

end

section
variable {K : Nat} (V : Vals K) (hK : 1 ≤ K)
include hK

theorem step_g1a (y1 xa sw xw bcw c cdw : Nat) (hxa : xa ≤ 30) (hy : 1 ≤ xa → 1 ≤ y1)
    (hB : Behind K c sw xw bcw cdw) (h0 : xa = 0 → sw = 3 ∧ xw = 2 ∧ bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 1 sw xa xw 0 bcw c cdw) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 y1 0 1 sw xa xw 0 bcw c cdw), ChOK K V (mk 1 y1 0 1 sw xa xw 0 bcw c cdw) ch := by
  have hP := pK_ge hK
  have hW := cntW_le hK hB
  obtain ⟨hc1, hcc, hcK, hsx, hbc⟩ := hB
  have hpw := pow_le_K hcK
  have hPe := pK_eq K
  have hn : xa = 0 → xw = 2 → bcw ≠ 0 := fun h _ => (h0 h).2.2
  have hs : sw = 2 ∨ sw = 3 := by omega
  have hvs := val_g1a V (y1 := y1) hs hcc hn
  have hrs := rank_g1a (K := K) (y1 := y1) (c := c) (cdw := cdw) hs hn
  rcases hsx with ⟨rfl, rfl⟩ | ⟨rfl, hxw⟩
  · have hxa1 : 1 ≤ xa := by
      rcases Nat.eq_zero_or_pos xa with h | h
      · have := (h0 h).1; omega
      · exact h
    have hd : ∀ x, x ≤ 30 → 1 ≤ x → (1 ≤ x → 1 ≤ y1) →
        ChOK K V (mk 1 y1 0 1 2 x 0 0 bcw c cdw) ("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 1 3 x 0 0 u c cdw)) := by
      intro x hx hx1 hyx
      refine draw_ok' V _ _ hcK (val_g1a V (Or.inl rfl) hcc (by omega)) (rank_g1a (Or.inl rfl) (by omega))
        (fun u hu => .g1a y1 x 3 0 u c cdw hx hyx ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hu⟩
        (by omega)) ?_ 0 (Nat.two_pow_pos _) ?_ ?_
      · rw [wsum_draw_const _ _ (V.Div c) _ _ (fun u _ => val_g1a V (Or.inr rfl) hcc (by omega)), pw_mul, Rat.one_mul]
      · rw [rank_g1a (Or.inr rfl) (by omega)]; simp [wp]
      · rw [val_g1a V (Or.inr rfl) hcc (by omega)]; exact id
    rcases Nat.lt_or_ge xa 30 with hlt | hge
    · rw [g1a_draw y1 xa bcw c cdw hlt (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
      exact hd xa hxa hxa1 hy
    · obtain rfl : xa = 30 := by omega
      rw [g1a_drawend y1 bcw c cdw (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
      · exact hd 30 (by omega) (by omega) hy
      · refine det_ok' V _ hvs hrs (.g2a 2 0 bcw c cdw ⟨hc1, hcc, hcK, Or.inl ⟨rfl, rfl⟩, hbc⟩) ?_ (val_g2a V (Or.inl rfl) hcc)
        rw [rank_g2a (Or.inl rfl)]; simp [cntW, wp]; omega
  · -- waiting
    rcases Nat.lt_or_ge xw 2 with hx2 | hx2
    · rcases Nat.lt_or_ge xa 30 with hlt | hge
      · rw [g1a_time0 y1 xa xw bcw c cdw hlt hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g1a _ _ 3 (xw + 1) bcw c cdw (by omega) (by omega)
          ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩ (by omega)) ?_ (val_g1a V (Or.inr rfl) hcc (by omega))
        rw [rank_g1a (Or.inr rfl) (by omega)]; simp only [wp]; (repeat' split) <;> omega
      · obtain rfl : xa = 30 := by omega
        rw [g1a_end0 y1 xw bcw c cdw hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g2a 3 xw bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
          (val_g2a V (Or.inr rfl) hcc)
        rw [rank_g2a (Or.inr rfl)]
        have := cntW_le (K := K) (c := c) (cdw := cdw) hK ⟨hc1, hcc, hcK, Or.inr ⟨rfl, (by omega : xw ≤ 2)⟩, hbc⟩
        simp only [wp]; (repeat' split) <;> omega
    · obtain rfl : xw = 2 := by omega
      rcases Nat.eq_zero_or_pos bcw with hb | hb
      · subst hb
        have hxa1 : 1 ≤ xa := by
          rcases Nat.eq_zero_or_pos xa with h | h
          · have := (h0 h).2.2; omega
          · exact h
        have hy1 := hy hxa1
        have hbusy : ChOK K V (mk 1 y1 0 1 3 xa 2 0 0 c cdw) ("busy2", [(1, mk 1 y1 0 1 2 xa 0 0 0 c (min K (cdw + 1)))]) := by
          refine det_ok' V _ hvs hrs (.g1a _ _ 2 0 0 c _ hxa hy ⟨hc1, by omega, by omega, Or.inl ⟨rfl, rfl⟩, Nat.two_pow_pos _⟩
            (by omega)) ?_ ?_
          · rw [rank_g1a (Or.inl rfl) (by omega)]; simp [wp]
          · rw [val_g1a V (Or.inl rfl) (by omega) (by omega)]
        rcases Nat.lt_or_ge xa 30 with hlt | hge
        · rw [g1a_busy y1 xa c cdw hlt hy1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          exact hbusy
        · obtain rfl : xa = 30 := by omega
          rw [g1a_endbusy y1 c cdw hy1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
          · refine det_ok' V _ hvs hrs (.g2a 3 2 0 c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
              (val_g2a V (Or.inr rfl) hcc)
            rw [rank_g2a (Or.inr rfl)]; simp [cntW, wp]; omega
          · exact hbusy
      · have hb0 : bcw ≠ 0 := by omega
        rcases Nat.lt_or_ge xa 30 with hlt | hge
        · rw [g1a_time1 y1 xa bcw c cdw hlt hb0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          refine det_ok' V _ hvs hrs (.g1a _ _ 3 1 (bcw - 1) c cdw (by omega) (by omega)
            ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, by omega⟩ (by omega)) ?_ (val_g1a V (Or.inr rfl) hcc (by omega))
          rw [rank_g1a (Or.inr rfl) (by omega)]; simp only [wp]; (repeat' split) <;> omega
        · obtain rfl : xa = 30 := by omega
          rw [g1a_end1 y1 bcw c cdw hb0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          refine det_ok' V _ hvs hrs (.g2a 3 2 bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
            (val_g2a V (Or.inr rfl) hcc)
          rw [rank_g2a (Or.inr rfl)]
          have := cntW_le (K := K) (c := c) (cdw := cdw) hK ⟨hc1, hcc, hcK, Or.inr ⟨rfl, (by omega : 2 ≤ 2)⟩, hbc⟩
          simp only [wp]; (repeat' split) <;> omega


theorem step_g1b (y1 xa sw xw bcw c cdw : Nat) (hxa : xa ≤ 30) (hy : 1 ≤ xa → 1 ≤ y1)
    (hB : Behind K c sw xw bcw cdw) (h0 : xa = 0 → sw = 3 ∧ xw = 2 ∧ bcw ≠ 0) :
    choicesOf (mods K) (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c), ChOK K V (mk 1 y1 0 sw 1 xw xa bcw 0 cdw c) ch := by
  have hP := pK_ge hK
  have hW := cntW_le hK hB
  obtain ⟨hc1, hcc, hcK, hsx, hbc⟩ := hB
  have hpw := pow_le_K hcK
  have hPe := pK_eq K
  have hn : xa = 0 → xw = 2 → bcw ≠ 0 := fun h _ => (h0 h).2.2
  have hs : sw = 2 ∨ sw = 3 := by omega
  have hvs := val_g1b V (y1 := y1) hs hcc hn
  have hrs := rank_g1b (K := K) (y1 := y1) (c := c) (cdw := cdw) hs hn
  rcases hsx with ⟨rfl, rfl⟩ | ⟨rfl, hxw⟩
  · have hxa1 : 1 ≤ xa := by
      rcases Nat.eq_zero_or_pos xa with h | h
      · have := (h0 h).1; omega
      · exact h
    have hd : ∀ x, x ≤ 30 → 1 ≤ x → (1 ≤ x → 1 ≤ y1) →
        ChOK K V (mk 1 y1 0 2 1 0 x bcw 0 cdw c) ("", (List.range (2 ^ cdw)).map fun u => (pw cdw, mk 1 y1 0 3 1 0 x u 0 cdw c)) := by
      intro x hx hx1 hyx
      refine draw_ok' V _ _ hcK (val_g1b V (Or.inl rfl) hcc (by omega)) (rank_g1b (Or.inl rfl) (by omega))
        (fun u hu => .g1b y1 x 3 0 u c cdw hx hyx ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hu⟩
        (by omega)) ?_ 0 (Nat.two_pow_pos _) ?_ ?_
      · rw [wsum_draw_const _ _ (V.Div c) _ _ (fun u _ => val_g1b V (Or.inr rfl) hcc (by omega)), pw_mul, Rat.one_mul]
      · rw [rank_g1b (Or.inr rfl) (by omega)]; simp [wp]
      · rw [val_g1b V (Or.inr rfl) hcc (by omega)]; exact id
    rcases Nat.lt_or_ge xa 30 with hlt | hge
    · rw [g1b_draw y1 xa bcw c cdw hlt (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
      exact hd xa hxa hxa1 hy
    · obtain rfl : xa = 30 := by omega
      rw [g1b_drawend y1 bcw c cdw (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
      · exact hd 30 (by omega) (by omega) hy
      · refine det_ok' V _ hvs hrs (.g2b 2 0 bcw c cdw ⟨hc1, hcc, hcK, Or.inl ⟨rfl, rfl⟩, hbc⟩) ?_ (val_g2b V (Or.inl rfl) hcc)
        rw [rank_g2b (Or.inl rfl)]; simp [cntW, wp]; omega
  · -- waiting
    rcases Nat.lt_or_ge xw 2 with hx2 | hx2
    · rcases Nat.lt_or_ge xa 30 with hlt | hge
      · rw [g1b_time0 y1 xa xw bcw c cdw hlt hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g1b _ _ 3 (xw + 1) bcw c cdw (by omega) (by omega)
          ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩ (by omega)) ?_ (val_g1b V (Or.inr rfl) hcc (by omega))
        rw [rank_g1b (Or.inr rfl) (by omega)]; simp only [wp]; (repeat' split) <;> omega
      · obtain rfl : xa = 30 := by omega
        rw [g1b_end0 y1 xw bcw c cdw hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g2b 3 xw bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
          (val_g2b V (Or.inr rfl) hcc)
        rw [rank_g2b (Or.inr rfl)]
        have := cntW_le (K := K) (c := c) (cdw := cdw) hK ⟨hc1, hcc, hcK, Or.inr ⟨rfl, (by omega : xw ≤ 2)⟩, hbc⟩
        simp only [wp]; (repeat' split) <;> omega
    · obtain rfl : xw = 2 := by omega
      rcases Nat.eq_zero_or_pos bcw with hb | hb
      · subst hb
        have hxa1 : 1 ≤ xa := by
          rcases Nat.eq_zero_or_pos xa with h | h
          · have := (h0 h).2.2; omega
          · exact h
        have hy1 := hy hxa1
        have hbusy : ChOK K V (mk 1 y1 0 3 1 2 xa 0 0 cdw c) ("busy1", [(1, mk 1 y1 0 2 1 0 xa 0 0 (min K (cdw + 1)) c)]) := by
          refine det_ok' V _ hvs hrs (.g1b _ _ 2 0 0 c _ hxa hy ⟨hc1, by omega, by omega, Or.inl ⟨rfl, rfl⟩, Nat.two_pow_pos _⟩
            (by omega)) ?_ ?_
          · rw [rank_g1b (Or.inl rfl) (by omega)]; simp [wp]
          · rw [val_g1b V (Or.inl rfl) (by omega) (by omega)]
        rcases Nat.lt_or_ge xa 30 with hlt | hge
        · rw [g1b_busy y1 xa c cdw hlt hy1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          exact hbusy
        · obtain rfl : xa = 30 := by omega
          rw [g1b_endbusy y1 c cdw hy1]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch (rfl | rfl)
          · exact hbusy
          · refine det_ok' V _ hvs hrs (.g2b 3 2 0 c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
              (val_g2b V (Or.inr rfl) hcc)
            rw [rank_g2b (Or.inr rfl)]; simp [cntW, wp]; omega
      · have hb0 : bcw ≠ 0 := by omega
        rcases Nat.lt_or_ge xa 30 with hlt | hge
        · rw [g1b_time1 y1 xa bcw c cdw hlt hb0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          refine det_ok' V _ hvs hrs (.g1b _ _ 3 1 (bcw - 1) c cdw (by omega) (by omega)
            ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, by omega⟩ (by omega)) ?_ (val_g1b V (Or.inr rfl) hcc (by omega))
          rw [rank_g1b (Or.inr rfl) (by omega)]; simp only [wp]; (repeat' split) <;> omega
        · obtain rfl : xa = 30 := by omega
          rw [g1b_end1 y1 bcw c cdw hb0]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
          refine det_ok' V _ hvs hrs (.g2b 3 2 bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
            (val_g2b V (Or.inr rfl) hcc)
          rw [rank_g2b (Or.inr rfl)]
          have := cntW_le (K := K) (c := c) (cdw := cdw) hK ⟨hc1, hcc, hcK, Or.inr ⟨rfl, (by omega : 2 ≤ 2)⟩, hbc⟩
          simp only [wp]; (repeat' split) <;> omega


theorem step_g2a (sw xw bcw c cdw : Nat) (hB : Behind K c sw xw bcw cdw) :
    choicesOf (mods K) (mk 0 0 0 4 sw 0 xw 0 bcw c cdw) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 4 sw 0 xw 0 bcw c cdw), ChOK K V (mk 0 0 0 4 sw 0 xw 0 bcw c cdw) ch := by
  obtain ⟨hc1, hcc, hcK, hsx, hbc⟩ := hB
  have hs : sw = 2 ∨ sw = 3 := by omega
  have hvs := val_g2a V (xw := xw) (bcw := bcw) hs hcc
  have hrs := rank_g2a (K := K) (xw := xw) (bcw := bcw) (c := c) (cdw := cdw) hs
  rcases hsx with ⟨rfl, rfl⟩ | ⟨rfl, hxw⟩
  · rw [g2a_draw bcw c cdw (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    refine draw_ok' V _ _ hcK hvs hrs (fun u hu => .g2a 3 0 u c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hu⟩) ?_
      0 (Nat.two_pow_pos _) ?_ ?_
    · rw [wsum_draw_const _ _ (V.Div c) _ _ (fun u _ => val_g2a V (Or.inr rfl) hcc), pw_mul, Rat.one_mul]
    · rw [rank_g2a (Or.inr rfl)]; simp [cntW]
    · rw [val_g2a V (Or.inr rfl) hcc]; exact id
  · rcases Nat.lt_or_ge xw 2 with hx2 | hx2
    · rw [g2a_time0 xw bcw c cdw hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
      refine det_ok' V _ hvs hrs (.g2a 3 (xw + 1) bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
        (val_g2a V (Or.inr rfl) hcc)
      rw [rank_g2a (Or.inr rfl)]; simp only [cntW]; (repeat' split) <;> omega
    · obtain rfl : xw = 2 := by omega
      rcases Nat.eq_zero_or_pos bcw with hb | hb
      · subst hb
        rw [g2a_send c cdw]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g3a 0 0 c cdw (by omega) hc1 hcc hcK) ?_ (val_g3a V hcc)
        rw [rank_g3a]; simp [cntW]
      · rw [g2a_time1 bcw c cdw (by omega)]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g2a 3 1 (bcw - 1) c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, by omega⟩) ?_
          (val_g2a V (Or.inr rfl) hcc)
        rw [rank_g2a (Or.inr rfl)]; simp only [cntW]; (repeat' split) <;> omega

theorem step_g3a (y1 xw c cdw : Nat) (hxw : xw ≤ 30) (hc1 : 1 ≤ c) (hcc : c ≤ cdw) (hcK : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 4 1 0 xw 0 0 c cdw) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 y1 0 4 1 0 xw 0 0 c cdw), ChOK K V (mk 1 y1 0 4 1 0 xw 0 0 c cdw) ch := by
  have hvs := val_g3a V (y1 := y1) (xw := xw) hcc
  have hrs := rank_g3a (K := K) (y1 := y1) (xw := xw) (c := c) (cdw := cdw)
  rcases Nat.lt_or_ge xw 30 with hx | hx
  · rw [g3a_time y1 xw c cdw hx]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    exact det_ok' V _ hvs hrs (.g3a _ _ c cdw (by omega) hc1 hcc hcK) (by rw [rank_g3a]; omega) (val_g3a V hcc)
  · obtain rfl : xw = 30 := by omega
    rw [g3a_end y1 c cdw]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    exact det_ok' V _ hvs hrs (.done c cdw hc1 (by omega) (by omega) hcK) (by rw [rank_done]; omega)
      (by rw [val_done, Nat.min_eq_left hcc])

theorem step_g2b (sw xw bcw c cdw : Nat) (hB : Behind K c sw xw bcw cdw) :
    choicesOf (mods K) (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c), ChOK K V (mk 0 0 0 sw 4 xw 0 bcw 0 cdw c) ch := by
  obtain ⟨hc1, hcc, hcK, hsx, hbc⟩ := hB
  have hs : sw = 2 ∨ sw = 3 := by omega
  have hvs := val_g2b V (xw := xw) (bcw := bcw) hs hcc
  have hrs := rank_g2b (K := K) (xw := xw) (bcw := bcw) (c := c) (cdw := cdw) hs
  rcases hsx with ⟨rfl, rfl⟩ | ⟨rfl, hxw⟩
  · rw [g2b_draw bcw c cdw (by omega) hcK]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    refine draw_ok' V _ _ hcK hvs hrs (fun u hu => .g2b 3 0 u c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hu⟩) ?_
      0 (Nat.two_pow_pos _) ?_ ?_
    · rw [wsum_draw_const _ _ (V.Div c) _ _ (fun u _ => val_g2b V (Or.inr rfl) hcc), pw_mul, Rat.one_mul]
    · rw [rank_g2b (Or.inr rfl)]; simp [cntW]
    · rw [val_g2b V (Or.inr rfl) hcc]; exact id
  · rcases Nat.lt_or_ge xw 2 with hx2 | hx2
    · rw [g2b_time0 xw bcw c cdw hx2]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
      refine det_ok' V _ hvs hrs (.g2b 3 (xw + 1) bcw c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, hbc⟩) ?_
        (val_g2b V (Or.inr rfl) hcc)
      rw [rank_g2b (Or.inr rfl)]; simp only [cntW]; (repeat' split) <;> omega
    · obtain rfl : xw = 2 := by omega
      rcases Nat.eq_zero_or_pos bcw with hb | hb
      · subst hb
        rw [g2b_send c cdw]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g3b 0 0 c cdw (by omega) hc1 hcc hcK) ?_ (val_g3b V hcc)
        rw [rank_g3b]; simp [cntW]
      · rw [g2b_time1 bcw c cdw (by omega)]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
        refine det_ok' V _ hvs hrs (.g2b 3 1 (bcw - 1) c cdw ⟨hc1, hcc, hcK, Or.inr ⟨rfl, by omega⟩, by omega⟩) ?_
          (val_g2b V (Or.inr rfl) hcc)
        rw [rank_g2b (Or.inr rfl)]; simp only [cntW]; (repeat' split) <;> omega

theorem step_g3b (y1 xw c cdw : Nat) (hxw : xw ≤ 30) (hc1 : 1 ≤ c) (hcc : c ≤ cdw) (hcK : cdw ≤ K) :
    choicesOf (mods K) (mk 1 y1 0 1 4 xw 0 0 0 cdw c) ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) (mk 1 y1 0 1 4 xw 0 0 0 cdw c), ChOK K V (mk 1 y1 0 1 4 xw 0 0 0 cdw c) ch := by
  have hvs := val_g3b V (y1 := y1) (xw := xw) hcc
  have hrs := rank_g3b (K := K) (y1 := y1) (xw := xw) (c := c) (cdw := cdw)
  rcases Nat.lt_or_ge xw 30 with hx | hx
  · rw [g3b_time y1 xw c cdw hx]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    exact det_ok' V _ hvs hrs (.g3b _ _ c cdw (by omega) hc1 hcc hcK) (by rw [rank_g3b]; omega) (val_g3b V hcc)
  · obtain rfl : xw = 30 := by omega
    rw [g3b_end y1 c cdw]; refine ⟨by simp, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ch rfl
    exact det_ok' V _ hvs hrs (.done cdw c (by omega) hcK hc1 (by omega)) (by rw [rank_done]; omega)
      (by rw [val_done, Nat.min_eq_right hcc])

end

/-! ## Every reachable state -/

theorem step {K : Nat} (V : Vals K) (hK : 1 ≤ K) {s : St} (hs : Inv K s) (hd : ¬ (s.s[0]! = 4 ∧ s.s[1]! = 4))
    (hV : V.W K = V.D K ∨ ¬ (s.b = 2 ∧ s.cd[0]! = K)) :
    choicesOf (mods K) s ≠ [] ∧ ∀ ch ∈ choicesOf (mods K) s, ChOK K V s ch := by
  cases hs with
  | init => exact step_init V hK
  | si0 => exact step_si0 V hK
  | si1 => exact step_si1 V hK
  | col0 c hc => exact step_col0 V hK c hc (by rcases hV with h | h; exact Or.inr h; simp [mk] at h; omega)
  | col1 c hc => exact step_col1 V hK c hc (by rcases hV with h | h; exact Or.inr h; simp [mk] at h; omega)
  | d22 c h1 h2 => exact step_d22 V hK c h1 h2
  | d32 v c h1 h2 hv => exact step_d32 V hK v c h1 h2 hv
  | d23 v c h1 h2 hv => exact step_d23 V hK v c h1 h2 hv
  | e t v0 v1 c ht h1 h2 hv0 hv1 => exact step_e V hK t v0 v1 c ht h1 h2 hv0 hv1
  | s0 c h1 h2 => exact step_s0 V hK c h1 h2
  | s1 c h1 h2 => exact step_s1 V hK c h1 h2
  | g1a y1 xa sw xw bcw c cdw a b d e => exact step_g1a V hK y1 xa sw xw bcw c cdw a b d e
  | g1b y1 xa sw xw bcw c cdw a b d e => exact step_g1b V hK y1 xa sw xw bcw c cdw a b d e
  | g2a sw xw bcw c cdw hB => exact step_g2a V hK sw xw bcw c cdw hB
  | g2b sw xw bcw c cdw hB => exact step_g2b V hK sw xw bcw c cdw hB
  | g3a y1 xw c cdw a b d e => exact step_g3a V hK y1 xw c cdw a b d e
  | g3b y1 xw c cdw a b d e => exact step_g3b V hK y1 xw c cdw a b d e
  | done c0 c1 _ _ _ _ => exact absurd ⟨by simp [mk], by simp [mk]⟩ hd

theorem val_01 {K : Nat} (V : Vals K) (s : St) : 0 ≤ val V s ∧ val V s ≤ 1 := by
  have h1 := V.W01; have h2 := V.Div01; have h3 := V.D01
  simp only [val]
  generalize s.s[0]! = s0; generalize s.s[1]! = s1; generalize s.cd[0]! = c0; generalize s.cd[1]! = c1
  generalize s.bc[0]! = b0; generalize s.bc[1]! = b1; generalize s.x[0]! = x0; generalize s.x[1]! = x1
  (repeat' split) <;> first | exact h1 _ | exact h2 _ | exact h3 _

/-- The rank's bound. -/
def M (K : Nat) : Nat := 165 + 3 * pK K

theorem rank_le {K : Nat} (hK : 1 ≤ K) {s : St} (hs : Inv K s) : rank K s ≤ M K := by
  have hP := pK_ge hK; have hPe := pK_eq K
  unfold M
  cases hs with
  | e t v0 v1 c ht h1 h2 hv0 hv1 =>
    have := pow_le_K h2; have := Nat.two_pow_pos c
    simp only [rank, mk, cntE]; simp; (repeat' split) <;> omega
  | g1a y1 xa sw xw bcw c cdw a b d e =>
    have := rank_g1a (K := K) (y1 := y1) (c := c) (cdw := cdw) (xa := xa) (xw := xw) (bcw := bcw) (sw := sw)
      (by obtain ⟨_, _, _, h, _⟩ := d; omega) (fun h _ => (e h).2.2)
    rw [this]; simp only [wp]; (repeat' split) <;> omega
  | g1b y1 xa sw xw bcw c cdw a b d e =>
    have := rank_g1b (K := K) (y1 := y1) (c := c) (cdw := cdw) (xa := xa) (xw := xw) (bcw := bcw) (sw := sw)
      (by obtain ⟨_, _, _, h, _⟩ := d; omega) (fun h _ => (e h).2.2)
    rw [this]; simp only [wp]; (repeat' split) <;> omega
  | g2a sw xw bcw c cdw hB =>
    have := cntW_le hK hB
    rw [rank_g2a (by obtain ⟨_, _, _, h, _⟩ := hB; omega)]; omega
  | g2b sw xw bcw c cdw hB =>
    have := cntW_le hK hB
    rw [rank_g2b (by obtain ⟨_, _, _, h, _⟩ := hB; omega)]; omega
  | g3a => rw [rank_g3a]; omega
  | g3b => rw [rank_g3b]; omega
  | done => rw [rank_done]; omega
  | _ => simp [rank, mk]; omega

/-! ## Certificates from the steps -/

section
variable {K : Nat}

/-- In a chain `C'` over the reachable states, each state outside `goal` either loops with value 0 or has
only choices `ChOK` accepts. -/
def Local (K : Nat) (C' : ChainOf Rat St) (goal : St → Bool) (V : Vals K) : Prop :=
  ∀ s, Inv K s → goal s = false →
    (∃ n, choices C' s = [(n, [(1, s)])] ∧ val V s = 0) ∨ (∀ ch ∈ choices C' s, ChOK K V s ch)

theorem Local.frame {C' : ChainOf Rat St} {goal : St → Bool} {V : Vals K} (L : Local K C' goal V) :
    MFrame C' goal (Inv K) := by
  refine ⟨fun s hs hg c hc pt hpt => ?_, fun s hs hg c hc pt hpt => ?_, fun s hs hg c hc => ?_⟩ <;>
    rcases L s hs hg with ⟨n, he, _⟩ | h
  all_goals first
    | (rw [he] at hc; simp at hc; subst hc; simp at hpt; subst hpt)
    | skip
  · exact hs
  · exact ((h c hc).1 pt hpt).1
  · show (0 : Rat) ≤ 1; decide +kernel
  · exact ((h c hc).1 pt hpt).2
  · rw [he] at hc; simp at hc; subst hc; exact wsum_one_det s _
  · exact (h c hc).2.1

theorem Local.harm {C' : ChainOf Rat St} {goal : St → Bool} {V : Vals K} (L : Local K C' goal V) {s : St}
    (hs : Inv K s) (hg : goal s = false) : ∀ c ∈ choices C' s, wsum c.2 (val V) = val V s := by
  intro c hc
  rcases L s hs hg with ⟨n, he, _⟩ | h
  · rw [he] at hc; simp at hc; subst hc; exact wsum_one_det s _
  · exact (h c hc).2.2.1

theorem Local.prog {C' : ChainOf Rat St} {goal : St → Bool} {V : Vals K} (L : Local K C' goal V) {s : St}
    (hs : Inv K s) (hg : goal s = false) (hx : 0 < val V s) : ∀ c ∈ choices C' s,
      ∃ pt ∈ c.2, pw K ≤ pt.1 ∧ rank K pt.2 < rank K s ∧ (goal pt.2 = true ∨ 0 < val V pt.2) := by
  intro c hc
  rcases L s hs hg with ⟨n, _, h0⟩ | h
  · rw [h0] at hx; exact absurd hx (by decide +kernel)
  · obtain ⟨pt, hpt, h1, h2, h3⟩ := (h c hc).2.2.2
    exact ⟨pt, hpt, h1, h2, Or.inr (h3 hx)⟩

def Local.minCert {C' : ChainOf Rat St} {goal : St → Bool} {V : Vals K} (L : Local K C' goal V) (hK : 1 ≤ K)
    (onGoal : ∀ s, Inv K s → goal s = true → val V s = 1) : MinCert C' goal (val V) :=
  MinCert.ofRanks (Inv K) L.frame (fun s _ => (val_01 V s).1) (fun s _ => (val_01 V s).2) onGoal
    (fun s hs hg c hc => rat_le_of_eq (L.harm hs hg c hc).symm)
    (fun s hs hg => by
      obtain ⟨c, hc⟩ := exists_mem_choices C' s
      exact ⟨c, hc, rat_le_of_eq (L.harm hs hg c hc)⟩)
    (rank K) (M K) (fun _ hs => rank_le hK hs) (pw K) (pw_pos K) (pw_le_one K)
    (fun s hs hg hx c hc => L.prog hs hg hx c hc)

/-- Some choice of each state. -/
def pick (C' : ChainOf Rat St) (s : St) : String × List (Rat × St) :=
  match choices C' s with
  | c :: _ => c
  | [] => default

theorem pick_mem (C' : ChainOf Rat St) (s : St) : pick C' s ∈ choices C' s := by
  unfold pick
  split
  next c l h => rw [h]; simp
  next h => exact absurd h (choices_ne_nil C' s)

def Local.maxCert {C' : ChainOf Rat St} {goal : St → Bool} {V : Vals K} (L : Local K C' goal V) (hK : 1 ≤ K)
    (onGoal : ∀ s, Inv K s → goal s = true → val V s = 1) : MaxCert C' goal (val V) :=
  MaxCert.ofRanks (Inv K) L.frame (fun s _ => (val_01 V s).1) (fun s _ => (val_01 V s).2) onGoal
    (fun s hs hg c hc => rat_le_of_eq (L.harm hs hg c hc))
    (pick C') (fun s _ _ => pick_mem C' s)
    (fun s hs hg => rat_le_of_eq (L.harm hs hg _ (pick_mem C' s)).symm)
    (rank K) (M K) (fun _ hs => rank_le hK hs) (pw K) (pw_pos K) (pw_le_one K)
    (fun s hs hg hx => L.prog hs hg hx _ (pick_mem C' s))

end

/-! ## The two properties' values -/

/-- `1 + 2 + … + n`. -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by grind
  rw [this, Nat.add_mul_div_left _ _ (by omega)]

theorem tri_le {a b : Nat} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- `tri b - tri (c - 1) = c + (tri b - tri c)` for `1 ≤ c ≤ b`. -/
theorem tri_split {b c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ b) : tri b - tri (c - 1) = c + (tri b - tri c) := by
  have e := tri_succ (c - 1)
  rw [Nat.sub_add_cancel h1] at e
  have := tri_le h2
  omega

theorem one_sub_pw_01 (n : Nat) : 0 ≤ 1 - pw n ∧ 1 - pw n ≤ 1 := by
  have := pw_pos n; have := pw_le_one n; constructor <;> grind

theorem pw_zero : pw 0 = 1 := by rw [pw_def]; decide +kernel

/-- `all_before`: every collision but the last is survived with probability `1 - 2^-c`, so from drawing
after the `c`-th collision the stations deliver before a collision at the backoff limit with probability
`1 - 2^-(c + … + K)`. -/
def Vab (K : Nat) : Vals K where
  Div _ := 1
  D c := 1 - pw (tri K - tri (c - 1))
  W c := if c < K then 1 - pw (tri K - tri c) else 0
  recur c h1 h2 := by
    by_cases h : c < K
    · simp only [h, ite_true]; rw [tri_split h1 h2, pw_add]; grind
    · obtain rfl : c = K := by omega
      simp only [Nat.lt_irrefl, ite_false]
      rw [show tri c - tri (c - 1) = c by have := tri_split h1 (Nat.le_refl c); omega]; grind
  wd c h := by simp only [h, ite_true, Nat.add_sub_cancel]
  pos _ _ _ _ := by decide +kernel
  Div01 _ := by constructor <;> decide +kernel
  W01 c := by split; exact one_sub_pw_01 _; constructor <;> decide +kernel
  D01 _ := one_sub_pw_01 _

/-- `some_before`: a station delivers with fewer than `K` collisions unless the first `K - 1` draws all
collide, so from drawing after the `c`-th collision `1 - 2^-(c + … + (K-1))`. -/
def Vsb (K : Nat) : Vals K where
  Div c := if c < K then 1 else 0
  D c := 1 - pw (tri (K - 1) - tri (c - 1))
  W c := 1 - pw (tri (K - 1) - tri (min K (c + 1) - 1))
  recur c h1 h2 := by
    by_cases h : c < K
    · simp only [h, ite_true, Nat.min_eq_right (show c + 1 ≤ K by omega), Nat.add_sub_cancel]
      rw [tri_split h1 (show c ≤ K - 1 by omega), pw_add]; grind
    · obtain rfl : c = K := by omega
      simp only [Nat.lt_irrefl, ite_false, Nat.min_eq_left (Nat.le_succ c), Nat.sub_self, pw_zero]; grind
  wd c h := by simp only [Nat.min_eq_right (show c + 1 ≤ K by omega), Nat.add_sub_cancel]
  pos c _ h2 hp := by
    by_cases h : c < K
    · simp only [h, ite_true]; decide +kernel
    · obtain rfl : c = K := by omega
      simp only [Nat.sub_self, pw_zero] at hp; exact absurd hp (by decide +kernel)
  Div01 c := by split <;> constructor <;> decide +kernel
  W01 _ := one_sub_pw_01 _
  D01 _ := one_sub_pw_01 _

theorem Vsb_WK (K : Nat) : (Vsb K).W K = (Vsb K).D K := by
  simp only [Vsb, Nat.min_eq_left (Nat.le_succ K)]

/-! ## The chains and PRISM's properties -/

/-- PRISM's `Pmax=? [ a U b ]` from `s` is `v`: reaching `b` with the states satisfying neither made
absorbing, as the checker's `untilProb` builds it. -/
def PmaxUntil (C : ChainOf Rat St) (a b : St → Bool) (s : St) (v : Rat) : Prop :=
  PmaxProb (absorb C fun t => !a t && !b t) b s v
/-- PRISM's `Pmin=? [ a U b ]` from `s` is `v`. -/
def PminUntil (C : ChainOf Rat St) (a b : St → Bool) (s : St) (v : Rat) : Prop :=
  PminProb (absorb C fun t => !a t && !b t) b s v

theorem choices_plain {K : Nat} {s : St} (h : choicesOf (mods K) s ≠ []) :
    choices (chainOf Rat 2 K) s = choicesOf (mods K) s := by
  unfold choices; rw [choices_mods]; split
  · contradiction
  · rfl

theorem choices_stop (C : ChainOf Rat St) (stop : St → Bool) {s : St} (h : stop s = true) :
    choices (absorb C stop) s = [("(deadlock)", [(1, s)])] := by simp [choices, absorb, h]

theorem choices_go (C : ChainOf Rat St) (stop : St → Bool) {s : St} (h : stop s = false) :
    choices (absorb C stop) s = choices C s := by simp [choices, absorb, h]

theorem range2 : List.range 2 = [0, 1] := rfl

theorem cmb_iff {K : Nat} {s : St} (hs : Inv K s) : collisionMaxBackoff K s = true ↔ (s.b = 2 ∧ s.cd[0]! = K) := by
  cases hs <;> simp [collisionMaxBackoff, mk, range2] <;> omega

theorem cmb_val {K : Nat} (V : Vals K) {s : St} (hs : Inv K s) (h : s.b = 2 ∧ s.cd[0]! = K) : val V s = V.W K := by
  cases hs <;> simp [mk] at h <;> simp [val, mk, h]

theorem delivered_iff {K : Nat} {s : St} (hs : Inv K s) : allDelivered s = true ↔ (s.s[0]! = 4 ∧ s.s[1]! = 4) := by
  cases hs <;> simp [allDelivered, mk] <;> omega

/-- The states made absorbing for `all_before`: a collision at the backoff limit, not yet delivered. -/
def stopAB (K : Nat) (t : St) : Bool := !(!collisionMaxBackoff K t) && !allDelivered t

theorem local_ab {K : Nat} (hK : 1 ≤ K) : Local K (absorb (chainOf Rat 2 K) (stopAB K)) allDelivered (Vab K) := by
  intro s hs hg
  have hd : ¬ (s.s[0]! = 4 ∧ s.s[1]! = 4) := fun h => by rw [(delivered_iff hs).mpr h] at hg; contradiction
  by_cases hc : collisionMaxBackoff K s = true
  · left
    refine ⟨_, choices_stop _ _ (by simp [stopAB, hc, hg]), ?_⟩
    rw [cmb_val _ hs ((cmb_iff hs).mp hc)]; simp [Vab]
  · right
    have hc' : ¬ (s.b = 2 ∧ s.cd[0]! = K) := fun h => hc ((cmb_iff hs).mpr h)
    obtain ⟨hne, hall⟩ := step (Vab K) hK hs hd (Or.inr hc')
    rw [choices_go _ _ (by simp [stopAB, hc]), choices_plain hne]; exact hall

theorem goal_ab {K : Nat} {s : St} (hs : Inv K s) (h : allDelivered s = true) : val (Vab K) s = 1 := by
  cases hs <;> simp [allDelivered, mk] at h <;>
    first | omega | (rename_i hB; have := hB.2.2.2.1; omega) | simp [val, mk, Vab]

/-- `some_before`'s target: a station has delivered with fewer than `K` collisions. -/
def goalSB (K : Nat) (s : St) : Bool := decide (minBackoffAfterSuccess K s < K)

theorem local_sb {K : Nat} (hK : 1 ≤ K) : Local K (chainOf Rat 2 K) (goalSB K) (Vsb K) := by
  intro s hs hg
  by_cases hd : s.s[0]! = 4 ∧ s.s[1]! = 4
  · left
    cases hs with
    | done c0 c1 h1 h2 h3 h4 =>
      refine ⟨"time", by rw [choices_plain (by rw [ch_done]; simp), ch_done], ?_⟩
      simp [goalSB, minBackoffAfterSuccess, mk, range2] at hg
      simp [val, mk, Vsb]; omega
    | g2a _ _ _ _ _ hB => have := hB.2.2.2.1; simp [mk] at hd; omega
    | g2b _ _ _ _ _ hB => have := hB.2.2.2.1; simp [mk] at hd; omega
    | _ => simp [mk] at hd
  · right
    obtain ⟨hne, hall⟩ := step (Vsb K) hK hs hd (Or.inl (Vsb_WK K))
    rw [choices_plain hne]; exact hall

theorem goal_sb {K : Nat} {s : St} (hs : Inv K s) (h : goalSB K s = true) : val (Vsb K) s = 1 := by
  cases hs with
  | g1a y1 xa sw xw bcw c cdw _ _ hB _ =>
    have := hB.2.2.2.1; simp [goalSB, minBackoffAfterSuccess, mk, range2] at h
    have : sw ≠ 4 := by omega
    simp [this] at h; omega
  | g1b y1 xa sw xw bcw c cdw _ _ hB _ =>
    have := hB.2.2.2.1; simp [goalSB, minBackoffAfterSuccess, mk, range2] at h
    have : sw ≠ 4 := by omega
    simp [this] at h; omega
  | g2a sw xw bcw c cdw hB =>
    obtain ⟨_, hcc, _, hsx, _⟩ := hB
    have : sw ≠ 4 := by omega
    simp [goalSB, minBackoffAfterSuccess, mk, range2, this] at h
    rw [val_g2a _ (by omega) hcc]; simp [Vsb]; omega
  | g2b sw xw bcw c cdw hB =>
    obtain ⟨_, hcc, _, hsx, _⟩ := hB
    have : sw ≠ 4 := by omega
    simp [goalSB, minBackoffAfterSuccess, mk, range2, this] at h
    rw [val_g2b _ (by omega) hcc]; simp [Vsb]; omega
  | g3a y1 xw c cdw _ _ hcc _ =>
    simp [goalSB, minBackoffAfterSuccess, mk, range2] at h
    rw [val_g3a _ hcc]; simp [Vsb]; omega
  | g3b y1 xw c cdw _ _ hcc _ =>
    simp [goalSB, minBackoffAfterSuccess, mk, range2] at h
    rw [val_g3b _ hcc]; simp [Vsb]; omega
  | done c0 c1 _ _ _ _ =>
    simp [goalSB, minBackoffAfterSuccess, mk, range2] at h
    rw [val_done]; simp [Vsb]; omega
  | _ => simp [goalSB, minBackoffAfterSuccess, mk, range2] at h; omega

/-! ## The theorems -/

theorem init_eq (K : Nat) : (chainOf Rat 2 K).init = [mk 0 0 0 0 0 0 0 0 0 0 0] := rfl

theorem val_ab_init (K : Nat) (hK : 1 ≤ K) : val (Vab K) (mk 0 0 0 0 0 0 0 0 0 0 0) = 1 - 1 / 2 ^ (K * (K + 1) / 2) := by
  simp [val, mk, Vab, show 0 < K by omega, tri, pw_def]

theorem val_sb_init (K : Nat) (hK : 1 ≤ K) : val (Vsb K) (mk 0 0 0 0 0 0 0 0 0 0 0) = 1 - 1 / 2 ^ (K * (K - 1) / 2) := by
  simp [val, mk, Vsb, Nat.min_eq_right hK, tri, pw_def, Nat.sub_add_cancel hK, Nat.mul_comm (K - 1) K]

/-- `all_before_max`: `Pmax=? [ !"collision_max_backoff" U "all_delivered" ]` for two stations and every
backoff limit `K ≥ 1` is `1 - 2^-(1 + … + K)`. -/
theorem all_before_max (K : Nat) (hK : 1 ≤ K) :
    ∀ s ∈ (chainOf Rat 2 K).init, PmaxUntil (chainOf Rat 2 K) (fun s => !collisionMaxBackoff K s) allDelivered s
      (1 - 1 / 2 ^ (K * (K + 1) / 2)) := by
  rw [init_eq]; intro s hs; simp at hs; subst hs
  rw [← val_ab_init K hK]; exact ((local_ab hK).maxCert hK (fun _ hs h => goal_ab hs h)).pmaxProb Inv.init

/-- `all_before_min`: the least probability, over every scheduler, is the same. -/
theorem all_before_min (K : Nat) (hK : 1 ≤ K) :
    ∀ s ∈ (chainOf Rat 2 K).init, PminUntil (chainOf Rat 2 K) (fun s => !collisionMaxBackoff K s) allDelivered s
      (1 - 1 / 2 ^ (K * (K + 1) / 2)) := by
  rw [init_eq]; intro s hs; simp at hs; subst hs
  rw [← val_ab_init K hK]; exact ((local_ab hK).minCert hK (fun _ hs h => goal_ab hs h)).pminProb Inv.init

/-- `some_before`: `Pmin=? [ F min_backoff_after_success<K ]` for two stations and every `K ≥ 1` is
`1 - 2^-(1 + … + (K-1))`. -/
theorem some_before (K : Nat) (hK : 1 ≤ K) :
    ∀ s ∈ (chainOf Rat 2 K).init, PminProb (chainOf Rat 2 K) (fun s => decide (minBackoffAfterSuccess K s < K)) s
      (1 - 1 / 2 ^ (K * (K - 1) / 2)) := by
  rw [init_eq]; intro s hs; simp at hs; subst hs
  rw [← val_sb_init K hK]; exact ((local_sb hK).minCert hK (fun _ hs h => goal_sb hs h)).pminProb Inv.init

/-- The suite's three models with two stations, as QVBS gives them (K=6's all_before, 1 - 2^-21, QVBS
prints rounded to a double). -/
example : (1 : Rat) - 1 / 2 ^ (2 * (2 + 1) / 2) = 0.875 := by decide +kernel
example : (1 : Rat) - 1 / 2 ^ (2 * (2 - 1) / 2) = 0.5 := by decide +kernel
example : (1 : Rat) - 1 / 2 ^ (4 * (4 + 1) / 2) = 0.9990234375 := by decide +kernel
example : (1 : Rat) - 1 / 2 ^ (4 * (4 - 1) / 2) = 0.984375 := by decide +kernel
example : (1 : Rat) - 1 / 2 ^ (6 * (6 + 1) / 2) = 2097151 / 2097152 := by decide +kernel
example : (1 : Rat) - 1 / 2 ^ (6 * (6 - 1) / 2) = 0.999969482421875 := by decide +kernel

/-- info: 'PrismExamples.Proofs.Csma.all_before_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_before_max
/-- info: 'PrismExamples.Proofs.Csma.all_before_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_before_min
/-- info: 'PrismExamples.Proofs.Csma.some_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms some_before

end PrismExamples.Proofs.Csma
