import TlaExamples.Ewd998

/-! # EWD 998: the asynchronous termination detection spec, for every number of nodes

`AsyncTerminationDetection.cfg` checks `TypeOK` and `Safe` (termination is detected only when every
node is passive and no message is in flight) with `N = 4` and at most 3 messages pending at a node.
Here `Safe` holds for every `N` and any number of pending messages (the search without its
CONSTRAINT reaches more states). `TypeOK` is `TRUE` as transliterated (the list types carry it).

`Safe` is inductive by itself: termination is detected, or kept detected, only when every node is
passive and nothing is pending, and an action that needs an active node or a pending message
proves it was not yet detected (`not_detected`). This is the same argument as the synchronous
spec of EWD 840.

`EWD998ChanID.cfg` checks `EWD998Safe` with five nodes under a CONSTRAINT (at most two payload messages
in an inbox, counters at most 3). Here it holds for every number of nodes and without the constraint
(`EWD998ChanID_safe`), the inboxes being lists of messages with their vector clocks as in the search.
The strengthening is Safra's invariant (EWD 998's `Inv`), stated of the one token in flight: the
payload messages in flight are the counters' sum (`P0`), there is exactly one token, and for the token
at node `t` with sum `q` and color `c`: the nodes it has visited (`t+1 .. N-1`) are passive and `q` is
their counters' sum (`P1`), or the other counters and `q` sum above 0 (`P2`), or one of the other nodes
is black (`P3`), or the token is (`P4`). The step that needs thought is a node receiving a message: it
turns active, breaking `P1`, but a message in flight makes the counters sum to at least 1, so `P1`
already gave `P2`, which receiving behind the token leaves alone (`p2_of_p1`). Passing the token adds
the node to the visited ones (`pass_safra`), and a new probe starts with nothing visited. When the
initiator holds a white token whose sum with its own counter is 0 and it is white and passive, only
`P1` can hold, so every node is passive and the counters, hence the messages in flight, sum to 0.
`Max3TokenRounds` holds only within the config's CONSTRAINT and is not stated here. `EWD998PCal.cfg`
checks no invariant. -/

namespace TlaExamples.Proofs.Ewd998
open LeanFM.Inductive TlaExamples.Ewd998

/-- The invariant `Safe`, as a Prop. -/
def Safe (s : Async) : Prop := s.terminationDetected = true → s.terminated = true

theorem getElem!_mem_bool {l : List Bool} {i : Nat} (h : l[i]! = true) : true ∈ l := by
  by_cases hi : i < l.length
  · have e : l[i]! = l[i] := by simp [hi]
    rw [e] at h; rw [← h]; exact List.getElem_mem hi
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

theorem getElem!_mem_nat {l : List Nat} {i : Nat} (h : l[i]! > 0) : l[i]! ∈ l := by
  by_cases hi : i < l.length
  · have e : l[i]! = l[i] := by simp [hi]
    rw [e]; exact List.getElem_mem hi
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

/-- An active node, or a message pending at a node, means not terminated, so not yet detected. -/
theorem not_detected (s : Async) (h : Safe s) (hnt : s.terminated = false) : s.terminationDetected = false := by
  cases hd : s.terminationDetected
  · rfl
  · simp [h hd] at hnt

theorem not_terminated_active (s : Async) {i : Nat} (h : s.active[i]! = true) : s.terminated = false := by
  have := getElem!_mem_bool h
  simp only [Async.terminated, Bool.and_eq_false_iff, List.all_eq_false]
  left; exact ⟨true, this, by decide⟩

theorem not_terminated_pending (s : Async) {i : Nat} (h : s.pending[i]! > 0) : s.terminated = false := by
  have := getElem!_mem_nat h
  simp only [Async.terminated, Bool.and_eq_false_iff, List.all_eq_false]
  right; exact ⟨_, this, by simp only [decide_eq_true_eq]; omega⟩

theorem safe_step (N : Nat) : ∀ a ∈ (async N).actions, ∀ s, Safe s → ∀ t ∈ a.2 s, Safe t := by
  simp only [async, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro a (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | rfl) s hs t ht <;>
    simp only at ht <;> split at ht <;> (try simp only [List.not_mem_nil] at ht) <;> rename_i hg
  · rw [List.mem_singleton] at ht; subst ht
    intro hd; simp [not_detected s hs (not_terminated_pending s hg)] at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · intro hd; simp [not_detected s hs (not_terminated_active s hg)] at hd
    · intro hd; exact hd
  · rw [List.mem_singleton] at ht; subst ht
    intro hd; simp [not_detected s hs (not_terminated_active s hg)] at hd
  · rw [List.mem_singleton] at ht; subst ht
    intro _; exact hg

/-- `Safe` (and the trivial `TypeOK`) of `AsyncTerminationDetection.cfg` (there `N = 4`) in every
reachable state of `async N`, for every `N`, its CONSTRAINT left out. -/
theorem AsyncTerminationDetection_invariants (N : Nat) : ∀ s, (async N).toSpec.Reachable s →
    (!s.terminationDetected || s.terminated) = true := by
  intro s hs
  have := invariant (async N) Safe
    (fun s hs => by
      simp only [async, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs
      obtain ⟨a, -, rfl | rfl⟩ := hs
      · intro hd; simp at hd
      · intro hd; exact hd)
    (safe_step N) s hs
  cases h : s.terminationDetected <;> simp_all [Safe]

/--
info: 'TlaExamples.Proofs.Ewd998.AsyncTerminationDetection_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms AsyncTerminationDetection_invariants

end TlaExamples.Proofs.Ewd998

/-! ## EWD998ChanID: Safra's invariant -/

namespace TlaExamples.Proofs.Ewd998Chan
open LeanFM.Inductive TlaExamples.Ewd998

/-- `f a + … + f (a + k - 1)`. -/
def sr (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => sr f a k + f (a + k)

theorem sr_update (f g : Nat → Int) (a n : Nat) (h : ∀ i, i ≠ n → g i = f i) :
    ∀ k, sr g a k = sr f a k + (if a ≤ n ∧ n < a + k then g n - f n else 0)
  | 0 => by simp [sr]; omega
  | k + 1 => by
    simp only [sr, sr_update f g a n h k]
    by_cases hn : a + k = n
    · subst hn; simp; omega
    · rw [h _ hn]; split <;> split <;> omega

theorem sr_congr (f g : Nat → Int) (a : Nat) : ∀ k, (∀ i, a ≤ i → i < a + k → g i = f i) → sr g a k = sr f a k
  | 0, _ => rfl
  | k + 1, h => by simp only [sr]; rw [sr_congr f g a k (fun i h1 h2 => h i h1 (by omega)), h (a + k) (by omega) (by omega)]

theorem sr_add (f : Nat → Int) (a : Nat) (k : Nat) : ∀ m, sr f a (k + m) = sr f a k + sr f (a + k) m
  | 0 => by simp [sr]
  | m + 1 => by
    show sr f a (k + m) + f (a + (k + m)) = sr f a k + (sr f (a + k) m + f (a + k + m))
    rw [sr_add f a k m, Nat.add_assoc a k m]; omega

theorem sr_nonneg (f : Nat → Int) (a : Nat) (h : ∀ i, 0 ≤ f i) : ∀ k, 0 ≤ sr f a k
  | 0 => by simp [sr]
  | k + 1 => by simp only [sr]; have := sr_nonneg f a h k; have := h (a + k); omega

theorem le_sr (f : Nat → Int) (a : Nat) (h : ∀ i, 0 ≤ f i) : ∀ k i, a ≤ i → i < a + k → f i ≤ sr f a k
  | 0, i, h1, h2 => by omega
  | k + 1, i, h1, h2 => by
    simp only [sr]
    by_cases hi : i = a + k
    · subst hi; have := sr_nonneg f a h k; omega
    · have := le_sr f a h k i h1 (by omega); have := h (a + k); omega

/-- In a sum of naturals equal to 1, a term at least 1 is the only one that is not 0. -/
theorem sr_one (f : Nat → Int) (h : ∀ i, 0 ≤ f i) (N t : Nat) (ht : t < N) (h1 : sr f 0 N = 1) (hft : 1 ≤ f t) :
    ∀ i, i < N → i ≠ t → f i = 0 := by
  intro i hi hit
  have h2 : (0 ≤ t ∧ t < 0 + N) := ⟨by omega, by omega⟩
  have hg := sr_update f (fun x => if x = t then 0 else f x) 0 t (fun x hx => by simp [hx]) N
  have hle := le_sr (fun x => if x = t then 0 else f x) 0
    (fun x => by split
                 · omega
                 · exact h x) N i (by omega) (by omega)
  simp only [h2, hit, ite_false, ite_true, and_self] at hle hg
  have := h i
  omega

theorem get_set {α} [Inhabited α] (l : List α) (n i : Nat) (v : α) (hn : n < l.length) :
    (l.set n v)[i]! = if i = n then v else l[i]! := by
  simp only [getElem!_def, List.getElem?_set]
  by_cases h : i = n
  · subst h; simp [hn]
  · simp [Ne.symm h, h]

theorem countP_eraseIdx {α} (p : α → Bool) : ∀ (l : List α) (j : Nat) (hj : j < l.length),
    (l.eraseIdx j).countP p + (if p l[j] then 1 else 0) = l.countP p
  | [], j, hj => by simp at hj
  | x :: l, 0, _ => by simp [List.countP_cons]
  | x :: l, j + 1, hj => by
    simp only [List.eraseIdx_cons_succ, List.countP_cons, List.getElem_cons_succ]
    have := countP_eraseIdx p l j (by simpa using hj)
    omega

/-- Node `i`'s counter. -/
def cnt (s : Chan) (i : Nat) : Int := s.counter[i]!
/-- The payload messages in node `i`'s inbox. -/
def npl (s : Chan) (i : Nat) : Int := ((s.inbox[i]!).countP Msg.isPl : Nat)
/-- The tokens in node `i`'s inbox. -/
def ntok (s : Chan) (i : Nat) : Int := ((s.inbox[i]!).countP Msg.isTok : Nat)

/-- Safra's invariant for the token at node `t` with sum `q` and color `c` (true for black): the nodes
it has visited (`t+1 .. N-1`) are passive and `q` is their counters' sum; or the counters of the
others and `q` sum above 0; or one of the others is black; or the token is. -/
def Safra (s : Chan) (N t : Nat) (q : Int) (c : Bool) : Prop :=
  ((∀ i, t < i → i < N → s.active[i]! = false) ∧ q = sr (cnt s) (t + 1) (N - (t + 1))) ∨
  0 < sr (cnt s) 0 (t + 1) + q ∨
  (∃ i, i ≤ t ∧ s.color[i]! = true) ∨
  c = true

structure Inv (N : Nat) (s : Chan) : Prop where
  lact : s.active.length = N
  lcol : s.color.length = N
  lcnt : s.counter.length = N
  lbox : s.inbox.length = N
  /-- The messages in flight are the counters' sum. -/
  p0 : sr (npl s) 0 N = sr (cnt s) 0 N
  /-- One token. -/
  one : sr (ntok s) 0 N = 1
  safra : ∀ t, t < N → ∀ q c vc, Msg.tok q c vc ∈ s.inbox[t]! → Safra s N t q c

theorem npl_nonneg (s : Chan) (i : Nat) : 0 ≤ npl s i := by simp [npl]
theorem ntok_nonneg (s : Chan) (i : Nat) : 0 ≤ ntok s i := by simp [ntok]

theorem ntok_pos {s : Chan} {i : Nat} {q c vc} (h : Msg.tok q c vc ∈ s.inbox[i]!) : 1 ≤ ntok s i := by
  have : 0 < (s.inbox[i]!).countP Msg.isTok := List.countP_pos_iff.mpr ⟨_, h, rfl⟩
  simp only [ntok]; omega

theorem npl_pos {s : Chan} {i : Nat} {m : Msg} (h : m ∈ s.inbox[i]!) (hm : m.isPl = true) : 1 ≤ npl s i := by
  have : 0 < (s.inbox[i]!).countP Msg.isPl := List.countP_pos_iff.mpr ⟨_, h, hm⟩
  simp only [npl]; omega

/-- With the token at `t`, no other inbox holds one. -/
theorem no_other_tok {N : Nat} {s : Chan} (h : Inv N s) {t : Nat} (ht : t < N) {q c vc}
    (hm : Msg.tok q c vc ∈ s.inbox[t]!) : ∀ i, i < N → i ≠ t → ntok s i = 0 :=
  sr_one (ntok s) (ntok_nonneg s) N t ht h.one (ntok_pos hm)

theorem all_idx {α} [Inhabited α] (l : List α) (p : α → Bool) (N : Nat) (hl : l.length = N) (h : ∀ i, i < N → p l[i]! = true) :
    l.all p = true := by
  rw [List.all_eq_true]; intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have := h k (by omega); rwa [getElem!_pos l k hk] at this

/-- `EWD998Safe`: termination is detected only when it has happened. -/
theorem safe_of_inv {N : Nat} {s : Chan} (h : Inv N s) (hN : 0 < N) :
    s.terminationDetected = true → s.terminated = true := by
  simp only [Chan.terminationDetected, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true']
  rintro ⟨⟨⟨m, hm, hd⟩, hc0⟩, ha0⟩
  cases m with
  | pl => simp at hd
  | tok q c vc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hd
    obtain ⟨hc, hq⟩ := hd
    have hs := h.safra 0 hN q c vc hm
    simp only [Safra, sr, Nat.zero_add, cnt, hc] at hs
    rcases hs with ⟨hact, hq'⟩ | hs | ⟨i, hi, hci⟩ | hs
    · -- every node passive, and nothing in flight
      have hsum := sr_add (cnt s) 0 1 (N - 1)
      have hN1 : 1 + (N - 1) = N := by omega
      rw [hN1] at hsum
      have hp0 := h.p0
      have h1 : sr (cnt s) 0 1 = cnt s 0 := by simp [sr]
      have htot : sr (npl s) 0 N = 0 := by
        rw [hp0, hsum, h1]; simp only [cnt, Nat.zero_add] at hq' ⊢; omega
      simp only [Chan.terminated, Bool.and_eq_true]
      refine ⟨all_idx _ _ N h.lact fun i hi => ?_, all_idx _ _ N h.lbox fun i hi => ?_⟩
      · by_cases i0 : i = 0
        · subst i0; simp [ha0]
        · simp [hact i (by omega) hi]
      · have := le_sr (npl s) 0 (npl_nonneg s) N i (by omega) (by omega)
        rw [htot] at this
        have h0 : npl s i = 0 := by have := npl_nonneg s i; omega
        simp only [npl] at h0
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro m hm hpl
        have := npl_pos hm hpl
        simp only [npl] at this; omega
    · omega
    · have : i = 0 := by omega
      subst this; simp [hci] at hc0
    · simp at hs

theorem sr_zero (a : Nat) : ∀ k, sr (fun _ => 0) a k = 0
  | 0 => rfl
  | k + 1 => by simp [sr, sr_zero a k]

theorem init_box (N i : Nat) (hi : i < N) :
    (chanInit N).inbox[i]! = if i = N - 2 then
      [Msg.tok 0 true (((List.range N).map fun n => (List.range N).map fun m => if n = 0 ∧ m = 0 then 1 else 0)[i]!)]
      else [] := by
  simp only [chanInit]
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

theorem init_inv (N : Nat) (hN : 0 < N) : Inv N (chanInit N) := by
  refine ⟨by simp [chanInit], by simp [chanInit], by simp [chanInit], by simp [chanInit], ?_, ?_, ?_⟩
  · have h1 : sr (npl (chanInit N)) 0 N = 0 := by
      rw [sr_congr (fun _ => 0) _ 0 N (fun i _ hi => by
        simp only [npl, init_box N i (by omega)]; split <;> simp [Msg.isPl])]
      exact sr_zero 0 N
    have h2 : sr (cnt (chanInit N)) 0 N = 0 := by
      rw [sr_congr (fun _ => 0) _ 0 N (fun i _ hi => by
        simp only [cnt, chanInit]; rw [getElem!_pos _ i (by simpa using hi)]; simp)]
      exact sr_zero 0 N
    rw [h1, h2]
  · have hg := sr_update (fun _ => 0) (fun i => if i = N - 2 then 1 else 0) 0 (N - 2)
      (fun i hi => by simp [hi]) N
    have : (0 ≤ N - 2 ∧ N - 2 < 0 + N) := ⟨by omega, by omega⟩
    simp only [this, ite_true, sr_zero] at hg
    rw [sr_congr (fun i => if i = N - 2 then 1 else 0) _ 0 N (fun i _ hi => by
      simp only [ntok, init_box N i (by omega)]; split <;> simp [Msg.isTok]), hg]
    simp
  · intro t ht q c vc hm
    rw [init_box N t ht] at hm
    split at hm
    · simp only [List.mem_singleton, Msg.tok.injEq] at hm
      exact Or.inr (Or.inr (Or.inr hm.2.1))
    · simp at hm

theorem set_at {α} [Inhabited α] {l l' : List α} {N n : Nat} {v : α} (h : l.length = N) (hn : n < N)
    (hy : l' = l.set n v) (i : Nat) : l'[i]! = if i = n then v else l[i]! := by
  rw [hy, get_set _ _ _ _ (by omega)]

theorem cnt_set {N n : Nat} {s y : Chan} {v : Int} (h : s.counter.length = N) (hn : n < N)
    (hy : y.counter = s.counter.set n v) (i : Nat) : cnt y i = if i = n then v else cnt s i := by
  simp only [cnt, set_at h hn hy i]

/-- The sum of the counters over a range changes at `n` only. -/
theorem sr_cnt {N n : Nat} {s y : Chan} {v : Int} (h : s.counter.length = N) (hn : n < N)
    (hy : y.counter = s.counter.set n v) (a k : Nat) :
    sr (cnt y) a k = sr (cnt s) a k + (if a ≤ n ∧ n < a + k then v - cnt s n else 0) := by
  have := sr_update (cnt s) (cnt y) a n (fun i hi => by rw [cnt_set h hn hy i]; simp [hi]) k
  rw [this, cnt_set h hn hy n]; simp

theorem send_inv {N n j : Nat} {s y : Chan} {m : Msg} (h : Inv N s) (hn : n < N) (hact : s.active[n]! = true)
    (hj : j < N) (hm : m.isPl = true) (ya : y.active = s.active) (yc : y.color = s.color)
    (ycnt : y.counter = s.counter.set n (s.counter[n]! + 1)) (yb : y.inbox = s.inbox.set j (s.inbox[j]! ++ [m])) :
    Inv N y := by
  have hbox := set_at h.lbox hj yb
  have htok : m.isTok = false := by cases m <;> simp_all [Msg.isPl, Msg.isTok]
  refine ⟨by rw [ya, h.lact], by rw [yc, h.lcol], by rw [ycnt, List.length_set, h.lcnt],
    by rw [yb, List.length_set, h.lbox], ?_, ?_, ?_⟩
  · have e1 := sr_update (npl s) (npl y) 0 j (fun i hi => by simp [npl, hbox i, hi]) N
    have e2 := sr_cnt h.lcnt hn ycnt 0 N
    have hj' : (0 ≤ j ∧ j < 0 + N) := ⟨by omega, by omega⟩
    have hn' : (0 ≤ n ∧ n < 0 + N) := ⟨by omega, by omega⟩
    simp only [hj', hn', and_self, ite_true] at e1 e2
    rw [e1, e2, h.p0]
    simp [npl, hbox j, hm, cnt] <;> omega
  · rw [sr_congr (ntok s) (ntok y) 0 N (fun i _ _ => by
      simp only [ntok, hbox i]; split
      · rename_i e; subst e; simp [htok]
      · rfl), h.one]
  · intro t ht q c vc hmt
    have hmt' : Msg.tok q c vc ∈ s.inbox[t]! := by
      rw [hbox t] at hmt; split at hmt
      · rename_i e; subst e; simp only [List.mem_append, List.mem_singleton] at hmt
        rcases hmt with hmt | rfl
        · exact hmt
        · simp [Msg.isPl] at hm
      · exact hmt
    have hs := h.safra t ht q c vc hmt'
    simp only [Safra, ya, yc, sr_cnt h.lcnt hn ycnt] at hs ⊢
    rcases hs with ⟨hp, hq⟩ | hs | hs | hs
    · have : n ≤ t := by
        rcases Nat.lt_or_ge t n with hc | hc
        · have := hp n hc hn; rw [hact] at this; simp at this
        · exact hc
      left; refine ⟨hp, ?_⟩
      rw [hq]; simp only [show ¬(t + 1 ≤ n ∧ n < t + 1 + (N - (t + 1))) by omega, ite_false]; omega
    · right; left; split <;> simp [cnt] at * <;> omega
    · right; right; left; exact hs
    · right; right; right; exact hs

theorem split_sum (f : Nat → Int) (N t : Nat) (ht : t < N) :
    sr f 0 N = sr f 0 (t + 1) + sr f (t + 1) (N - (t + 1)) := by
  have := sr_add f 0 (t + 1) (N - (t + 1))
  rw [show t + 1 + (N - (t + 1)) = N by omega, Nat.zero_add] at this
  exact this

/-- With a payload message in flight, P1 gives P2: the counters sum to at least 1. -/
theorem p2_of_p1 {N : Nat} {s : Chan} (h : Inv N s) {t : Nat} (ht : t < N) {q : Int}
    (hq : q = sr (cnt s) (t + 1) (N - (t + 1))) {k : Nat} (hk : k < N) (hpos : 1 ≤ npl s k) :
    0 < sr (cnt s) 0 (t + 1) + q := by
  have := le_sr (npl s) 0 (npl_nonneg s) N k (by omega) (by omega)
  have := h.p0
  have := split_sum (cnt s) N t ht
  omega

theorem recv_inv {N n j : Nat} {s y : Chan} (h : Inv N s) (hn : n < N) (hj : j < (s.inbox[n]!).length)
    (hpl : (s.inbox[n]![j]!).isPl = true)
    (ya : y.active = s.active.set n true) (yc : y.color = s.color.set n true)
    (ycnt : y.counter = s.counter.set n (s.counter[n]! - 1))
    (yb : y.inbox = s.inbox.set n (removeAt s.inbox[n]! j)) : Inv N y := by
  have hbox := set_at h.lbox hn yb
  have hcol := set_at h.lcol hn yc
  have hact := set_at h.lact hn ya
  have hpl' : ((s.inbox[n]!)[j]).isPl = true := by rwa [getElem!_pos _ j hj] at hpl
  have htok : ((s.inbox[n]!)[j]).isTok = false := by
    revert hpl'; cases (s.inbox[n]!)[j] <;> simp [Msg.isPl, Msg.isTok]
  have epl := countP_eraseIdx Msg.isPl (s.inbox[n]!) j hj
  have etok := countP_eraseIdx Msg.isTok (s.inbox[n]!) j hj
  simp only [hpl', htok, ↓reduceIte, Bool.false_eq_true] at epl etok
  have hn' : (0 ≤ n ∧ n < 0 + N) := ⟨by omega, by omega⟩
  refine ⟨by rw [ya, List.length_set, h.lact], by rw [yc, List.length_set, h.lcol],
    by rw [ycnt, List.length_set, h.lcnt], by rw [yb, List.length_set, h.lbox], ?_, ?_, ?_⟩
  · have e1 := sr_update (npl s) (npl y) 0 n (fun i hi => by simp [npl, hbox i, hi]) N
    have e2 := sr_cnt h.lcnt hn ycnt 0 N
    simp only [hn', and_self, ite_true] at e1 e2
    rw [e1, e2, h.p0]
    simp only [npl, hbox n, ite_true, removeAt, cnt]
    omega
  · rw [sr_congr (ntok s) (ntok y) 0 N (fun i _ _ => by
      simp only [ntok, hbox i]; split
      · rename_i e; subst e; simp only [removeAt]; omega
      · rfl), h.one]
  · intro t ht q c vc hmt
    have hmt' : Msg.tok q c vc ∈ s.inbox[t]! := by
      rw [hbox t] at hmt; split at hmt
      · rename_i e; subst e; exact List.mem_of_mem_eraseIdx hmt
      · exact hmt
    have hpos : 1 ≤ npl s n := npl_pos (List.getElem_mem hj) hpl'
    have hs := h.safra t ht q c vc hmt'
    -- P1 gives P2 while the message is in flight
    have hs' : 0 < sr (cnt s) 0 (t + 1) + q ∨ (∃ i, i ≤ t ∧ s.color[i]! = true) ∨ c = true := by
      rcases hs with ⟨_, hq⟩ | hs | hs | hs
      · exact Or.inl (p2_of_p1 h ht hq hn hpos)
      · exact Or.inl hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inr (Or.inr hs)
    simp only [Safra, hact, hcol, sr_cnt h.lcnt hn ycnt]
    by_cases hnt : n ≤ t
    · right; right; left; exact ⟨n, hnt, by simp⟩
    · rcases hs' with hs | ⟨i, hi, hci⟩ | hs
      · right; left
        simp only [show ¬(0 ≤ n ∧ n < 0 + (t + 1)) by omega, ite_false]; omega
      · right; right; left; exact ⟨i, hi, by simp [show i ≠ n by omega, hci]⟩
      · right; right; right; exact hs

theorem deact_inv {N n : Nat} {s y : Chan} (h : Inv N s) (hn : n < N)
    (ya : y.active = s.active.set n false) (yc : y.color = s.color) (ycnt : y.counter = s.counter)
    (yb : y.inbox = s.inbox) : Inv N y := by
  have hact := set_at h.lact hn ya
  have ec : cnt y = cnt s := by funext i; simp [cnt, ycnt]
  have ep : npl y = npl s := by funext i; simp [npl, yb]
  have et : ntok y = ntok s := by funext i; simp [ntok, yb]
  refine ⟨by rw [ya, List.length_set, h.lact], by rw [yc, h.lcol], by rw [ycnt, h.lcnt],
    by rw [yb, h.lbox], by rw [ep, ec, h.p0], by rw [et, h.one], ?_⟩
  intro t ht q c vc hmt
  rw [yb] at hmt
  have hs := h.safra t ht q c vc hmt
  simp only [Safra, ec, yc, hact] at hs ⊢
  rcases hs with ⟨hp, hq⟩ | hs
  · left; refine ⟨fun i h1 h2 => ?_, hq⟩
    split
    · rfl
    · exact hp i h1 h2
  · right; exact hs

/-- The token leaves node `n`'s inbox (position `j`) and a token `tok q' c'` arrives at node `r`:
the invariant holds after, given Safra's for the new token. -/
theorem move_inv {N n r j : Nat} {s y : Chan} {q : Int} {c : Bool} {vc : List Nat} {q' : Int} {c' : Bool}
    {vc' : List Nat} (h : Inv N s) (hn : n < N) (hr : r < N) (hj : j < (s.inbox[n]!).length)
    (htk : s.inbox[n]![j]! = .tok q c vc)
    (yb : y.inbox = (s.inbox.set n (removeAt s.inbox[n]! j)).set r
      ((s.inbox.set n (removeAt s.inbox[n]! j))[r]! ++ [.tok q' c' vc']))
    (ycnt : y.counter = s.counter) (ya : y.active.length = N) (yc : y.color.length = N)
    (hS : Safra y N r q' c') : Inv N y := by
  have htk' : (s.inbox[n]!)[j] = .tok q c vc := by rwa [getElem!_pos _ j hj] at htk
  have hmem : Msg.tok q c vc ∈ s.inbox[n]! := htk' ▸ List.getElem_mem hj
  have hother := no_other_tok h hn hmem
  have hone : ntok s n = 1 := by
    have := le_sr (ntok s) 0 (ntok_nonneg s) N n (by omega) (by omega)
    have := ntok_pos hmem; have := h.one; omega
  have hmid := set_at h.lbox hn rfl (v := removeAt s.inbox[n]! j)
  have hlmid : (s.inbox.set n (removeAt s.inbox[n]! j)).length = N := by simp [h.lbox]
  have hbox := set_at hlmid hr yb
  have epl := countP_eraseIdx Msg.isPl (s.inbox[n]!) j hj
  have etok := countP_eraseIdx Msg.isTok (s.inbox[n]!) j hj
  simp only [htk', Msg.isPl, Msg.isTok, ↓reduceIte, Bool.false_eq_true] at epl etok
  -- no token is left in the inboxes before the new one arrives
  have hnone : ∀ i, i < N → ((s.inbox.set n (removeAt s.inbox[n]! j))[i]!).countP Msg.isTok = 0 := by
    intro i hi
    rw [hmid i]; split
    · rename_i e; subst e; simp only [ntok] at hone; simp only [removeAt]; omega
    · have := hother i hi (by assumption); simp only [ntok] at this; omega
  have ec : cnt y = cnt s := by funext i; simp [cnt, ycnt]
  refine ⟨ya, yc, by rw [ycnt, h.lcnt], by rw [yb, List.length_set, hlmid], ?_, ?_, ?_⟩
  · have ep : ∀ i, npl y i = npl s i := by
      intro i; simp only [npl, hbox i, hmid r, hmid i]
      split <;> split <;> (try split) <;> simp_all [removeAt, Msg.isPl]
    rw [sr_congr (npl s) (npl y) 0 N (fun i _ _ => ep i), ec, h.p0]
  · have hg := sr_update (fun _ => 0) (fun i => if i = r then 1 else 0) 0 r (fun i hi => by simp [hi]) N
    have : (0 ≤ r ∧ r < 0 + N) := ⟨by omega, by omega⟩
    simp only [this, ite_true, sr_zero, and_self] at hg
    rw [sr_congr (fun i => if i = r then 1 else 0) _ 0 N (fun i _ hi => by
      simp only [ntok, hbox i]; split
      · rename_i e; subst e
        have := hnone i (by omega)
        rw [List.countP_append]; simp only [List.countP_cons, List.countP_nil, Msg.isTok, ite_true, this]; rfl
      · have := hnone i (by omega); omega), hg]
    simp
  · intro t ht q2 c2 vc2 hmt
    rw [hbox t] at hmt
    split at hmt
    · rename_i e; subst e
      simp only [List.mem_append, List.mem_singleton, Msg.tok.injEq] at hmt
      rcases hmt with hmt | ⟨rfl, rfl, -⟩
      · have := hnone t ht
        have : 0 < ((s.inbox.set n (removeAt s.inbox[n]! j))[t]!).countP Msg.isTok :=
          List.countP_pos_iff.mpr ⟨_, hmt, rfl⟩
        omega
      · exact hS
    · have := hnone t ht
      have : 0 < ((s.inbox.set n (removeAt s.inbox[n]! j))[t]!).countP Msg.isTok :=
        List.countP_pos_iff.mpr ⟨_, hmt, rfl⟩
      omega

/-- Passing the token on from `n` (passive) to `n - 1`: the visited nodes now include `n`. -/
theorem pass_safra {N n : Nat} {s y : Chan} {q : Int} {c : Bool} (h : Inv N s) (hn : n < N) (hn0 : n ≠ 0)
    (hpas : s.active[n]! = false) (hS : Safra s N n q c) (ya : y.active = s.active)
    (yc : y.color = s.color.set n false) (ycnt : y.counter = s.counter) :
    Safra y N (n - 1) (q + s.counter[n]!) (s.color[n]! || c) := by
  have ec : cnt y = cnt s := by funext i; simp [cnt, ycnt]
  have hcol := set_at h.lcol hn yc
  have e1 : sr (cnt s) (n - 1 + 1) (N - (n - 1 + 1)) = cnt s n + sr (cnt s) (n + 1) (N - (n + 1)) := by
    have := sr_add (cnt s) n 1 (N - (n + 1))
    rw [show n - 1 + 1 = n by omega, show N - n = 1 + (N - (n + 1)) by omega, this]
    simp [sr]
  have e2 : sr (cnt s) 0 (n + 1) = sr (cnt s) 0 (n - 1 + 1) + cnt s n := by
    rw [show n - 1 + 1 = n by omega]; simp [sr]
  simp only [Safra, ec, ya, hcol]
  rcases hS with ⟨hp, hq⟩ | hS | ⟨i, hi, hci⟩ | hS
  · left; refine ⟨fun i h1 h2 => ?_, ?_⟩
    · by_cases e : i = n
      · subst e; exact hpas
      · exact hp i (by omega) h2
    · rw [e1, hq]; simp only [cnt]; omega
  · right; left; rw [e2] at hS; simp only [cnt] at hS ⊢; omega
  · by_cases e : i = n
    · subst e; right; right; right; simp [hci]
    · right; right; left; exact ⟨i, by omega, by simp [e, hci]⟩
  · right; right; right; simp [hS]

theorem ring_eq {N n : Nat} (hn : n < N) (hn0 : n ≠ 0) : (n + N - 1) % N = n - 1 := by
  rw [show n + N - 1 = n - 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ring_zero {N : Nat} (hN : 0 < N) : (0 + N - 1) % N = N - 1 := by
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem step_inv {N : Nat} (hN : 0 < N) :
    ∀ a ∈ (chan N).actions, ∀ x, Inv N x → ∀ y ∈ a.2 x, Inv N y := by
  intro a ha x h y hy
  simp only [chan, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨n, hn, ha⟩ := ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only at hy
  · -- InitiateProbe
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.mem_filterMap, List.mem_range] at hy
      obtain ⟨j, hj, hm⟩ := hy
      split at hm
      · rename_i q c vc htk
        split at hm
        · simp only [Option.some.injEq] at hm
          subst hm
          have hS := h.safra 0 hN
          refine move_inv h hN (Nat.mod_lt _ hN) hj htk rfl rfl (by simp [h.lact])
            (by simp [h.lcol]) ?_
          rw [ring_zero hN]
          left; refine ⟨fun i h1 h2 => by omega, ?_⟩
          rw [show N - (N - 1 + 1) = 0 by omega]; rfl
        · simp at hm
      · simp at hm
    · simp [hn0] at hy
  · -- PassToken
    by_cases hc : n = 0 ∨ x.active[n]! = true
    · rcases hc with hc | hc <;> simp [hc] at hy
    · have hn0 : n ≠ 0 := fun e => hc (Or.inl e)
      have hpas : x.active[n]! = false := by cases e : x.active[n]! <;> simp_all
      simp only [hn0, hpas, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap,
        List.mem_range] at hy
      obtain ⟨j, hj, hm⟩ := hy
      split at hm
      · rename_i q c vc htk
        simp only [Option.some.injEq] at hm
        subst hm
        have htk' : (x.inbox[n]!)[j] = .tok q c vc := by rwa [getElem!_pos _ j hj] at htk
        have hS := h.safra n hn q c vc (htk' ▸ List.getElem_mem hj)
        refine move_inv h hn (Nat.mod_lt _ (by omega)) hj htk rfl rfl (by simp [h.lact])
          (by simp [h.lcol]) ?_
        rw [ring_eq hn hn0]
        exact pass_safra h hn hn0 hpas hS rfl rfl rfl
      · simp at hm
  · -- SendMsg
    by_cases hact : x.active[n]! = true
    · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_filter,
        List.mem_range] at hy
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hy
      exact send_inv h hn hact hj (m := .pl n _) rfl rfl rfl rfl rfl
    · simp [hact] at hy
  · -- RecvMsg
    simp only [List.mem_filterMap, List.mem_range] at hy
    obtain ⟨j, hj, hm⟩ := hy
    split at hm
    · rename_i hpl
      simp only [Option.some.injEq] at hm
      subst hm
      exact recv_inv h hn hj hpl rfl rfl rfl rfl
    · simp at hm
  · -- Deactivate
    by_cases hact : x.active[n]! = true
    · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      subst hy
      exact deact_inv h hn rfl rfl rfl rfl
    · simp [hact] at hy

#guard_msgs (drop info) in
/-- EWD998ChanID.cfg's `EWD998Safe`, for every number of nodes `N ≥ 1` and without its CONSTRAINT. -/
theorem EWD998ChanID_safe (N : Nat) (hN : 0 < N) :
    ∀ s, (chan N).toSpec.Reachable s → (!s.terminationDetected || s.terminated) = true := by
  intro s hs
  have h := LeanFM.Inductive.invariant (chan N) (Inv N) (by
    intro x hx; simp only [chan, List.mem_singleton] at hx; subst hx; exact init_inv N hN) (step_inv hN) s hs
  have := safe_of_inv h hN
  cases e : s.terminationDetected <;> simp_all

/--
info: 'TlaExamples.Proofs.Ewd998Chan.EWD998ChanID_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EWD998ChanID_safe

end TlaExamples.Proofs.Ewd998Chan
