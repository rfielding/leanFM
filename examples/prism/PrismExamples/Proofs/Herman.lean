import PrismExamples.Herman
import LeanFM.ProbabilisticExact

/-! # herman: every odd ring stabilises, and the expected steps to stabilise exactly

For every odd number N of processes, from every ring of N bits (every initial state among them) the ring
reaches one token with probability 1 (`stabilises`, `stabilises_init`): PRISM's `P>=1 [ F "stable" ]`, which
it checks one N at a time, proved for all N over `chainOf Rat N`. The proof is a certificate with value 1
everywhere (`Cert.ofRanks`), whose invariant is only that the ring has N bits; it needs two facts.
An odd ring has a token (`exists_token`: if every bit differed from the next, the bits would alternate round
a ring of odd length). And from a ring with two tokens or more one outcome, of probability at least 1/2^N,
lowers a rank (`kick`, `rank_kick`): every process with a coin keeps its bit flipped and every other copies
its neighbour, which flips every bit and leaves the tokens in place, except that the process just right of a
token j left of the last position keeps its own bit, so token j moves one place right, or meets the token
there and both vanish. A token at i weighs 2N - i, and the rank is the tokens' total weight: moving a token
right lowers it by 1, two tokens vanishing lower it by more.

`filter(max, R=? [ F "stable" ], "init")` for herman3 and herman5: over all 2^N initial rings, the most
expected steps until one token is left is 4/3 and 16/5, the values Storm computes exactly (QVBS).
Each is proved over `chainOf Rat N`, the same definition the check runs over floats, by a certificate the
kernel checks (`decide +kernel`): the reachable states, each one's exact expected steps, and a ranking (one
step of probability at least 1/2^N towards fewer tokens). `rewardMax_of_check` turns it into PRISM's
property: the value is the least upper bound of the expected steps within n steps, from every initial state,
and the goal is reached with probability 1. The kernel also finds the certificate (exploring, ranking and
solving the equations exactly). herman7's certificate (128 states, 48/7) checks too, given as a table, but
the kernel needs some 10 GB for it, comparing states as lists in every lookup, so it is not here. The
expected steps are not proved for every N: QVBS's values for N = 3, 9 and 15 are 4N^2/27, the time three
equally spaced tokens take, a bound conjectured for every N, not proved here. -/

namespace PrismExamples.Proofs.Herman
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact PrismExamples.Herman

/-- PRISM's label "stable": exactly one token. -/
def stable (x : St) : Bool := tokens x == 1

/-- Each step costs 1. -/
def step (_ : St) : Rat := 1

/-! ## Products of distributions

The step of all N processes is `product` of their distributions: its outcomes have N entries, weights at
least 0 summing to 1, and any choice of one outcome per process, each of weight at least 1/2, is an outcome
of weight at least 1/2^N. -/

theorem wsum_append {σ : Type} (a b : List (Rat × σ)) (f : σ → Rat) :
    wsum (a ++ b) f = wsum a f + wsum b f := by
  induction a with
  | nil => simp only [List.nil_append, wsum_nil]; grind
  | cons p a ih => simp only [List.cons_append, wsum_cons, ih]; grind

theorem length_of_mem_product {α : Type} :
    ∀ (ds : List (List (Rat × α))) (pt : Rat × List α), pt ∈ product ds → pt.2.length = ds.length
  | [], pt, h => by simp only [product, List.mem_singleton] at h; subst h; rfl
  | d :: ds, pt, h => by
    simp only [product, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨p, a⟩, _, ⟨q, as⟩, hq, rfl⟩ := h
    simp [length_of_mem_product ds _ hq]

theorem nonneg_of_mem_product {α : Type} :
    ∀ (ds : List (List (Rat × α))), (∀ d ∈ ds, ∀ pt ∈ d, 0 ≤ pt.1) → ∀ pt ∈ product ds, 0 ≤ pt.1
  | [], _, pt, h => by
    simp only [product, List.mem_singleton] at h; subst h; exact (by decide : (0:Rat) ≤ 1)
  | d :: ds, hd, pt, h => by
    simp only [product, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨p, a⟩, hpa, ⟨q, as⟩, hq, rfl⟩ := h
    have h1 := hd d (by simp) _ hpa
    have h2 := nonneg_of_mem_product ds (fun d' h' => hd d' (by simp [h'])) _ hq
    exact Rat.mul_nonneg h1 h2

theorem wsum_one_map {α : Type} (p : Rat) (a : α) (L : List (Rat × List α)) :
    wsum (L.map fun (qa : Rat × List α) => (p * qa.1, a :: qa.2)) (fun _ => 1) = p * wsum L (fun _ => 1) := by
  induction L with
  | nil => simp only [List.map_nil, wsum_nil]; grind
  | cons qa L ih => simp only [List.map_cons, wsum_cons, ih]; grind

theorem wsum_one_flatMap {α : Type} (L : List (Rat × List α)) :
    ∀ d : List (Rat × α), wsum (d.flatMap fun (pa : Rat × α) =>
        L.map fun (qa : Rat × List α) => (pa.1 * qa.1, pa.2 :: qa.2)) (fun _ => 1)
      = wsum d (fun _ => 1) * wsum L (fun _ => 1)
  | [] => by simp only [List.flatMap_nil, wsum_nil]; grind
  | pa :: d => by
    rw [List.flatMap_cons, wsum_append, wsum_one_map, wsum_one_flatMap L d, wsum_cons]; grind

theorem wsum_one_product {α : Type} :
    ∀ ds : List (List (Rat × α)), (∀ d ∈ ds, wsum d (fun _ => 1) = 1) →
      wsum (product ds) (fun _ => 1) = 1
  | [], _ => by simp only [product, wsum_cons, wsum_nil]; exact (by decide +kernel : (1:Rat) * 1 + 0 = 1)
  | d :: ds, hd => by
    have ih := wsum_one_product ds (fun d' h' => hd d' (by simp [h']))
    have h0 := hd d (by simp)
    simp only [product]
    have := wsum_one_flatMap (product ds) d
    rw [h0, ih] at this
    exact this.trans (by decide +kernel)

theorem mem_product_map {α β : Type} (mv : β → List (Rat × α)) (g : β → α) : ∀ L : List β,
    (∀ i ∈ L, ∃ w, 1/2 ≤ w ∧ (w, g i) ∈ mv i) →
    ∃ p, (1/2 : Rat) ^ L.length ≤ p ∧ (p, L.map g) ∈ product (L.map mv)
  | [], _ => ⟨_, by exact (by decide +kernel : (1/2 : Rat) ^ 0 ≤ 1), List.mem_singleton_self _⟩
  | i :: L, h => by
    obtain ⟨w, hw, hmem⟩ := h i (by simp)
    obtain ⟨p, hp, hpm⟩ := mem_product_map mv g L (fun k hk => h k (by simp [hk]))
    refine ⟨w * p, ?_, ?_⟩
    · have h0 : (0:Rat) ≤ (1/2)^L.length := Rat.pow_nonneg (by decide +kernel)
      rw [List.length_cons, Rat.pow_succ]
      calc (1/2:Rat)^L.length * (1/2) ≤ p * (1/2) := Rat.mul_le_mul_of_nonneg_right hp (by decide +kernel)
        _ ≤ p * w := Rat.mul_le_mul_of_nonneg_left hw (Rat.le_trans h0 hp)
        _ = w * p := Rat.mul_comm _ _
    · simp only [List.map_cons, product, List.mem_flatMap, List.mem_map]
      exact ⟨(w, g i), hmem, (p, L.map g), hpm, rfl⟩

/-! ## Weighted counts of tokens -/

/-- `Σ w i` over the `i < m` where `f i`. -/
def sumW (f : Nat → Bool) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumW f w m + (if f m then w m else 0)

theorem sumW_congr (f g : Nat → Bool) (w : Nat → Nat) : ∀ m, (∀ i < m, f i = g i) → sumW f w m = sumW g w m
  | 0, _ => rfl
  | m + 1, h => by simp only [sumW]; rw [sumW_congr f g w m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumW_update (f g : Nat → Bool) (w : Nat → Nat) (j : Nat) : ∀ m, j < m → (∀ i < m, i ≠ j → f i = g i) →
    sumW g w m + (if f j then w j else 0) = sumW f w m + (if g j then w j else 0)
  | 0, hj, _ => absurd hj (by omega)
  | m + 1, hj, h => by
    simp only [sumW]
    by_cases hm : j = m
    · subst hm; rw [sumW_congr f g w j (fun i hi => h i (by omega) (by omega))]; omega
    · have := sumW_update f g w j m (by omega) (fun i hi hij => h i (by omega) hij)
      rw [h m (by omega) (Ne.symm hm)]
      omega

theorem sumW_le (f : Nat → Bool) (w : Nat → Nat) (B : Nat) : ∀ m, (∀ i < m, w i ≤ B) → sumW f w m ≤ B * m
  | 0, _ => by simp [sumW]
  | m + 1, h => by
    have := sumW_le f w B m (fun i hi => h i (by omega)); have := h m (by omega)
    simp only [sumW, Nat.mul_succ]; split <;> omega

theorem sumW_pos (f : Nat → Bool) (w : Nat → Nat) (i : Nat) (hi : f i = true) : ∀ m, i < m → w i ≤ sumW f w m
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    simp only [sumW]
    by_cases hm : i = m
    · subst hm; simp [hi]
    · have := sumW_pos f w i hi m (by omega); split <;> omega

theorem sumW_zero (f : Nat → Bool) (w : Nat → Nat) : ∀ m, (∀ i < m, f i = false) → sumW f w m = 0
  | 0, _ => rfl
  | m + 1, h => by simp only [sumW, h m (by omega), sumW_zero f w m (fun i hi => h i (by omega))]; rfl

theorem filter_range_length (f : Nat → Bool) : ∀ m, ((List.range m).filter f).length = sumW f (fun _ => 1) m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_range_length f m]
    simp only [sumW]; cases h : f m <;> simp [List.filter, h]

/-- A token at `i`: `x[i]` equals the next bit, as `tokens` counts them. -/
def tok (x : St) (i : Nat) : Bool := x[i]! == x[(i + 1) % x.length]!

theorem tokens_eq (x : St) : tokens x = sumW (tok x) (fun _ => 1) x.length := filter_range_length _ _

/-- Each token weighs `2N - i`: the further right, the lighter. -/
def rank (x : St) : Nat := sumW (tok x) (fun i => 2 * x.length - i) x.length

theorem getElem!_map_range (g : Nat → Bool) (n i : Nat) (hi : i < n) : ((List.range n).map g)[i]! = g i := by
  simp [hi]

theorem exists_token (x : St) (hodd : x.length % 2 = 1) : ∃ i < x.length, tok x i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i < x.length, tok x i = false := fun i hi => by
    cases h : tok x i
    · rfl
    · exact absurd ⟨i, hi, h⟩ hno
  have alt : ∀ i < x.length, x[i]! = (x[0]! == (i % 2 == 0)) := by
    intro i; induction i with
    | zero => intro _; cases x[0]! <;> rfl
    | succ i ih =>
      intro hi
      have h1 := hall i (by omega)
      have h2 := ih (by omega)
      simp only [tok, Nat.mod_eq_of_lt hi] at h1
      have hp : ((i + 1) % 2 == 0) = !(i % 2 == 0) := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · have : (i + 1) % 2 = 1 := by omega
          simp [h, this]
        · have : (i + 1) % 2 = 0 := by omega
          simp [h, this]
      rw [hp]; revert h1 h2
      generalize x[i]! = a; generalize x[i+1]! = b; generalize x[0]! = c; generalize (i % 2 == 0) = d
      cases a <;> cases b <;> cases c <;> cases d <;> simp
  obtain ⟨m, hm⟩ : ∃ m, x.length = 2 * m + 1 := ⟨x.length / 2, by omega⟩
  have h1 := hall (2 * m) (by omega)
  have h2 := alt (2 * m) (by omega)
  simp only [tok, hm, Nat.mod_self] at h1
  have : 2 * m % 2 = 0 := by omega
  rw [this] at h2
  revert h1 h2; generalize x[2 * m]! = a; generalize x[0]! = c
  cases a <;> cases c <;> simp

theorem token_before_last (x : St) (hodd : x.length % 2 = 1) (hg : tokens x ≠ 1) :
    ∃ j, j + 1 < x.length ∧ tok x j = true := by
  apply Classical.byContradiction; intro hno
  obtain ⟨i, hi, ht⟩ := exists_token x hodd
  obtain ⟨m, hm⟩ : ∃ m, x.length = m + 1 := ⟨x.length - 1, by omega⟩
  have hz : sumW (tok x) (fun _ => 1) m = 0 := sumW_zero _ _ _ (fun k hk => by
    cases h : tok x k
    · rfl
    · exact absurd ⟨k, by omega, h⟩ hno)
  have hpos := sumW_pos (tok x) (fun _ => 1) i ht x.length hi
  rw [tokens_eq] at hg
  rw [hm] at hg hpos
  simp only [sumW, hz] at hg hpos
  revert hg hpos; cases tok x m <;> simp

/-- One step: every process keeps the flipped bit except process `k`, which keeps its own. -/
def kick (x : St) (k : Nat) : St := (List.range x.length).map fun i => if i = k then x[i]! else !x[i]!

theorem kick_length (x : St) (k : Nat) : (kick x k).length = x.length := by simp [kick]

theorem tok_kick (x : St) (j : Nat) (hj : j + 1 < x.length) (ht : tok x j = true) (i : Nat)
    (hi : i < x.length) :
    tok (kick x (j + 1)) i = if i = j then false else if i = j + 1 then !tok x i else tok x i := by
  have hn : 0 < x.length := by omega
  have hc := Nat.mod_lt (i + 1) hn
  simp only [tok, kick_length] at ht ⊢
  simp only [kick, getElem!_map_range _ _ _ hi, getElem!_map_range _ _ _ hc]
  rw [Nat.mod_eq_of_lt hj] at ht
  by_cases hij : i = j
  · subst hij
    rw [Nat.mod_eq_of_lt hj]
    simp only [↓reduceIte, show i ≠ i + 1 by omega]
    revert ht; generalize x[i]! = a; generalize x[i+1]! = b; cases a <;> cases b <;> simp
  · have hne : (i + 1) % x.length ≠ j + 1 := by
      intro h
      by_cases hlt : i + 1 < x.length
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have : i + 1 = x.length := by omega
        rw [this, Nat.mod_self] at h; omega
    simp only [hij, hne]
    by_cases hik : i = j + 1
    · simp only [hik, ↓reduceIte]
      generalize x[j+1]! = a; generalize x[(j + 1 + 1) % x.length]! = b; cases a <;> cases b <;> simp
    · simp only [hik]
      generalize x[i]! = a; generalize x[(i + 1) % x.length]! = b; cases a <;> cases b <;> simp

theorem rank_kick (x : St) (j : Nat) (hj : j + 1 < x.length) (ht : tok x j = true) :
    rank (kick x (j + 1)) < rank x := by
  unfold rank; rw [kick_length]
  let h : Nat → Bool := fun i => if i = j then false else tok x i
  have e1 := sumW_update (tok x) h (fun i => 2 * x.length - i) j x.length (by omega)
    (fun i _ hij => by simp [h, hij])
  have e2 := sumW_update h (tok (kick x (j + 1))) (fun i => 2 * x.length - i) (j + 1) x.length hj
    (fun i hi hik => by rw [tok_kick x j hj ht i hi]; simp [h, hik])
  rw [tok_kick x j hj ht (j + 1) hj] at e2
  simp only [h, ht, ↓reduceIte, show j + 1 ≠ j by omega, Bool.false_eq_true] at e1 e2
  cases hk : tok x (j + 1) <;> simp only [hk, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at e1 e2 <;> omega

/-! ## Every odd ring stabilises -/

/-- Process `i`'s distribution: a fair coin when its bit equals its left neighbour's, else that bit. -/
def move (n : Nat) (x : St) (i : Nat) : List (Rat × Bool) :=
  let left := x[(i + n - 1) % n]!
  if x[i]! == left then [(0.5, false), (0.5, true)] else [(1.0, left)]

theorem dist_eq (n : Nat) (x : St) : dist (chainOf Rat n) x = product ((List.range n).map (move n x)) := rfl

theorem move_nonneg (n : Nat) (x : St) (i : Nat) : ∀ pt ∈ move n x i, 0 ≤ pt.1 := by
  intro pt hpt
  simp only [move] at hpt
  split at hpt
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl <;> exact (by decide +kernel : (0 : Rat) ≤ 0.5)
  · simp only [List.mem_singleton] at hpt
    subst hpt; exact (by decide +kernel : (0 : Rat) ≤ 1.0)

theorem move_total (n : Nat) (x : St) (i : Nat) : wsum (move n x i) (fun _ => 1) = 1 := by
  simp only [move]
  split
  · simp only [wsum_cons, wsum_nil]; exact (by decide +kernel : (0.5 : Rat) * 1 + (0.5 * 1 + 0) = 1)
  · simp only [wsum_cons, wsum_nil]; exact (by decide +kernel : (1.0 : Rat) * 1 + 0 = 1)

/-- Rings of `N` bits are closed under the step, whose weights are at least 0 and sum to 1. -/
theorem frame (n : Nat) : Frame (chainOf Rat n) stable (fun s => s.length = n) where
  closed := fun s _ _ pt hpt => by
    rw [dist_eq] at hpt
    simpa using length_of_mem_product _ pt hpt
  nonneg := fun s _ _ pt hpt => by
    rw [dist_eq] at hpt
    refine nonneg_of_mem_product _ ?_ pt hpt
    intro d hd
    simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact move_nonneg n s i
  total := fun s _ _ => by
    rw [dist_eq]
    refine wsum_one_product _ ?_
    intro d hd
    simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact move_total n s i

theorem kick_mem (x : St) (j : Nat) (hj : j + 1 < x.length) (ht : tok x j = true) :
    ∃ p, (1/2 : Rat) ^ x.length ≤ p ∧ (p, kick x (j + 1)) ∈ dist (chainOf Rat x.length) x := by
  rw [dist_eq]
  have := mem_product_map (move x.length x) (fun i => if i = j + 1 then x[i]! else !x[i]!)
    (List.range x.length) ?_
  · simpa [kick] using this
  intro i hi
  simp only [List.mem_range] at hi
  have h05 : (1/2 : Rat) ≤ 0.5 := by decide +kernel
  have h10 : (1/2 : Rat) ≤ 1.0 := by decide +kernel
  simp only [move]
  by_cases hik : i = j + 1
  · subst hik
    have hl : (j + 1 + x.length - 1) % x.length = j := by
      rw [show j + 1 + x.length - 1 = j + x.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [tok, Nat.mod_eq_of_lt hj] at ht
    simp only [hl, ↓reduceIte]
    revert ht; generalize x[j]! = a; generalize x[j+1]! = b
    cases a <;> cases b <;> simp [h05]
  · simp only [hik, ↓reduceIte]
    generalize x[i]! = a; generalize x[(i + x.length - 1) % x.length]! = b
    cases a <;> cases b <;> simp [h05, h10]

#guard_msgs (drop info) in
/-- Every ring of an odd number `N` of bits stabilises with probability 1. -/
theorem stabilises (n : Nat) (hn : n % 2 = 1) {s : St} (hs : s.length = n) :
    ReachProb (chainOf Rat n) stable s 1 := by
  have hq0 : (0 : Rat) < (1/2) ^ n := Rat.pow_pos (by decide +kernel)
  have hq1 : (1/2 : Rat) ^ n ≤ 1 := pow_le_one' (by decide +kernel) (by decide +kernel) n
  refine (Cert.ofRanks (x := fun _ => 1) (fun s => s.length = n) (frame n) (fun _ _ => by decide +kernel)
    (fun _ _ => Rat.le_refl) (fun _ _ _ => rfl) (fun s hs hg => ((frame n).total s hs hg).symm)
    rank (2 * n * n) ?_ ((1/2) ^ n) hq0 hq1 ?_).reachProb hs
  · intro s hs; subst hs
    exact sumW_le _ _ _ _ (fun i _ => by omega)
  · intro s hs hg _; subst hs
    obtain ⟨j, hj, ht⟩ := token_before_last s hn (by simpa [stable] using hg)
    obtain ⟨p, hp, hmem⟩ := kick_mem s j hj ht
    exact ⟨(p, kick s (j + 1)), hmem, hp, rank_kick s j hj ht, Or.inr (by decide +kernel)⟩

theorem init_length (n : Nat) : ∀ s ∈ (chainOf Rat n).init, s.length = n := by
  intro s hs
  simp only [chainOf, List.mem_map, List.mem_range] at hs
  obtain ⟨m, _, rfl⟩ := hs
  simp

#guard_msgs (drop info) in
/-- herman with an odd number `N` of processes: from every initial state the ring stabilises with
probability 1 (PRISM's `P>=1 [ F "stable" ]`). -/
theorem stabilises_init (n : Nat) (hn : n % 2 = 1) : ∀ s ∈ (chainOf Rat n).init,
    ReachProb (chainOf Rat n) stable s 1 :=
  fun s hs => stabilises n hn (init_length n s hs)

/-- info: 'PrismExamples.Proofs.Herman.stabilises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stabilises
/-- info: 'PrismExamples.Proofs.Herman.stabilises_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stabilises_init

/-! ## Exact expected steps for herman3 and herman5 -/

/-- The certificate the kernel finds and checks for `N` processes. -/
def found (n : Nat) : List St × (St → Rat) × (St → Nat) :=
  let S := reachable (chainOf Rat n)
  let y := (solveReward (chainOf Rat n) stable step S).getD []
  let r := ranks (chainOf Rat n) stable S
  (S, fun s => (y.lookup s).getD 0, fun s => ((r.lookup s).join).getD 0)

#guard_msgs (drop info) in
/-- herman3: the most expected steps to stabilise is 4/3. -/
theorem herman3_steps : FilterMax (ExpReward (chainOf Rat 3) stable step) (chainOf Rat 3).init (4/3) :=
  rewardMax_of_check (S := (found 3).1) (y := (found 3).2.1) (rank := (found 3).2.2) (q := 1/2^3)
    (by decide +kernel)

#guard_msgs (drop info) in
/-- herman5: the most expected steps to stabilise is 16/5. -/
theorem herman5_steps : FilterMax (ExpReward (chainOf Rat 5) stable step) (chainOf Rat 5).init (16/5) :=
  rewardMax_of_check (S := (found 5).1) (y := (found 5).2.1) (rank := (found 5).2.2) (q := 1/2^5)
    (by decide +kernel)

/-- info: 'PrismExamples.Proofs.Herman.herman3_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms herman3_steps
/-- info: 'PrismExamples.Proofs.Herman.herman5_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms herman5_steps

end PrismExamples.Proofs.Herman
