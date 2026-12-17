import TlaExamples.Allocator

/-! # allocator: SimpleAllocator's invariants proved

SimpleAllocator.cfg (three clients, two resources): `TypeInvariant` and `ResourceMutex` (no
resource is allocated to two clients) hold in every reachable state of `simple`.

A set of resources is a bit mask below 4, so the proof splits in two. Facts about masks (a union
of masks is a mask, what `Allocate` may take is disjoint from what any client holds, removing
resources keeps a mask disjoint from another) are lemmas about two or three numbers below 4,
checked by `decide`. The invariant itself needs one strengthening: each list has three entries,
so the union `available` is taken over exactly the clients' allocations. Mutual exclusion is
then inductive: `Allocate` gives a client only resources outside the union of every allocation,
and `Return` only shrinks an allocation. -/

namespace TlaExamples.Proofs.Allocator
open LeanFM.Inductive TlaExamples.Allocator

/-! ## Masks -/

theorem or_lt' : ∀ x, x < 4 → ∀ y, y < 4 → x ||| y < 4 := by decide
theorem or_lt (x y : Nat) (hx : x < 4) (hy : y < 4) : x ||| y < 4 := or_lt' x hx y hy

theorem diff_lt' : ∀ x, x < 4 → ∀ S, S < 4 → diff x S < 4 := by decide
theorem diff_lt (x S : Nat) (hx : x < 4) (hS : S < 4) : diff x S < 4 := diff_lt' x hx S hS

theorem diff_disj' : ∀ x, x < 4 → ∀ S, S < 4 → ∀ y, y < 4 → x &&& y = 0 →
    diff x S &&& y = 0 ∧ y &&& diff x S = 0 := by decide
theorem diff_disj (x S y : Nat) (hx : x < 4) (hS : S < 4) (hy : y < 4) (h : x &&& y = 0) :
    diff x S &&& y = 0 ∧ y &&& diff x S = 0 := diff_disj' x hx S hS y hy h

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
theorem or_disj' : ∀ x, x < 4 → ∀ S, S < 4 → ∀ y, y < 4 → x &&& y = 0 → S &&& y = 0 →
    (x ||| S) &&& y = 0 ∧ y &&& (x ||| S) = 0 := by decide
theorem or_disj (x S y : Nat) (hx : x < 4) (hS : S < 4) (hy : y < 4) (h1 : x &&& y = 0)
    (h2 : S &&& y = 0) : (x ||| S) &&& y = 0 ∧ y &&& (x ||| S) = 0 := or_disj' x hx S hS y hy h1 h2

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
theorem take_disj' : ∀ a0, a0 < 4 → ∀ a1, a1 < 4 → ∀ a2, a2 < 4 → ∀ u, u < 4 → ∀ S, S < 4 →
    sub S (available [a0, a1, a2] &&& u) = true → S &&& a0 = 0 ∧ S &&& a1 = 0 ∧ S &&& a2 = 0 := by
  decide
/-- What `Allocate` may take is disjoint from each of three allocations. -/
theorem take_disj (a0 a1 a2 u S : Nat) (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (hu : u < 4)
    (hS : S < 4) (h : sub S (available [a0, a1, a2] &&& u) = true) :
    S &&& a0 = 0 ∧ S &&& a1 = 0 ∧ S &&& a2 = 0 := take_disj' a0 h0 a1 h1 a2 h2 u hu S hS h

/-! ## The invariant -/

theorem getElem!_set (l : List Nat) (i j : Nat) (v : Nat) (h : i < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

structure Inv (s : Simple) : Prop where
  lenU : s.unsat.length = 3
  lenA : s.alloc.length = 3
  boundU : ∀ c < 3, s.unsat[c]! < 4
  boundA : ∀ c < 3, s.alloc[c]! < 4
  mutex : ∀ a < 3, ∀ b < 3, a ≠ b → s.alloc[a]! &&& s.alloc[b]! = 0

/-- A three-entry list is its three entries. -/
theorem three (l : List Nat) (h : l.length = 3) : l = [l[0]!, l[1]!, l[2]!] := by
  match l, h with
  | [a, b, c], _ => rfl

theorem set_bound (l : List Nat) (hl : l.length = 3) (hb : ∀ c < 3, l[c]! < 4) (i v : Nat) (hi : i < 3)
    (hv : v < 4) : ∀ c < 3, (l.set i v)[c]! < 4 := by
  intro c hc
  rw [getElem!_set _ _ _ _ (by omega)]
  split
  · exact hv
  · exact hb c hc

theorem inv_step : ∀ a ∈ simple.actions, ∀ s, Inv s → ∀ t ∈ a.2 s, Inv t := by
  intro a ha s hs t ht
  have := hs.lenA; have := hs.lenU
  simp only [simple, List.mem_cons, List.not_mem_nil, or_false] at ha
  have hcl : ∀ c, c ∈ clients → c < 3 := by intro c hc; simp [clients] at hc; omega
  have hms : ∀ S, S ∈ allMasks → S < 4 := by intro S hS; simp [allMasks] at hS; omega
  rcases ha with rfl | rfl | rfl <;>
    simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
      Option.some.injEq] at ht <;> obtain ⟨c, hc, S, hS, hg, rfl⟩ := ht <;>
    have hc := hcl c hc <;> have hS := hms S hS
  · -- Request
    exact ⟨by simp [hs.lenU], hs.lenA, set_bound _ hs.lenU hs.boundU _ _ hc hS, hs.boundA, hs.mutex⟩
  · -- Allocate
    have hu := hs.boundU c hc
    have hac := hs.boundA c hc
    have hA := three s.alloc hs.lenA
    have ht := take_disj s.alloc[0]! s.alloc[1]! s.alloc[2]! s.unsat[c]! S (hs.boundA 0 (by omega))
      (hs.boundA 1 (by omega)) (hs.boundA 2 (by omega)) hu hS (by rw [← hA]; exact hg.2)
    have hSb : ∀ b < 3, S &&& s.alloc[b]! = 0 := by
      intro b hb
      have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2
    refine ⟨by simp [hs.lenU], by simp [hs.lenA],
      set_bound _ hs.lenU hs.boundU _ _ hc (diff_lt _ _ hu hS),
      set_bound _ hs.lenA hs.boundA _ _ hc (or_lt _ _ hac hS), ?_⟩
    intro a ha b hb hab
    dsimp only
    rw [getElem!_set _ _ _ _ (by omega), getElem!_set _ _ _ _ (by omega)]
    split <;> split
    · omega
    · subst_vars
      exact (or_disj _ _ _ hac hS (hs.boundA b hb) (hs.mutex _ hc _ hb hab) (hSb b hb)).1
    · subst_vars
      exact (or_disj _ _ _ hac hS (hs.boundA a ha) (hs.mutex _ hc _ ha (Ne.symm hab)) (hSb a ha)).2
    · exact hs.mutex a ha b hb hab
  · -- Return
    have hac := hs.boundA c hc
    refine ⟨hs.lenU, by simp [hs.lenA], hs.boundU,
      set_bound _ hs.lenA hs.boundA _ _ hc (diff_lt _ _ hac hS), ?_⟩
    intro a ha b hb hab
    dsimp only
    rw [getElem!_set _ _ _ _ (by omega), getElem!_set _ _ _ _ (by omega)]
    split <;> split
    · omega
    · subst_vars
      exact (diff_disj _ _ _ hac hS (hs.boundA b hb) (hs.mutex _ hc _ hb hab)).1
    · subst_vars
      exact (diff_disj _ _ _ hac hS (hs.boundA a ha) (hs.mutex _ hc _ ha (Ne.symm hab))).2
    · exact hs.mutex a ha b hb hab

theorem inv_reachable : ∀ s, simple.toSpec.Reachable s → Inv s := by
  apply invariant
  · intro s hs
    simp only [simple, List.mem_singleton] at hs; subst hs
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  · exact inv_step

/-- SimpleAllocator.cfg: `TypeInvariant` and `ResourceMutex` in every reachable state. -/
theorem SimpleAllocator_invariants : ∀ s, simple.toSpec.Reachable s →
    (s.unsat.all (· ≤ full) && s.alloc.all (· ≤ full)) = true ∧ mutex s.alloc = true := by
  intro s h
  have hs := inv_reachable s h
  have hU := three s.unsat hs.lenU
  have hA := three s.alloc hs.lenA
  have u0 := hs.boundU 0 (by omega); have u1 := hs.boundU 1 (by omega); have u2 := hs.boundU 2 (by omega)
  have a0 := hs.boundA 0 (by omega); have a1 := hs.boundA 1 (by omega); have a2 := hs.boundA 2 (by omega)
  have m01 := hs.mutex 0 (by omega) 1 (by omega) (by omega)
  have m02 := hs.mutex 0 (by omega) 2 (by omega) (by omega)
  have m12 := hs.mutex 1 (by omega) 2 (by omega) (by omega)
  have m10 := hs.mutex 1 (by omega) 0 (by omega) (by omega)
  have m20 := hs.mutex 2 (by omega) 0 (by omega) (by omega)
  have m21 := hs.mutex 2 (by omega) 1 (by omega) (by omega)
  constructor
  · rw [hU, hA]
    simp only [List.all_cons, List.all_nil, full, Bool.and_true, Bool.and_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> exact decide_eq_true (by omega)
  · simp only [mutex, clients, List.all_cons, List.all_nil, m01, m02, m12, m10, m20, m21]
    simp

/-- info: 'TlaExamples.Proofs.Allocator.SimpleAllocator_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SimpleAllocator_invariants

end TlaExamples.Proofs.Allocator
