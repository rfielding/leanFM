import TlaExamples.Ewd840

/-! # EWD 840: termination detection on a ring, for every number of nodes

`EWD840.cfg` checks `TypeOK`, `TerminationDetection` and `Inv` with `N = 3` nodes;
`SyncTerminationDetection.cfg` checks `TDCorrect` of the synchronous abstraction with `N = 7`.
Both hold here for every `N`.

`Inv` is Dijkstra's own invariant, and it is what makes the proof go: with `P0` (every node the
token has passed, `i > tpos`, is passive), `P1` (some node the token has yet to visit, `j ≤ tpos`, is
black) and `P2` (the token is black), `P0 ∨ P1 ∨ P2` is inductive together with `TypeOK` and the
lengths of the two lists. The case to understand is a message: an active node `i` can only be at or
before the token when `P0` holds (it is active), so a message to a node the token has passed
(`j > tpos ≥ i`) blackens `i`, which makes `P1` hold; a message to a node not yet passed keeps `P0`.
Passing the token on from a black node makes the token black (`P2`). `TerminationDetection`
then follows: at node 0 with a white token, node 0 white and passive, `P1` and `P2` are false, so
`P0` says every other node is passive too.

`TDCorrect` of the synchronous spec is inductive by itself: termination is only ever detected,
or kept detected, when every node is passive, and an active node (one that can wake others or
terminate) proves it was not yet detected. The proofs are by hand through
`LeanFM.Inductive.invariant`, since the invariant is a disjunction with quantifiers over nodes. -/

namespace TlaExamples.Proofs.Ewd840
open LeanFM.Inductive TlaExamples.Ewd840

/-- Every initial list of `k` Booleans has length `k`. -/
theorem bools_length : ∀ k, ∀ l ∈ bools k, l.length = k
  | 0, l, h => by simp [bools] at h; simp [h]
  | k + 1, l, h => by
    simp only [bools, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨t, ht, b, -, rfl⟩ := h
    simp [bools_length k t ht]

theorem getElem!_set_bool (l : List Bool) (k i : Nat) (v : Bool) :
    (l.set k v)[i]! = if k = i ∧ i < l.length then v else l[i]! := by
  simp only [getElem!_def, List.getElem?_set]
  by_cases hk : k = i
  · subst hk; by_cases hi : k < l.length <;> simp [hi]
  · simp [hk]

/-- Every node at or after the token, going the token's way round, is passive. -/
def P0 (N : Nat) (s : St) : Prop := ∀ i, i < N → s.tpos < i → s.active[i]! = false
/-- Some node the token has still to visit is black. -/
def P1 (s : St) : Prop := ∃ j, j ≤ s.tpos ∧ s.color[j]! = true

/-- `TypeOK` and Dijkstra's invariant `P0 ∨ P1 ∨ P2` (P2: the token is black). -/
structure Inv (N : Nat) (s : St) : Prop where
  activeLen : s.active.length = N
  colorLen : s.color.length = N
  tpos : s.tpos < N
  main : P0 N s ∨ P1 s ∨ s.tcolor = true

theorem inv_init (N : Nat) : ∀ s ∈ (ewd840 N).init, Inv N s := by
  simp only [ewd840, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro s ⟨a, ha, c, hc, t, ht, rfl⟩
  exact ⟨bools_length N a ha, bools_length N c hc, ht, Or.inr (Or.inr rfl)⟩

theorem inv_initiate (N : Nat) (s : St) (h : Inv N s) (hg : s.tpos = 0 ∧ (s.tcolor = true ∨ s.color[0]! = true)) :
    Inv N { s with tpos := N - 1, tcolor := false, color := s.color.set 0 false } :=
  ⟨h.activeLen, by simp [h.colorLen], by have := h.tpos; simp; omega,
    Or.inl fun i hi hlt => by simp at hlt; omega⟩

theorem inv_pass (N : Nat) (s : St) (h : Inv N s) (i : Nat) (hi : 1 ≤ i)
    (hg : s.tpos = i ∧ (s.active[i]! = false ∨ s.color[i]! = true ∨ s.tcolor = true)) :
    Inv N { s with tpos := i - 1, tcolor := s.color[i]! || s.tcolor, color := s.color.set i false } := by
  obtain ⟨hal, hcl, htp, hm⟩ := h
  obtain ⟨rfl, hg⟩ := hg
  refine ⟨hal, by simp [hcl], by simp; omega, ?_⟩
  by_cases hb : s.color[s.tpos]! = true ∨ s.tcolor = true
  · right; right; simpa using hb
  · simp only [not_or, Bool.not_eq_true] at hb
    rcases hm with h0 | ⟨j, hj, hjc⟩ | h2
    · left
      intro k hk hlt
      simp only at hlt ⊢
      by_cases hkt : k = s.tpos
      · subst hkt; simpa [hb] using hg
      · exact h0 k hk (by omega)
    · right; left
      have hjt : j ≠ s.tpos := fun e => by subst e; simp [hb.1] at hjc
      exact ⟨j, by simp; omega, by
        rw [getElem!_set_bool]; split
        · rename_i e; exact absurd e.1.symm hjt
        · exact hjc⟩
    · simp [hb.2] at h2

theorem inv_send (N : Nat) (s : St) (h : Inv N s) (i j : Nat) (hi : i < N) (hact : s.active[i]! = true) :
    Inv N { s with active := s.active.set j true, color := if j > i then s.color.set i true else s.color } := by
  obtain ⟨hal, hcl, htp, hm⟩ := h
  have hcl' : (if j > i then s.color.set i true else s.color).length = N := by split <;> simp [hcl]
  -- colors only get blacker
  have hblack : ∀ k : Nat, s.color[k]! = true → (if j > i then s.color.set i true else s.color)[k]! = true := by
    intro k hk; split
    · rw [getElem!_set_bool]; split <;> simp_all
    · exact hk
  refine ⟨by simp [hal], hcl', htp, ?_⟩
  rcases hm with h0 | ⟨k, hk, hkc⟩ | h2
  · -- the sender is at or before the token
    have hit : i ≤ s.tpos := Nat.le_of_not_lt fun hlt => by simp [h0 i hi hlt] at hact
    by_cases hji : j > i
    · by_cases hjt : s.tpos < j
      · right; left
        refine ⟨i, hit, ?_⟩
        simp only [hji, ite_true]; rw [getElem!_set_bool]; simp [hcl, hi]
      · left
        intro k hk hlt
        simp only at hlt ⊢
        rw [getElem!_set_bool]; split
        · omega
        · exact h0 k hk hlt
    · left
      intro k hk hlt
      simp only at hlt ⊢
      rw [getElem!_set_bool]; split
      · omega
      · exact h0 k hk hlt
  · right; left; exact ⟨k, hk, hblack k hkc⟩
  · right; right; exact h2

theorem inv_deactivate (N : Nat) (s : St) (h : Inv N s) (i : Nat) :
    Inv N { s with active := s.active.set i false } := by
  obtain ⟨hal, hcl, htp, hm⟩ := h
  refine ⟨by simp [hal], hcl, htp, ?_⟩
  rcases hm with h0 | h1 | h2
  · left; intro k hk hlt; simp only at hlt ⊢; rw [getElem!_set_bool]; split
    · rfl
    · exact h0 k hk hlt
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem inv_step (N : Nat) : ∀ a ∈ (ewd840 N).actions, ∀ s, Inv N s → ∀ t ∈ a.2 s, Inv N t := by
  simp only [ewd840, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range', List.mem_range]
  rintro a (((rfl | ⟨i, ⟨k, hk, rfl⟩, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) s h t ht
  · simp only at ht; split at ht
    · simp only [List.mem_singleton] at ht; subst ht; rename_i hg; exact inv_initiate N s h (by simpa using hg)
    · simp at ht
  · simp only at ht; split at ht
    · simp only [List.mem_singleton] at ht; subst ht
      rename_i hg; exact inv_pass N s h _ (by omega) (by simpa using hg)
    · simp at ht
  · simp only at ht; split at ht
    · simp only [List.mem_map, List.mem_filter] at ht
      obtain ⟨j, -, rfl⟩ := ht
      exact inv_send N s h i j hi ‹_›
    · simp at ht
  · simp only at ht; split at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact inv_deactivate N s h i
    · simp at ht

theorem getElem!_eq_of_lt (l : List Bool) (k : Nat) (h : k < l.length) : l[k]! = l[k] := by
  simp [h]

/-- `TypeOK` (`tpos ∈ 0..N-1`), `TerminationDetection` and `Inv` of `EWD840.cfg` (there `N = 3`) in
every reachable state of `ewd840 N`, for every number of nodes `N`. -/
theorem EWD840_invariants (N : Nat) : ∀ s, (ewd840 N).toSpec.Reachable s →
    decide (s.tpos < N) = true ∧ terminationDetection s = true ∧ inv N s = true := by
  intro s hs
  obtain ⟨hal, hcl, htp, hm⟩ := invariant (ewd840 N) (Inv N) (inv_init N) (inv_step N) s hs
  refine ⟨by simpa using htp, ?_, ?_⟩
  · have key : s.tpos = 0 → s.tcolor = false → s.color[0]! = false → s.active[0]! = false →
        terminated s = true := by
      intro h0 h1 h2 h3
      simp only [terminated, List.all_eq_true, Bool.not_eq_true']
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← getElem!_eq_of_lt _ _ hk]
      rcases hm with hP0 | ⟨j, hj, hjc⟩ | h2'
      · by_cases hk0 : k = 0
        · subst hk0; exact h3
        · exact hP0 k (by omega) (by omega)
      · obtain rfl : j = 0 := by omega
        simp [h2] at hjc
      · simp [h1] at h2'
    clear hm
    unfold terminationDetection
    by_cases h0 : s.tpos = 0
    · cases h1 : s.tcolor <;> cases h2 : s.color[0]! <;> cases h3 : s.active[0]! <;> simp [h0, h1, h2, h3, key]
    · simp [h0]
  · simp only [inv, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rcases hm with hP0 | ⟨j, hj, hjc⟩ | h2
    · left; left; intro i hi
      by_cases hlt : s.tpos < i
      · right; exact hP0 i hi hlt
      · left; omega
    · left; right; exact ⟨j, by omega, hjc⟩
    · right; exact h2

/-! ### SyncTerminationDetection -/

/-- `TDCorrect` is inductive on its own: termination is detected only when every node is passive. -/
theorem sync_init (N : Nat) : ∀ s ∈ (sync N).init, (s.terminationDetected = true → s.active.all (!·) = true) := by
  simp only [sync, List.mem_flatMap, List.mem_map]
  rintro s ⟨a, -, d, hd, rfl⟩ h
  simp only at h ⊢; subst h
  split at hd <;> simp_all

/-- A node that is active is in the list. -/
theorem mem_of_getElem! (l : List Bool) (i : Nat) (h : l[i]! = true) : true ∈ l := by
  by_cases hi : i < l.length
  · rw [getElem!_eq_of_lt _ _ hi] at h; rw [← h]; exact List.getElem_mem hi
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hi)] at h

/-- Termination detected means every node passive, so no node is active. -/
theorem not_detected (s : Sync) (hs : s.terminationDetected = true → s.active.all (!·) = true)
    (i : Nat) (hact : s.active[i]! = true) : s.terminationDetected = false := by
  cases h : s.terminationDetected
  · rfl
  · have := hs h
    simp only [List.all_eq_true, Bool.not_eq_true'] at this
    exact absurd (this true (mem_of_getElem! _ _ hact)) (by decide)

theorem sync_step (N : Nat) : ∀ a ∈ (sync N).actions, ∀ s,
    (s.terminationDetected = true → s.active.all (!·) = true) →
    ∀ t ∈ a.2 s, (t.terminationDetected = true → t.active.all (!·) = true) := by
  simp only [sync, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  rintro a ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩) | rfl) s hs t ht <;> simp only at ht <;> split at ht <;>
    (try simp only [List.not_mem_nil] at ht) <;> rename_i hact
  · have hnd := not_detected s hs i hact
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    intro hdt
    simp only at hdt ⊢
    split at hd
    · simp only [List.mem_singleton] at hd; subst hd; exact hdt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [hnd] at hdt
      · exact hdt
  · rw [List.mem_singleton] at ht; subst ht; intro hdt; simp [not_detected s hs i hact] at hdt
  · rw [List.mem_singleton] at ht; subst ht; intro; assumption

/-- `TypeOK` (trivial here) and `TDCorrect` of `SyncTerminationDetection.cfg` (there `N = 7`) in every
reachable state of `sync N`, for every `N`. -/
theorem SyncTerminationDetection_invariants (N : Nat) : ∀ s, (sync N).toSpec.Reachable s →
    (!s.terminationDetected || s.active.all (!·)) = true := by
  intro s hs
  have := invariant (sync N) _ (sync_init N) (sync_step N) s hs
  cases h : s.terminationDetected <;> simp_all

/-- info: 'TlaExamples.Proofs.Ewd840.EWD840_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EWD840_invariants
/-- info: 'TlaExamples.Proofs.Ewd840.SyncTerminationDetection_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SyncTerminationDetection_invariants

end TlaExamples.Proofs.Ewd840
