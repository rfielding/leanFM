import TlaExamples.TeachingConcurrency
import LeanFM.InductiveTactic

/-! # Teaching Concurrency: when all are done, some process read 1, for any number of processes

Lamport's algorithm: N processes in a ring, each writes `x[i] := 1` and then reads its
predecessor's `x` into `y[i]`. When all are done, some `y[i]` is 1 (`PCorrect`). TLC checks it for
N = 5 (Simple.cfg, atomic registers, 723 states) and N = 8 (SimpleRegular.cfg, regular registers,
277,726 states). Both, with their `TypeOK` and `Inv`, are proved here for every N ≥ 1 (for N = 0 every
process is vacuously done and none read anything, so `PCorrect` fails).

`Inv` is Lamport's own inductive invariant, and the proof follows it in two parts:

* `x[i] = 1` once process i has written (for regular registers: `x[i] = {1}` once it is at `b` or
  done), with the type: inductive alone, proved by `houdini`. One trick: the bound on `x` is
  stated for every index, `∀ i, x[i]! ≤ 1`, so reading the predecessor `x[(i + N - 1) % N]!` needs
  no argument that the index is in range.
* some process is not done, or some `y` is 1. A process finishing reads its predecessor: if the
  predecessor has not started it is not done (and it is not the reader, whose pc was `b`);
  otherwise it has written 1, so the reader's `y` is 1. This step needs the first part in the
  state it starts from, so it is proved by `LeanFM.Inductive.invariant` with `Reachable s` as part
  of the invariant: the first part, already proved for reachable states, can then be used. -/

namespace TlaExamples.Proofs.TeachingConcurrency
open LeanFM.Inductive TlaExamples.TeachingConcurrency

/-- Reading a list after `set` at an index inside it. -/
theorem get_set (l : List Nat) (i j v : Nat) (h : i < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

/-- A property of every index inside a list is a property of every member. -/
theorem all_of_get (l : List Nat) (P : Nat → Prop) (h : ∀ i < l.length, P l[i]!) : ∀ v ∈ l, P v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := h i hi
  rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

/-- A replicated list reads its value inside. -/
theorem replicate_get (N v i : Nat) (h : i < N) : (List.replicate N v)[i]! = v := by
  simp [h]

/-- A list of zeros reads 0 everywhere (past its end too, the default). -/
theorem replicate_get0 (N i : Nat) : (List.replicate N 0)[i]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

#guard_msgs (drop info) in
set_option maxHeartbeats 0 in
set_option houdini.goalHeartbeats 0 in
/-- Simple: the type, and `pc[i] ≠ a → x[i] = 1`, which houdini proves inductive on its own. -/
theorem simple_basic (N : Nat) : ∀ s, (simple N).toSpec.Reachable s →
    (s.x.length = N ∧ s.y.length = N ∧ s.pc.length = N) ∧ (∀ i : Nat, s.x[i]! ≤ 1) ∧
    (∀ i < N, s.y[i]! ≤ 1) ∧ (∀ i < N, s.pc[i]! ≤ 2) ∧ (∀ i < N, s.pc[i]! ≠ 0 → s.x[i]! = 1) := by
  houdini [fun s => s.x.length = N ∧ s.y.length = N ∧ s.pc.length = N,
           fun s => ∀ i : Nat, s.x[i]! ≤ 1,
           fun s => ∀ i < N, s.y[i]! ≤ 1,
           fun s => ∀ i < N, s.pc[i]! ≤ 2,
           fun s => ∀ i < N, s.pc[i]! ≠ 0 → s.x[i]! = 1]
    unfolding [List.mem_filterMap, List.mem_range, get_set, replicate_get0]

#guard_msgs (drop info) in
set_option maxHeartbeats 0 in
set_option houdini.goalHeartbeats 0 in
/-- SimpleRegular: the type, and `pc[i] ∈ {b, Done} → x[i] = {1}`, proved by houdini. -/
theorem regular_basic (N : Nat) : ∀ s, (regular N).toSpec.Reachable s →
    (s.x.length = N ∧ s.y.length = N ∧ s.pc.length = N) ∧ (∀ i < N, 1 ≤ s.x[i]! ∧ s.x[i]! ≤ 3) ∧
    (∀ i < N, s.y[i]! ≤ 1) ∧ (∀ i < N, s.pc[i]! ≤ 3) ∧ (∀ i < N, 2 ≤ s.pc[i]! → s.x[i]! = 2) := by
  houdini [fun s => s.x.length = N ∧ s.y.length = N ∧ s.pc.length = N,
           fun s => ∀ i < N, 1 ≤ s.x[i]! ∧ s.x[i]! ≤ 3,
           fun s => ∀ i < N, s.y[i]! ≤ 1,
           fun s => ∀ i < N, s.pc[i]! ≤ 3,
           fun s => ∀ i < N, 2 ≤ s.pc[i]! → s.x[i]! = 2]
    unfolding [List.mem_filterMap, List.mem_flatMap, List.mem_range, get_set, List.mem_ite_nil_right, List.mem_map, List.mem_filter]

/-- The process before `i` in the ring is a process. -/
theorem pred_lt (N i : Nat) (h : i < N) : (i + N - 1) % N < N := Nat.mod_lt _ (by omega)

/-- Simple: some process is not done, or some `y` is 1. Proved with reachability itself as a
strengthening (the invariant is `Reachable s ∧ …`), so the step can use `simple_basic`. -/
theorem simple_done (N : Nat) (hN : 1 ≤ N) : ∀ s, (simple N).toSpec.Reachable s →
    (∃ i < N, s.pc[i]! ≠ 2) ∨ (∃ i < N, s.y[i]! = 1) := by
  have key := LeanFM.Inductive.invariant (simple N)
    (fun s => (simple N).toSpec.Reachable s ∧ ((∃ i < N, s.pc[i]! ≠ 2) ∨ (∃ i < N, s.y[i]! = 1)))
    (by
      intro s hs
      refine ⟨.init hs, Or.inl ⟨0, hN, ?_⟩⟩
      simp only [simple, List.mem_singleton] at hs; subst hs
      show (List.replicate N 0)[0]! ≠ 2
      rw [replicate_get0]; decide)
    (by
      intro a ha s ⟨hr, _⟩ t ht
      refine ⟨.step hr ⟨a, ha, ht⟩, ?_⟩
      obtain ⟨⟨hxl, hyl, hpl⟩, _, _, _, hA⟩ := simple_basic N s hr
      simp only [simple, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [List.mem_filterMap, List.mem_range] at ht
        obtain ⟨i, hi, h⟩ := ht
        split at h
        · cases h; left; exact ⟨i, hi, by simp [get_set _ _ _ _ (hpl ▸ hi)]⟩
        · cases h
      · simp only [List.mem_filterMap, List.mem_range] at ht
        obtain ⟨i, hi, h⟩ := ht
        split at h
        · next hpc =>
          cases h
          have hp := pred_lt N i hi
          by_cases h0 : s.pc[(i + N - 1) % N]! = 0
          · left
            refine ⟨(i + N - 1) % N, hp, ?_⟩
            have hne : i ≠ (i + N - 1) % N := fun he => by rw [← he] at h0; omega
            simp [get_set _ _ _ _ (hpl ▸ hi), hne, h0]
          · right
            refine ⟨i, hi, ?_⟩
            simp [get_set _ _ _ _ (hyl ▸ hi), hA _ hp h0]
        · cases h
      · simp only at ht
        split at ht
        · simp only [List.mem_singleton] at ht; subst ht; assumption
        · simp at ht)
  exact fun s hs => (key s hs).2

/-- SimpleRegular: some process is not done, or some `y` is 1. -/
theorem regular_done (N : Nat) (hN : 1 ≤ N) : ∀ s, (regular N).toSpec.Reachable s →
    (∃ i < N, s.pc[i]! ≠ 3) ∨ (∃ i < N, s.y[i]! = 1) := by
  have key := LeanFM.Inductive.invariant (regular N)
    (fun s => (regular N).toSpec.Reachable s ∧ ((∃ i < N, s.pc[i]! ≠ 3) ∨ (∃ i < N, s.y[i]! = 1)))
    (by
      intro s hs
      refine ⟨.init hs, Or.inl ⟨0, hN, ?_⟩⟩
      simp only [regular, List.mem_singleton] at hs; subst hs
      show (List.replicate N 0)[0]! ≠ 3
      rw [replicate_get0]; decide)
    (by
      intro a ha s ⟨hr, _⟩ t ht
      refine ⟨.step hr ⟨a, ha, ht⟩, ?_⟩
      obtain ⟨⟨hxl, hyl, hpl⟩, _, _, _, hA⟩ := regular_basic N s hr
      simp only [regular, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simp only [List.mem_filterMap, List.mem_range] at ht
        obtain ⟨i, hi, h⟩ := ht
        split at h
        · cases h; left; exact ⟨i, hi, by simp [get_set _ _ _ _ (hpl ▸ hi)]⟩
        · cases h
      · simp only [List.mem_filterMap, List.mem_range] at ht
        obtain ⟨i, hi, h⟩ := ht
        split at h
        · cases h; left; exact ⟨i, hi, by simp [get_set _ _ _ _ (hpl ▸ hi)]⟩
        · cases h
      · simp only [List.mem_flatMap, List.mem_range] at ht
        obtain ⟨i, hi, h⟩ := ht
        split at h
        · next hpc =>
          simp only [List.mem_map, List.mem_filter] at h
          obtain ⟨v, ⟨hv, hbit⟩, rfl⟩ := h
          have hp := pred_lt N i hi
          by_cases h2 : 2 ≤ s.pc[(i + N - 1) % N]!
          · right
            refine ⟨i, hi, ?_⟩
            rw [hA _ hp h2] at hbit
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · simp at hbit
            · simp [get_set _ _ _ _ (hyl ▸ hi)]
          · left
            refine ⟨(i + N - 1) % N, hp, ?_⟩
            have hne : i ≠ (i + N - 1) % N := fun he => by rw [← he] at h2; omega
            simp only [get_set _ _ _ _ (hpl ▸ hi), hne, ite_false]
            omega
        · simp at h
      · simp only at ht
        split at ht
        · simp only [List.mem_singleton] at ht; subst ht; assumption
        · simp at ht)
  exact fun s hs => (key s hs).2

/-- Simple.cfg's `PCorrect`, `TypeOK` and `Inv`, for every number of processes `N ≥ 1` (Simple.cfg has 5). -/
theorem simple_invariants (N : Nat) (hN : 1 ≤ N) : ∀ s, (simple N).toSpec.Reachable s →
    simplePCorrect N s = true ∧ simpleTypeOK N s = true ∧ simpleInv N s = true := by
  intro s hs
  obtain ⟨⟨hxl, hyl, hpl⟩, hx, hy, hp, hA⟩ := simple_basic N s hs
  have hB := simple_done N hN s hs
  have hty : simpleTypeOK N s = true := by
    simp only [simpleTypeOK, hxl, hyl, hpl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_true, true_and]
    exact ⟨⟨all_of_get _ (· ≤ 1) fun i _ => hx i, all_of_get _ (· ≤ 1) fun i hi => hy i (hyl ▸ hi)⟩,
      all_of_get _ (· ≤ 2) fun i hi => hp i (hpl ▸ hi)⟩
  refine ⟨?_, hty, ?_⟩
  · simp only [simplePCorrect, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.any_eq_true,
      List.mem_range, decide_eq_true_eq]
    rcases hB with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact Or.inl ⟨i, hi, by simpa using h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · simp only [simpleInv, hty, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases h0 : s.pc[i]! = 0
      · exact Or.inl h0
      · exact Or.inr (hA i hi h0)
    · rcases hB with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩

/-- SimpleRegular.cfg's `PCorrect`, `TypeOK` and `Inv`, for every `N ≥ 1` (SimpleRegular.cfg has 8). -/
theorem regular_invariants (N : Nat) (hN : 1 ≤ N) : ∀ s, (regular N).toSpec.Reachable s →
    regularPCorrect N s = true ∧ regularTypeOK N s = true ∧ regularInv N s = true := by
  intro s hs
  obtain ⟨⟨hxl, hyl, hpl⟩, hx, hy, hp, hA⟩ := regular_basic N s hs
  have hB := regular_done N hN s hs
  have hty : regularTypeOK N s = true := by
    simp only [regularTypeOK, hxl, hyl, hpl, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_true, true_and]
    exact ⟨⟨all_of_get _ (fun r => 1 ≤ r ∧ r ≤ 3) fun i hi => hx i (hxl ▸ hi),
      all_of_get _ (· ≤ 1) fun i hi => hy i (hyl ▸ hi)⟩, all_of_get _ (· ≤ 3) fun i hi => hp i (hpl ▸ hi)⟩
  refine ⟨?_, hty, ?_⟩
  · simp only [regularPCorrect, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.any_eq_true,
      List.mem_range, decide_eq_true_eq]
    rcases hB with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
    · exact Or.inl ⟨i, hi, by simpa using h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · simp only [regularInv, hty, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases h2 : s.pc[i]! < 2
      · exact Or.inl h2
      · exact Or.inr (hA i hi (by omega))
    · rcases hB with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr ⟨i, hi, h⟩

/-- info: 'TlaExamples.Proofs.TeachingConcurrency.simple_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms simple_invariants
/-- info: 'TlaExamples.Proofs.TeachingConcurrency.regular_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regular_invariants

end TlaExamples.Proofs.TeachingConcurrency
