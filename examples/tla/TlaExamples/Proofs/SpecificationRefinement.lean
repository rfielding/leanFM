import TlaExamples.SpecificationRefinement

/-! # Specification refinement: `good` refines `abstract`, `bad` does not

None of the three configs has an INVARIANT: what they check is the temporal PROPERTY `Refinement`
(`good.cfg` and `bad.cfg`), that every behavior of the two-thread implementation is a behavior of
`abstract`, where each thread increments the counter in one atomic step. So instead of invariants
this file proves that property's safety part with a refinement mapping (`LeanFM.Refinement.Mapping`),
the TLA+ way of proving `Impl => Abstract!Spec`:

* The mapping reads a thread at `inc` (it has read the counter but not written it) as still at
  `start` in `abstract`. Then `good`'s `StartToInc` is a stutter, and its `IncToDone` is
  `abstract`'s `Next` for the same thread.
* That needs one invariant of `good` (`GoodInv`): the lock holder is at `inc`, and the value it
  read (`tmp[t]`) is still the counter. So writing `tmp[t] + 1` is incrementing the counter.
* An invariant of `abstract` (the counter counts the threads done) then holds of `good` through the
  mapping (`good_counts`), with no proof about `good` itself.

`bad` has no lock, and TLC finds its `Refinement` broken: `bad_lost_update` is that run, written as
a proof that it is reachable: both threads read 0 and both finish with the counter at 1, a state
`abstract` never has. The threads are TLA+'s `1..2` as the model fixes them (indices 0 and 1).
-/

namespace TlaExamples.Proofs.SpecificationRefinement
open LeanFM.Inductive LeanFM.Refinement TlaExamples.SpecificationRefinement

/-- A thread about to increment has not yet incremented, as the abstract spec sees it. -/
def absPc : Pc → Pc
  | .inc => .start
  | p => p

/-- The refinement mapping: `good`'s state read as `abstract`'s. -/
def absGood (s : Good) : Abs := ⟨s.pc.map absPc, s.counter⟩

/-- The invariant the mapping needs: two threads, and the lock holder is at `inc` with the counter
it read still current. -/
structure GoodInv (s : Good) : Prop where
  shape : ∃ p0 p1 x0 x1, s.pc = [p0, p1] ∧ s.tmp = [x0, x1]
  lock : ∀ t, s.lock = t + 1 → s.pc[t]! = .inc ∧ s.tmp[t]! = s.counter

theorem good_init : ∀ s, goodSpec.toSpec.init s → GoodInv s := by
  intro s hs
  simp only [Search.toSpec, goodSpec, List.mem_singleton] at hs; subst hs
  exact ⟨⟨_, _, _, _, rfl, rfl⟩, fun t ht => by simp at ht⟩

theorem good_step : ∀ s t, GoodInv s → goodSpec.toSpec.next s t → GoodInv t := by
  rintro ⟨pc, counter, tmp, lock⟩ u ⟨⟨p0, p1, x0, x1, hpc, htmp⟩, hl⟩ ⟨a, ha, hu⟩
  simp only at hpc htmp hl; subst hpc htmp
  simp only [goodSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp only [List.mem_filterMap, threads, List.mem_cons, List.not_mem_nil,
    or_false] at hu <;> obtain ⟨t, rfl | rfl, hu⟩ := hu <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu <;> subst hu
  all_goals refine ⟨by simp [upd], fun t ht => ?_⟩
  · obtain rfl : t = 0 := by simp at ht; omega
    simp [upd]
  · obtain rfl : t = 1 := by simp at ht; omega
    simp [upd]
  all_goals simp at ht

theorem good_maps : ∀ s t, GoodInv s → goodSpec.toSpec.next s t →
    abstractSpec.toSpec.StepOrStay (absGood s) (absGood t) := by
  rintro ⟨pc, counter, tmp, lock⟩ u ⟨⟨p0, p1, x0, x1, hpc, htmp⟩, hl⟩ ⟨a, ha, hu⟩
  simp only at hpc htmp hl; subst hpc htmp
  simp only [goodSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp only [List.mem_filterMap, threads, List.mem_cons, List.not_mem_nil,
    or_false] at hu <;> obtain ⟨t, rfl | rfl, hu⟩ := hu <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu <;> subst hu
  all_goals rename_i hg; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hg
  · right; simp [absGood, upd, hg.1, absPc]
  · right; simp [absGood, upd, hg.1, absPc]
  · left
    have := (hl 0 hg.2).2; simp at this
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp [threads, absGood, upd, absPc, hg.1, this]
  · left
    have := (hl 1 hg.2).2; simp at this
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp [threads, absGood, upd, absPc, hg.1, this]

/-- `good` refines `abstract`: the mapping reads a thread at `inc` as not yet started. -/
def goodRefinesAbstract : Mapping goodSpec.toSpec abstractSpec.toSpec where
  abs := absGood
  inv := GoodInv
  initInv := good_init
  stepInv := good_step
  initMaps s hs := by
    simp only [Search.toSpec, goodSpec, List.mem_singleton] at hs; subst hs
    simp [Search.toSpec, abstractSpec, absGood, absPc]
  stepMaps := good_maps

/-- The safety part of `good.cfg`'s PROPERTY `Refinement`: every behavior of `good`, read through
the mapping, is a behavior of `abstract` (with stuttering). -/
theorem good_refinement : ∀ b, goodSpec.toSpec.Behavior b → abstractSpec.toSpec.Behavior (absGood ∘ b) :=
  fun _ hb => goodRefinesAbstract.refines hb

/-- How many threads are done. -/
def doneCount (pc : List Pc) : Nat := (pc.filter (· == .done)).length

/-- In `abstract`, the counter counts the threads done. -/
theorem abstract_counts : ∀ s, abstractSpec.toSpec.Reachable s →
    (∃ a b, s.pc = [a, b]) ∧ s.counter = doneCount s.pc := by
  apply invariant
  · intro s hs; simp only [abstractSpec, List.mem_singleton] at hs; subst hs; simp [doneCount]
  · intro a ha s ⟨⟨p0, p1, hpc⟩, hc⟩ u hu
    simp only [abstractSpec, List.mem_singleton] at ha; subst ha
    obtain ⟨pc, counter⟩ := s
    simp only at hpc hc; subst hpc
    simp only [List.mem_filterMap, threads, List.mem_cons, List.not_mem_nil, or_false] at hu
    obtain ⟨t, rfl | rfl, hu⟩ := hu <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu <;>
      subst hu <;> rename_i hg <;> cases p0 <;> cases p1 <;> simp_all [upd, doneCount]

/-- So does `good`, read through the mapping: the abstract invariant transferred. -/
theorem good_counts : ∀ s, goodSpec.toSpec.Reachable s → s.counter = doneCount (s.pc.map absPc) :=
  fun _ hs => (goodRefinesAbstract.invariant (P := fun a => a.counter = doneCount a.pc)
    (fun a ha => (abstract_counts a ha).2) hs)

/-- `bad.cfg`'s counterexample: without the lock both threads read 0, and both done leave the counter
at 1, which no state of `abstract` has; so `bad` does not refine `abstract` through this mapping. -/
theorem bad_lost_update : badSpec.toSpec.Reachable ⟨[.done, .done], 1, [0, 0]⟩ ∧
    doneCount [.done, .done] ≠ 1 := by
  refine ⟨?_, by decide⟩
  have h0 : badSpec.toSpec.Reachable ⟨[.start, .start], 0, [0, 0]⟩ := .init (by simp [Search.toSpec, badSpec])
  have h1 : badSpec.toSpec.Reachable ⟨[.inc, .start], 0, [0, 0]⟩ :=
    .step h0 ⟨_, List.mem_cons_self, by simp [threads, upd]⟩
  have h2 : badSpec.toSpec.Reachable ⟨[.inc, .inc], 0, [0, 0]⟩ :=
    .step h1 ⟨_, List.mem_cons_self, by simp [threads, upd]⟩
  have h3 : badSpec.toSpec.Reachable ⟨[.done, .inc], 1, [0, 0]⟩ :=
    .step h2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [threads, upd]⟩
  exact .step h3 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [threads, upd]⟩

/-- info: 'TlaExamples.Proofs.SpecificationRefinement.good_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms good_refinement
/-- info: 'TlaExamples.Proofs.SpecificationRefinement.good_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms good_counts
/-- info: 'TlaExamples.Proofs.SpecificationRefinement.bad_lost_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bad_lost_update

end TlaExamples.Proofs.SpecificationRefinement
