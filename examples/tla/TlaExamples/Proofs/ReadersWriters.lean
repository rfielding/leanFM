import TlaExamples.ReadersWriters
import LeanFM.InductiveTactic

/-! # ReadersWriters: never a reader beside a writer, never two writers, for any number of actors

MC.cfg fixes NumActors = 3 (21,527 states). Both INVARIANTs, `TypeOK` and `Safety`, are proved here
for every number of actors `n`, in every reachable state of `spec n`.

No strengthening is needed: each conjunct is inductive on its own, because `ReadOrWrite`'s guard
says exactly what the safety property needs. A reader is admitted only when no writer is in
(`writers.any id` false), and a writer only when nobody is in at all, so after the step there are no
readers beside writers. `Stop` only clears a flag, which never adds a reader, a writer, or a pair.

`houdini` proves the type and "no readers beside writers" alone. "At most one writer", written as
TLA+'s `Cardinality(writers) <= 1` (the length of the list of set flags), it leaves open: that needs
two facts about lists houdini does not know, so they are lemmas here (`filter_set_false`: clearing a
flag never adds one; `filter_set_none`: setting one flag in a list with none set leaves one), and
that conjunct is proved by hand with `LeanFM.Inductive.invariant`. -/

namespace TlaExamples.Proofs.ReadersWriters
open LeanFM.Inductive TlaExamples.ReadersWriters

/-- Clearing a flag never adds a set one. -/
theorem filter_set_false (l : List Bool) (i : Nat) : ((l.set i false).filter id).length ≤ (l.filter id).length := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> cases x <;> simp [ih] <;> omega

/-- Setting one flag of a list with none set leaves at most one set. -/
theorem filter_set_none (l : List Bool) (i : Nat) (h : l.any id = false) : ((l.set i true).filter id).length ≤ 1 := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases x
    · cases i
      · simp_all [List.filter_eq_nil_iff]
      · simp_all
    · simp at h

/-- At most one writer, proved by hand: only `ReadOrWrite` (guarded by no writer) and `Stop` (clearing)
change `writers`. -/
theorem writers_le_one (n : Nat) : ∀ s, (spec n).toSpec.Reachable s → (s.writers.filter id).length ≤ 1 := by
  apply LeanFM.Inductive.invariant
  · simp [spec]
  · intro a ha s hs t ht
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [List.mem_filterMap] at ht
      obtain ⟨_, _, h⟩ := ht
      split at h <;> simp_all
      cases h; exact hs
    · simp only [List.mem_filterMap] at ht
      obtain ⟨_, _, h⟩ := ht
      split at h <;> simp_all
      cases h; exact hs
    · simp only at ht
      split at ht
      · simp at ht
      · split at ht
        · simp at ht
        · next hw =>
          split at ht
          · simp at ht; subst ht; exact hs
          · split at ht
            · simp at ht
            · simp at ht; subst ht; exact filter_set_none _ _ (by simpa using hw)
    · simp only [List.mem_filterMap] at ht
      obtain ⟨_, _, h⟩ := ht
      split at h
      · cases h; exact hs
      · split at h
        · cases h; exact Nat.le_trans (filter_set_false _ _) hs
        · cases h

#guard_msgs (drop info) in
/-- MC.cfg's `TypeOK` and `Safety` for every number of actors `n` (MC.cfg has n = 3). -/
theorem MC_invariants (n : Nat) : ∀ s, (spec n).toSpec.Reachable s → typeOK n s = true ∧ safety s = true := by
  intro s hs
  have h1 := writers_le_one n s hs
  have h2 : (s.readers.length = n ∧ s.writers.length = n) ∧ (∀ x ∈ s.waiting, x.2 < n) ∧
      ¬(s.readers.any id = true ∧ s.writers.any id = true) := by
    revert s
    houdini [fun s => s.readers.length = n ∧ s.writers.length = n,
             fun s => ∀ x ∈ s.waiting, x.2 < n,
             fun s => ¬(s.readers.any id = true ∧ s.writers.any id = true)]
      unfolding [List.mem_filterMap, List.mem_range]
  obtain ⟨⟨hr, hw⟩, hq, hx⟩ := h2
  simp only [typeOK, safety, hr, hw, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true', h1]
  refine ⟨⟨⟨trivial, trivial⟩, hq⟩, ?_, trivial⟩
  simpa using hx

/-- info: 'TlaExamples.Proofs.ReadersWriters.MC_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MC_invariants

end TlaExamples.Proofs.ReadersWriters
