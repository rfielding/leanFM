import TlaExamples.LearnProofs

/-! # FindHighest: the loop finds the highest value, for every bound

`MCFindHighest.cfg` checks four INVARIANTs of the PlusCal loop that scans `f` keeping the highest value
seen in `h`: `TypeOK`, `InductiveInvariant` (every value before `i` is at most `h`), `DoneIndexValue`
(when done, `i = Len(f) + 1`) and `Correctness` (when done, every value is at most `h`). TLC checks
them for values in `0..4` and sequences of length at most 3; here they hold for every `maxNat` and
every length (the search without its CONSTRAINT reaches more states, so this covers the model).

The proof is by hand through `LeanFM.Inductive.invariant`, with the invariant as a structure (`Inv`),
since the step reads `f[i-1]!` and takes a `max`, which the default automation of `houdini` does not
see through. The insight is the TLA+ proof's own: `InductiveInvariant` is the loop invariant, and it
needs `TypeOK`'s range for `i` (so `f[i-1]` is a real element of `f`, hence at most `maxNat`) and
`DoneIndexValue` (so at `Done` the loop invariant covers all of `f`, which is `Correctness`). -/

namespace TlaExamples.Proofs.LearnProofs
open LeanFM.Inductive TlaExamples.LearnProofs

/-- Every value of every initial sequence is at most `maxNat`. -/
theorem seqsOf_le (maxNat : Nat) : ∀ n, ∀ f ∈ seqsOf maxNat n, ∀ v ∈ f, v ≤ maxNat := by
  intro n
  induction n with
  | zero => simp [seqsOf]
  | succ n ih =>
    simp only [seqsOf, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro f ⟨g, hg, w, hw, rfl⟩ v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact ih g hg v hv
    · omega

/-- The inductive invariant: TLA+'s `TypeOK` and `InductiveInvariant`, with `DoneIndexValue`. -/
structure Inv (maxNat : Nat) (s : St) : Prop where
  values : ∀ v ∈ s.f, v ≤ maxNat
  index : 1 ≤ s.i ∧ s.i ≤ s.f.length + 1
  high : -1 ≤ s.h ∧ s.h ≤ (maxNat : Int)
  seen : ∀ k, k + 1 < s.i → (s.f[k]! : Int) ≤ s.h
  done : s.pc = "Done" → s.i = s.f.length + 1

theorem inv_init (maxNat : Nat) : ∀ s ∈ (spec maxNat).init, Inv maxNat s := by
  simp only [spec, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro s ⟨n, -, f, hf, rfl⟩
  exact ⟨seqsOf_le maxNat n f hf, by simp, by simp, by intro k hk; simp at hk, by simp⟩

theorem inv_lb (maxNat : Nat) (s : St) (h : Inv maxNat s) (hi : s.i ≤ s.f.length) :
    Inv maxNat { s with h := max s.h (s.f[s.i - 1]! : Int), i := s.i + 1 } := by
  obtain ⟨hv, ⟨h1, h2⟩, ⟨h3, h4⟩, hk, hd⟩ := h
  have hlt : s.i - 1 < s.f.length := by omega
  have hget : s.f[s.i - 1]! = s.f[s.i - 1] := by simp [hlt]
  have hmem : s.f[s.i - 1] ∈ s.f := List.getElem_mem hlt
  have hle := hv _ hmem
  refine ⟨hv, ⟨by dsimp only; omega, by dsimp only; omega⟩, ⟨by dsimp only; omega, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [hget]; omega
  · intro k hk'
    dsimp only at hk' ⊢
    by_cases hks : k + 1 < s.i
    · have := hk k hks; omega
    · have : k = s.i - 1 := by omega
      subst this; omega
  · intro hp; exact absurd (hd hp) (by omega)

theorem inv_step (maxNat : Nat) :
    ∀ a ∈ (spec maxNat).actions, ∀ s, Inv maxNat s → ∀ t ∈ a.2 s, Inv maxNat t := by
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl) s h t ht
  · by_cases hp : s.pc ≠ "lb"
    · simp [hp] at ht
    · simp only [hp, ite_false] at ht
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht; exact inv_lb maxNat s h ‹_›
      · simp only [List.mem_singleton] at ht; subst ht
        exact ⟨h.values, h.index, h.high, h.seen, fun _ => by have := h.index; simp; omega⟩
  · dsimp only at ht
    split at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact h
    · simp at ht

/-- The four INVARIANTs of `MCFindHighest.cfg` (TypeOK, InductiveInvariant, DoneIndexValue,
Correctness) in every reachable state of `spec maxNat`, for every `maxNat`. -/
theorem MCFindHighest_invariants (maxNat : Nat) : ∀ s, (spec maxNat).toSpec.Reachable s →
    decide (s.f.all (· ≤ maxNat) ∧ 1 ≤ s.i ∧ s.i ≤ s.f.length + 1 ∧ -1 ≤ s.h ∧ s.h ≤ maxNat) = true ∧
    (List.range (s.i - 1)).all (fun k => decide ((s.f[k]! : Int) ≤ s.h)) = true ∧
    (s.pc ≠ "Done" || s.i == s.f.length + 1) = true ∧
    (s.pc ≠ "Done" || s.f.all fun v => decide ((v : Int) ≤ s.h)) = true := by
  intro s hs
  have h := invariant (spec maxNat) (Inv maxNat) (inv_init maxNat) (inv_step maxNat) s hs
  obtain ⟨hv, ⟨h1, h2⟩, ⟨h3, h4⟩, hk, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq, List.all_eq_true]
    exact ⟨fun v hv' => by simpa using hv v hv', h1, h2, h3, h4⟩
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro k hk'; exact hk k (by omega)
  · by_cases hp : s.pc = "Done" <;> simp [hp, hd]
  · by_cases hp : s.pc = "Done"
    · simp only [hp, ne_eq, not_true_eq_false, decide_false, Bool.false_or, List.all_eq_true,
        decide_eq_true_eq]
      intro v hv'
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hv'
      have := hk k (by have := hd hp; omega)
      simpa [hk'] using this
    · simp [hp]

/-- info: 'TlaExamples.Proofs.LearnProofs.MCFindHighest_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCFindHighest_invariants

end TlaExamples.Proofs.LearnProofs
