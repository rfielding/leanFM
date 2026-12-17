import TlaExamples.CigaretteSmokers

/-! # CigaretteSmokers: TypeOK and AtMostOne, proved

What is proved: in every reachable state of `CigaretteSmokers.spec`, the model's two INVARIANTs hold,
TypeOK (three smokers, the dealer's offer one of the three ingredients or none) and AtMostOne (at most
one smoker smokes). This covers the TLC config CigaretteSmokers.cfg, whose constants (three ingredients,
every pair offered) the transliteration fixes, so the theorem is for the config's constants.

The strengthening: AtMostOne alone is not inductive, since `stopSmoking` only ever clears the one smoker
it finds, and from a state with two smokers nothing would forbid a third. What is inductive is the
exact shape of the protocol's two phases: either nobody smokes and an offer is on the table, or the
table is empty and exactly one smoker smokes (`shape`). Each action swaps one phase for the other. Both
INVARIANTs are then read off the six possible states. -/

namespace TlaExamples.Proofs.CigaretteSmokers
open LeanFM.Inductive TlaExamples.CigaretteSmokers

/-- The two phases: an offer and no smoker, or no offer and exactly one smoker. -/
def shape (s : St) : Prop :=
  (s.smoking = [false, false, false] ∧ (s.dealer = some 0 ∨ s.dealer = some 1 ∨ s.dealer = some 2)) ∨
  (s.dealer = none ∧
    (s.smoking = [true, false, false] ∨ s.smoking = [false, true, false] ∨ s.smoking = [false, false, true]))

/-- `shape` holds initially and each action keeps it. -/
theorem shape_inv : ∀ s, spec.toSpec.Reachable s → shape s := by
  apply invariant
  · simp [spec, ingredients, shape]
  · simp only [spec, ingredients, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · -- startSmoking: an offer becomes its smoker
      intro s h t ht
      rcases s with ⟨sm, d⟩
      rcases h with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h | h⟩ <;> subst h <;> simp_all [shape]
    · -- stopSmoking: the one smoker stops and a new offer is made
      intro s h t ht
      rcases s with ⟨sm, d⟩
      rcases h with ⟨rfl, h | h | h⟩ | ⟨rfl, h | h | h⟩ <;> subst h <;> simp_all [shape] <;> grind

/-- TypeOK, as the model states it. -/
def typeOK (s : St) : Bool := s.smoking.length == 3 && (s.dealer.all ingredients.contains)
/-- AtMostOne, as the model states it. -/
def atMostOne (s : St) : Bool := (s.smoking.filter id).length ≤ 1

/-- CigaretteSmokers.cfg: TypeOK and AtMostOne in every reachable state (the config's constants). -/
theorem CigaretteSmokers_invariants : ∀ s, spec.toSpec.Reachable s → typeOK s = true ∧ atMostOne s = true := by
  intro s hs
  rcases s with ⟨sm, d⟩
  rcases shape_inv _ hs with ⟨h1, h | h | h⟩ | ⟨h1, h | h | h⟩ <;>
    simp only at h h1 <;> subst h h1 <;> decide

/--
info: 'TlaExamples.Proofs.CigaretteSmokers.CigaretteSmokers_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms CigaretteSmokers_invariants

end TlaExamples.Proofs.CigaretteSmokers
