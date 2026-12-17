import TlaExamples.GameOfLife

/-! # GameOfLife: the type invariant proved for every grid size

`TypeOK` (the grid holds `N * N` cells) holds in every reachable state of `spec N`, for every `N`;
GameOfLife.cfg checks `N = 4` by listing all 65536 grids, the proof covers every size at once.

No strengthening is needed, only two facts about the transliteration: every initial grid
(`grids (N * N)`) has `N * N` cells, by induction on how `grids` builds them, and `step` maps over
`List.range (N * N)`, so it yields `N * N` cells whatever it is given. -/

namespace TlaExamples.Proofs.GameOfLife
open LeanFM.Inductive TlaExamples.GameOfLife

/-- Every grid `grids n` lists has `n` cells. -/
theorem length_of_mem_grids : ∀ n g, g ∈ grids n → g.length = n
  | 0, g, h => by simp [grids] at h; simp [h]
  | n + 1, g, h => by
    simp only [grids, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨g', hg', h⟩ := h
    have := length_of_mem_grids n g' hg'
    rcases h with rfl | rfl <;> simp [this]

/-- One step of the game has `N * N` cells. -/
theorem length_step (N : Nat) (g : St) : (step N g).length = N * N := by
  simp [step]

/-- GameOfLife.cfg (`N = 4`), for every `N`: `TypeOK` in every reachable state. -/
theorem GameOfLife_invariants (N : Nat) :
    ∀ g, (spec N).toSpec.Reachable g → decide (g.length = N * N) = true := by
  have := invariant (spec N) (fun g => g.length = N * N)
    (fun g h => length_of_mem_grids _ g h)
    (by
      intro a ha g _ t ht
      simp only [spec, List.mem_singleton] at ha
      subst ha
      simp only [List.mem_singleton] at ht
      subst ht
      exact length_step N g)
  intro g h
  simpa using this g h

/-- info: 'TlaExamples.Proofs.GameOfLife.GameOfLife_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GameOfLife_invariants

end TlaExamples.Proofs.GameOfLife
