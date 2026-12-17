import TlaExamples.GlowingRaccoon
import LeanFM.InductiveTactic

/-! # glowingRaccoon: the PCR models' invariants proved

clean.cfg, stages.cfg and product.cfg fix `DNA = 5` and `PRIMER = 5`; the theorems are for those
values (the proofs do not depend on them: no step reads either constant).

* clean: `TypeOK` and `preservationInvariant`, the conservation of primer and DNA strands
  (`template + primer + 2 * (dna + hybrid)` is constant), are inductive as they stand: each step
  moves strands between the counted pools. `primerPositive` is `TRUE` in the transliteration.
* stages: `TypeOK` is inductive as it stands.
* product: `thirdCycleProduct` (no product before the third cycle) is not inductive alone: extending
  a tiny hybrid makes product. The strengthening follows the molecules back through the cycles:
  anything tiny (template, hybrid, short double or product) needs two cycles, anything short needs
  one, since each extension adds one cycle and makes the next-shorter kind. -/

namespace TlaExamples.Proofs.GlowingRaccoon
open LeanFM.Inductive TlaExamples.GlowingRaccoon

#guard_msgs (drop info) in
/-- clean.cfg: `TypeOK`, `primerPositive` and `preservationInvariant` in every reachable state. -/
theorem clean_invariants : ∀ s, (search false).toSpec.Reachable s →
    decide (s.tee ≤ 2) = true ∧ true = true ∧ preservationInvariant s = true := by
  houdini [fun s => s.tee ≤ 2, fun s => preservationInvariant s = true,
           fun s => s.template + s.primer + 2 * (s.dna + s.hybrid) = PRIMER + 2 * DNA]
    unfolding [preservationInvariant, PRIMER, DNA, List.mem_map, List.mem_range']

#guard_msgs (drop info) in
/-- stages.cfg: `TypeOK` in every reachable state. -/
theorem stages_invariants : ∀ s, (search true).toSpec.Reachable s →
    (decide (s.tee ≤ 2) && decide (s.stage ≤ 4)) = true := by
  houdini [fun s => s.tee ≤ 2 ∧ s.stage ≤ 4]
    unfolding [List.mem_map, List.mem_range']

#guard_msgs (drop info) in
set_option maxHeartbeats 0 in
/-- product.cfg: `TypeOK` and `thirdCycleProduct` in every reachable state. -/
theorem product_invariants : ∀ s, product.toSpec.Reachable s →
    (decide (s.tee ≤ 2) && decide (s.stage ≤ 4)) = true ∧
      (decide (s.cycle ≥ 3) || decide (s.product = 0)) = true := by
  houdini [fun s => s.tee ≤ 2 ∧ s.stage ≤ 4,
           fun s => 0 < s.product → 3 ≤ s.cycle,
           fun s => 0 < s.tinyHybrid → 2 ≤ s.cycle,
           fun s => 0 < s.tinyTemplate → 2 ≤ s.cycle,
           fun s => 0 < s.tinyShortDouble → 2 ≤ s.cycle,
           fun s => 0 < s.shortHybrid → 1 ≤ s.cycle,
           fun s => 0 < s.shortTemplate → 1 ≤ s.cycle,
           fun s => 0 < s.shortLongDouble → 1 ≤ s.cycle]
    unfolding [List.mem_map, List.mem_range', List.mem_flatMap, List.mem_filterMap, List.mem_range,
      List.mem_ite_nil_right, Option.ite_none_right_eq_some]

/-- info: 'TlaExamples.Proofs.GlowingRaccoon.clean_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean_invariants
/-- info: 'TlaExamples.Proofs.GlowingRaccoon.stages_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stages_invariants
/-- info: 'TlaExamples.Proofs.GlowingRaccoon.product_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms product_invariants

end TlaExamples.Proofs.GlowingRaccoon
