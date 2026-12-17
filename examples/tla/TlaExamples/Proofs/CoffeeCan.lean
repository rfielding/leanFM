import TlaExamples.CoffeeCan
import LeanFM.InductiveTactic

/-! # CoffeeCan: the type invariant proved for every can size

`TypeInvariant` (at most `MaxBeanCount` beans of each colour) holds in every reachable state of
`spec maxBeans`, for every `maxBeans`. CoffeeCan100Beans.cfg and CoffeeCan1000Beans.cfg check it
for 100 and 1000 beans (5150 and 501500 states); CoffeeCan3000Beans.cfg is too large for the search
here, and is covered by the same theorem.

`TypeInvariant` alone is not inductive: from 0 black and `maxBeans` white beans nothing breaks it,
but a bound on each colour says nothing about turning two whites into one black when the blacks
are already at `maxBeans`. The strengthening is Gries's own insight: every pick removes at least one
bean, so the total `black + white` never grows past its initial bound `maxBeans`, and each colour
is bounded by the total. -/

namespace TlaExamples.Proofs.CoffeeCan
open LeanFM.Inductive TlaExamples.CoffeeCan

#guard_msgs (drop info) in
/-- CoffeeCan100Beans.cfg, CoffeeCan1000Beans.cfg (and CoffeeCan3000Beans.cfg), for every
`maxBeans`: `TypeInvariant` in every reachable state. -/
theorem CoffeeCan_invariants (maxBeans : Nat) :
    ∀ c, (spec maxBeans).toSpec.Reachable c → typeInvariant maxBeans c = true := by
  houdini [fun c => typeInvariant maxBeans c = true, fun c => c.black + c.white ≤ maxBeans]
    unfolding [typeInvariant, beanCount, List.mem_flatMap, List.mem_filterMap, List.mem_range]

/-- info: 'TlaExamples.Proofs.CoffeeCan.CoffeeCan_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CoffeeCan_invariants

end TlaExamples.Proofs.CoffeeCan
