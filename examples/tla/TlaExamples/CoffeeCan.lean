import TlaExamples.Model

/-! Transliterated from specifications/CoffeeCan of github.com/tlaplus/Examples (MIT licence):
CoffeeCan.tla, Gries's coffee can of black and white beans, for a given MaxBeanCount. -/

namespace TlaExamples.CoffeeCan
open LeanFM.Inductive

structure St where
  black : Nat
  white : Nat

def beanCount (c : St) : Nat := c.black + c.white

def spec (maxBeans : Nat) : Search St where
  init := (List.range (maxBeans + 1)).flatMap fun b =>
    (List.range (maxBeans + 1)).filterMap fun w =>
      if 1 ≤ b + w ∧ b + w ≤ maxBeans then some ⟨b, w⟩ else none
  actions :=
    [("PickSameColorWhite", fun c =>
        if beanCount c > 1 ∧ c.white ≥ 2 then [⟨c.black + 1, c.white - 2⟩] else []),
     ("PickSameColorBlack", fun c =>
        if beanCount c > 1 ∧ c.black ≥ 2 then [⟨c.black - 1, c.white⟩] else []),
     ("PickDifferentColor", fun c =>
        if beanCount c > 1 ∧ c.black ≥ 1 ∧ c.white ≥ 1 then [⟨c.black - 1, c.white⟩] else []),
     ("Termination", fun c => if beanCount c = 1 then [c] else [])]
  key := fun c => s!"{c.black},{c.white}"

def typeInvariant (maxBeans : Nat) (c : St) : Bool := c.black ≤ maxBeans && c.white ≤ maxBeans

def model (cfg : String) (maxBeans : Nat) (n : Nat) : Model :=
  Model.ofSearch "CoffeeCan" "CoffeeCan.tla" cfg (spec maxBeans)
    [("TypeInvariant", typeInvariant maxBeans)] (manifest := some n)
    (note := "PROPERTY EventuallyTerminates, MonotonicDecrease, LoopInvariant and TerminationHypothesis (temporal) are not checked")

def models : List Model :=
  [model "CoffeeCan100Beans.cfg" 100 5150,
   model "CoffeeCan1000Beans.cfg" 1000 501500]

end TlaExamples.CoffeeCan

-- not included: CoffeeCan3000Beans.cfg: 4501500 states (every can of 1..3000 beans is initial), over the size an interpreted explore runs here
