import TlaExamples.Model

/-! Transliterated from specifications/glowingRaccoon of github.com/tlaplus/Examples (MIT licence):
clean.tla, stages.tla and product.tla (the PCR models), each with DNA = 5 and PRIMER = 5.
Temperatures are 0 (Warm), 1 (Hot), 2 (TooHot); stages 0 (init), 1 (ready), 2 (annealed),
3 (extended), 4 (denatured). -/

namespace TlaExamples.GlowingRaccoon
open LeanFM.Inductive

def DNA := 5
def PRIMER := 5

/-! ### clean.tla and stages.tla (stages adds `stage` and `cycle`; clean keeps them at 0) -/

structure St where
  tee : Nat
  primer : Nat
  dna : Nat
  template : Nat
  hybrid : Nat
  stage : Nat := 0
  cycle : Nat := 0

/-- `staged` adds stages.tla's guards on `stage` and its updates of `stage` and `cycle`. -/
def search (staged : Bool) : Search St where
  init := [{ tee := 1, primer := PRIMER, dna := DNA, template := 0, hybrid := 0 }]
  actions :=
    [("heat", fun s => if s.tee = 1 ∧ (!staged || s.stage = 0 || s.stage = 3) then
        [{ s with tee := 2, primer := s.primer + s.hybrid, dna := 0,
                  template := s.template + s.hybrid + 2 * s.dna, hybrid := 0,
                  stage := if staged then 4 else 0 }] else []),
     ("cool", fun s => if s.tee = 2 ∧ (!staged || s.stage = 4) then
        [{ s with tee := 1, stage := if staged then 1 else 0 }] else []),
     ("anneal", fun s => if s.tee = 1 ∧ (!staged || s.stage = 1) then
        (List.range' 1 (min s.primer s.template)).map fun k =>
          { s with tee := 0, primer := s.primer - k, template := s.template - k,
                   hybrid := s.hybrid + k, stage := if staged then 2 else 0 } else []),
     ("extend", fun s => if s.tee = 0 ∧ (!staged || s.stage = 2) then
        [{ s with tee := 1, dna := s.dna + s.hybrid, hybrid := 0,
                  stage := if staged then 3 else 0, cycle := if staged then s.cycle + 1 else 0 }]
        else [])]
  key := fun s => s!"{s.tee},{s.primer},{s.dna},{s.template},{s.hybrid},{s.stage},{s.cycle}"

def preservationInvariant (s : St) : Bool :=
  s.template + s.primer + 2 * (s.dna + s.hybrid) = PRIMER + 2 * DNA

/-! ### product.tla -/

structure P where
  tee : Nat
  stage : Nat
  cycle : Nat
  primer : Nat
  longTemplate : Nat
  shortTemplate : Nat
  tinyTemplate : Nat
  longHybrid : Nat
  shortHybrid : Nat
  tinyHybrid : Nat
  longLongDouble : Nat
  shortLongDouble : Nat
  tinyShortDouble : Nat
  product : Nat

def product : Search P where
  init := [⟨1, 0, 0, PRIMER, 0, 0, 0, 0, 0, 0, DNA, 0, 0, 0⟩]
  actions :=
    [("heat", fun s => if s.tee = 1 ∧ (s.stage = 0 ∨ s.stage = 3) then
        [{ s with tee := 2, primer := s.primer + s.longHybrid + s.shortHybrid + s.tinyHybrid,
                  longLongDouble := 0, shortLongDouble := 0, tinyShortDouble := 0, product := 0,
                  longHybrid := 0, shortHybrid := 0, tinyHybrid := 0,
                  longTemplate := s.longTemplate + s.longHybrid + s.shortLongDouble + 2 * s.longLongDouble,
                  shortTemplate := s.shortTemplate + s.shortHybrid + s.shortLongDouble + s.tinyShortDouble,
                  tinyTemplate := s.tinyTemplate + s.tinyHybrid + s.tinyShortDouble + 2 * s.product,
                  stage := 4 }] else []),
     ("cool", fun s => if s.tee = 2 ∧ s.stage = 4 then [{ s with tee := 1, stage := 1 }] else []),
     ("anneal", fun s => if s.tee = 1 ∧ s.stage = 1 then
        (List.range' 1 (min s.primer (s.longTemplate + s.shortTemplate + s.tinyTemplate))).flatMap fun k =>
          (List.range (s.longTemplate + 1)).flatMap fun a => (List.range (s.shortTemplate + 1)).flatMap fun b =>
            (List.range (s.tinyTemplate + 1)).filterMap fun c =>
              if a + b + c = k then
                some { s with
                  tee := 0, primer := s.primer - k,
                  longTemplate := s.longTemplate - a, longHybrid := s.longHybrid + a,
                  shortTemplate := s.shortTemplate - b, shortHybrid := s.shortHybrid + b,
                  tinyTemplate := s.tinyTemplate - c, tinyHybrid := s.tinyHybrid + c, stage := 2 }
              else none
        else []),
     ("extend", fun s => if s.tee = 0 ∧ s.stage = 2 then
        [{ s with tee := 1, shortLongDouble := s.shortLongDouble + s.longHybrid,
                  tinyShortDouble := s.tinyShortDouble + s.shortHybrid, product := s.product + s.tinyHybrid,
                  longHybrid := 0, shortHybrid := 0, tinyHybrid := 0, stage := 3, cycle := s.cycle + 1 }]
        else [])]
  key := fun s => s!"{s.tee},{s.stage},{s.cycle},{s.primer},{s.longTemplate},{s.shortTemplate},\
{s.tinyTemplate},{s.longHybrid},{s.shortHybrid},{s.tinyHybrid},{s.longLongDouble},{s.shortLongDouble},\
{s.tinyShortDouble},{s.product}"

def models : List Model :=
  [Model.ofSearch "glowingRaccoon" "clean.tla" "clean.cfg" (search false)
    [("TypeOK", fun s => s.tee ≤ 2), ("primerPositive", fun _ => true),
     ("preservationInvariant", preservationInvariant)] (manifest := some 63)
    (note := "PROPERTY preservationProperty is not checked."),
   Model.ofSearch "glowingRaccoon" "product.tla" "product.cfg" product
    [("TypeOK", fun s => s.tee ≤ 2 && s.stage ≤ 4), ("thirdCycleProduct", fun s => s.cycle ≥ 3 || s.product = 0)]
    (deadlock := false) (manifest := some 305)
    (note := "PROPERTIES stagesSpec and primerDepleted are not checked."),
   Model.ofSearch "glowingRaccoon" "stages.tla" "stages.cfg" (search true)
    [("TypeOK", fun s => s.tee ≤ 2 && s.stage ≤ 4)] (deadlock := false) (manifest := some 83)
    (note := "PROPERTIES cleanSpec and primerDepleted are not checked.")]

end TlaExamples.GlowingRaccoon
-- not included: APclean.cfg, APstages.cfg: symbolic (Apalache) models
