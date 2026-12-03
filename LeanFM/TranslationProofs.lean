import LeanFM.RequirementCtl
import LeanFM.Ears
import LeanFM.KiroView

/-! # Two of the translation's "never"s, proved (clauses selfhost.requirements.conjectures and
selfhost.requirements.ears.shapes)

Proof evidence meets a requirement only when its theorem exists, is free of sorry and rests on Lean's
standard axioms alone, so a theorem proved from a project's own axiom, a conjecture, is never reported
as proved. And a response that forbids its message is always read as a guarantee that the message never
follows, whatever else the response says, so a prohibition is never read as a feature that requires
it. -/

namespace LeanFM.TranslationProofs
open LeanFM LeanFM.RequirementCtl

/-- Proof evidence meets its requirement only when the theorem exists, is free of sorry, and every
axiom it rests on is one of Lean's standard three. -/
theorem proof_met_only_standard (name : String) (e f : Bool) (ax : List String) :
    (proofCheckedOf name e f ax).met = true → e = true ∧ f = true ∧ ∀ a ∈ ax, a ∈ standardAxioms := by
  intro h
  unfold proofCheckedOf at h
  cases e <;> cases f <;> simp [failed] at h
  refine ⟨rfl, rfl, ?_⟩
  split at h
  · contradiction
  · rename_i hown
    intro a ha
    have hnil : List.filter (fun x => !standardAxioms.contains x) ax = [] := by
      simpa [List.isEmpty_iff] using hown
    have := List.filter_eq_nil_iff.mp hnil a ha
    simpa using this

/-- So a requirement answered by proof evidence stands proved only from the standard axioms: a
conjecture stated as a Lean axiom never makes it proved. -/
theorem conjecture_never_proved (name : String) (e f : Bool) (ax : List String) (req : Checked) :
    status req (some (proofCheckedOf name e f ax)) = "proved" → ∀ a ∈ ax, a ∈ standardAxioms := by
  intro h
  unfold status at h
  by_cases hm : (proofCheckedOf name e f ax).met = true
  · exact (proof_met_only_standard name e f ax hm).2.2
  · simp only [Option.map_some, Option.getD_some, hm] at h
    repeat' (split at h)
    all_goals (first | exact absurd h (by decide) | simp_all)

/-- A response that forbids one of its messages is read as the guarantee that it never follows, with
weak implication, whatever the response's other words say. -/
theorem prohibition_is_guarantee (t : String) (ms : List String) (resp : String) (ifPattern : Bool) :
    Ears.shapeFormula t ms true resp ifPattern =
      (s!"(weaklyImplies (on {t}) (never {Ears.anyOn ms}))", "never") := by
  simp [Ears.shapeFormula]

/-- A response that says MAY, and neither SHALL nor MUST, and forbids nothing, is read as a possibility,
(possibly ...), never as an obligation. -/
theorem may_is_possibility (t : String) (ms : List String) (resp : String) (ifPattern : Bool)
    (hmay : Ears.saysWord resp "MAY" = true) (hshall : Ears.saysWord resp "SHALL" = false)
    (hmust : Ears.saysWord resp "MUST" = false) :
    (Ears.shapeFormula t ms false resp ifPattern).2 = "may" ∨ (Ears.shapeFormula t ms false resp ifPattern).2 = "mayNext" := by
  unfold Ears.shapeFormula
  simp only [hmay, hshall, hmust, Bool.not_false, Bool.and_true, Bool.true_or, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp

/-- A requirement disproved over its protocol is failing whatever evidence answers it: no conjecture,
run or proof hides it. -/
theorem failing_wins (req : Checked) (ev : Option Checked) (h : req.failing = true) :
    status req ev = "failing" := by
  unfold status
  simp [h]

/-- A deadline survives only on a response that must come: a translation read without one (as the
readers give it) carries a deadline afterwards only when its shape is a liveness shape. -/
theorem deadline_only_on_liveness (d : String) (tr : Ears.Translation) (h0 : tr.deadline = "")
    (h : (Ears.withDeadline (some d) tr).deadline ≠ "") :
    tr.shape ∈ ["eventually", "beforeEnd", "inevitably", "fromStart"] := by
  simp only [Ears.withDeadline] at h
  by_cases hn : tr.formula.isNone = true
  · simp [hn, h0] at h
  · by_cases hc : ["eventually", "beforeEnd", "inevitably", "fromStart"].contains tr.shape = true
    · simpa using hc
    · have hc' : ¬(tr.shape = "eventually" ∨ tr.shape = "beforeEnd" ∨ tr.shape = "inevitably" ∨ tr.shape = "fromStart") := by
        simpa using hc
      simp [hn] at h
      simp only [hc', ↓reduceIte] at h
      exact absurd h0 h

/-- A requirement with a deadline is never proved by CTL alone: a proof of its response leaves it sorry. -/
theorem deadline_never_proved_by_ctl (d f : String) (o : String × String × List String) (hd : d ≠ "") :
    (KiroView.withDeadlineVerdict d f o).1 ≠ "proved" := by
  unfold KiroView.withDeadlineVerdict
  split
  · simp
  · rename_i hn
    intro hp
    apply hn
    simp [hd, hp]

/-- A response that names several messages and says and asks for all of them, which one formula of
these shapes does not say: it is never read as one of them, or as their or. -/
theorem and_is_not_or (messages : List String) (t : String) (ms : List String)
    (h : Ears.responsesIn messages t = .ok ms) (h2 : 2 ≤ ms.length) : Ears.saysWord t "AND" = false := by
  unfold Ears.responsesIn at h
  split at h
  · simp at h
  · simp at h; subst h; simp at h2
  · split at h
    · rename_i hw; simp at hw; exact hw.2
    · simp at h

/-- A claim whose evidence is conjectured stands conjectured, never proved or tested, unless it fails. -/
theorem conjectured_stays_conjectured (c : Checked) (hv : c.verdict = "conjectured") (hf : c.failing = false) :
    c.standing = "conjectured" := by
  unfold Checked.standing
  simp [hv, hf]

/-- Both, as LeanFM's implementation list names them. -/
theorem translation_honest :
    (∀ name e f ax req, status req (some (proofCheckedOf name e f ax)) = "proved" → ∀ a ∈ ax, a ∈ standardAxioms) ∧
    (∀ t ms resp ifPattern, Ears.shapeFormula t ms true resp ifPattern =
      (s!"(weaklyImplies (on {t}) (never {Ears.anyOn ms}))", "never")) :=
  ⟨conjecture_never_proved, prohibition_is_guarantee⟩

end LeanFM.TranslationProofs
