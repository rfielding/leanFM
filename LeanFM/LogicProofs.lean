import LeanFM.Logic

/-! # A cut search never proves, and a hidden atom is never observable, proved
(clause selfhost.mcp.logic.bounds-honest; required proofs Exhausted search never proves and Hidden
predicates never pass as observable; selfhost.requirements.proofs)

check_ctl decides its outcome in `ctlOutcome` and writes that outcome's verdict. An outcome of
proved, disproved or vacuous is reached only along one path: no unsupported and no unobservable
atom, a model built within its node bound and closed, the formula evaluated within the truth-set
bound, and, when it holds, the vacuity check decided within the bounds too. A formula with an
unobservable atom is never decided. classify_requirement never classes a predicate text or a derived
atom observable. -/

namespace LeanFM.LogicProofs
open LeanFM.Logic

/-- Every node has its successor list and every successor is a node of the model. -/
def Closed (m : Model) : Prop :=
  m.succ.size = m.nodes.size ∧ ∀ ns ∈ m.succ, ∀ j ∈ ns, j < m.nodes.size

theorem closedB_closed {m : Model} (h : m.closedB = true) : Closed m := by
  simp only [Model.closedB, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1, fun ns hns j hj => h.2 ns hns j hj⟩

/-- A model buildModel gives is closed: a construction that stopped short is refused. -/
theorem buildModel_closed {t : TaskModel} {b : Bounds} {m : Model} (h : buildModel t b = some m) :
    Closed m := by
  unfold buildModel at h
  cases hr : buildModelRaw t b with
  | none => simp [hr] at h
  | some m' =>
    simp only [hr, Option.filter] at h
    split at h
    · cases h; exact closedB_closed (by assumption)
    · cases h

/-- Required proof Exhausted search never proves: a decided outcome has passed every bound. -/
theorem exhausted_search_never_proves (t : TaskModel) (f : Formula) (b : Bounds) :
    (ctlOutcome t f b).verdict ∈ ["proved", "disproved", "vacuous"] →
    unsupportedIn f = [] ∧ unobservableIn f = [] ∧
    ∃ m s empty never, buildModel t b = some m ∧ Closed m ∧ Model.satE m f b = .ok s ∧
      ctlOutcome t f b = .checked m (Model.get s 0) empty never ∧
      (Model.get s 0 = true → unreached m f.leanConditions b = .ok empty) := by
  intro hv
  unfold ctlOutcome at *
  by_cases hu : (unsupportedIn f).isEmpty = true
  · by_cases ho : (unobservableIn f).isEmpty = true
    · simp only [hu, ho, Bool.not_true, Bool.false_eq_true, ite_false] at hv ⊢
      refine ⟨List.isEmpty_iff.mp hu, List.isEmpty_iff.mp ho, ?_⟩
      cases hm : buildModel t b with
      | none => simp [hm, CtlOutcome.verdict] at hv
      | some m =>
        simp only [hm] at hv ⊢
        cases hs : Model.satE m f b with
        | error e => simp [hs, CtlOutcome.verdict] at hv
        | ok s =>
          simp only [hs] at hv ⊢
          cases hh : Model.get s 0
          · simp only [hh, Bool.false_eq_true, ite_false] at hv ⊢
            exact ⟨m, s, [], _, rfl, buildModel_closed hm, hs, by rw [hh], by simp [hh]⟩
          · simp only [hh, ite_true] at hv ⊢
            cases he : unreached m f.leanConditions b with
            | error e => simp [he, CtlOutcome.verdict] at hv
            | ok empty =>
              exact ⟨m, s, empty, _, rfl, buildModel_closed hm, hs, by rw [hh], fun _ => he⟩
    · simp [hu, ho, CtlOutcome.verdict] at hv
  · simp [hu, CtlOutcome.verdict] at hv

/-- A formula with an unobservable atom (predicate, derived, field) is never decided. -/
theorem hidden_atoms_unknown (t : TaskModel) (f : Formula) (b : Bounds) (h : unobservableIn f ≠ []) :
    (ctlOutcome t f b).verdict = "unsupported" ∨ (ctlOutcome t f b).verdict = "unknown" := by
  unfold ctlOutcome
  by_cases hu : (unsupportedIn f).isEmpty = true
  · have ho : (unobservableIn f).isEmpty = false := by
      cases e : (unobservableIn f).isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.mp e) h
    simp [hu, ho, CtlOutcome.verdict]
  · simp [hu, CtlOutcome.verdict]

/-- classify_requirement never classes a predicate text observable. -/
theorem text_never_observable (task : Option TaskModel) (text : String) :
    textClass task text ≠ "observable" := by
  unfold textClass; split <;> decide

/-- Required proof Hidden predicates never pass as observable, for classify_requirement. -/
theorem hidden_never_observable (task : Option TaskModel) (text name : String) :
    atomClass task (.predicate text) ≠ "observable" ∧ atomClass task (.derived name) ≠ "observable" :=
  ⟨by simpa [atomClass] using text_never_observable task text, by simp [atomClass]⟩

/-- Both required proofs, as LeanFM's implementation list names them. -/
theorem bounds_honest :
    (∀ t f b, (ctlOutcome t f b).verdict ∈ ["proved", "disproved", "vacuous"] →
      unsupportedIn f = [] ∧ unobservableIn f = [] ∧
      ∃ m s empty never, buildModel t b = some m ∧ Closed m ∧ Model.satE m f b = .ok s ∧
        ctlOutcome t f b = .checked m (Model.get s 0) empty never ∧
        (Model.get s 0 = true → unreached m f.leanConditions b = .ok empty)) ∧
    (∀ t f b, unobservableIn f ≠ [] →
      (ctlOutcome t f b).verdict = "unsupported" ∨ (ctlOutcome t f b).verdict = "unknown") ∧
    (∀ task text name, atomClass task (.predicate text) ≠ "observable" ∧
      atomClass task (.derived name) ≠ "observable") :=
  ⟨exhausted_search_never_proves, hidden_atoms_unknown, hidden_never_observable⟩

end LeanFM.LogicProofs
