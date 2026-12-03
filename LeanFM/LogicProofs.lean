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

/-- Exhausted search never proves, for a model built at most once and shared (ctlOutcomeIn, as
SessionTools.ctlMany uses it): whenever the shared thunk builds the task's model, a decided outcome
has passed every bound. -/
theorem exhausted_search_in (t : TaskModel) (built : Thunk (Option Model)) (f : Formula) (b : Bounds)
    (hb : built.get = buildModel t b) :
    (ctlOutcomeIn built f b).verdict ∈ ["proved", "disproved", "vacuous"] →
    unsupportedIn f = [] ∧ unobservableIn f = [] ∧
    ∃ m s empty never, buildModel t b = some m ∧ Closed m ∧ Model.satE m f b = .ok s ∧
      ctlOutcomeIn built f b = .checked m (Model.get s 0) empty never ∧
      (Model.get s 0 = true → unreached m f.leanConditions b = .ok empty) := by
  intro hv
  unfold ctlOutcomeIn at *
  by_cases hu : (unsupportedIn f).isEmpty = true
  · by_cases ho : (unobservableIn f).isEmpty = true
    · simp only [hu, ho, Bool.not_true, Bool.false_eq_true, ite_false] at hv ⊢
      refine ⟨List.isEmpty_iff.mp hu, List.isEmpty_iff.mp ho, ?_⟩
      rw [hb] at hv ⊢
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

/-- Required proof Exhausted search never proves: a decided outcome has passed every bound. -/
theorem exhausted_search_never_proves (t : TaskModel) (f : Formula) (b : Bounds) :
    (ctlOutcome t f b).verdict ∈ ["proved", "disproved", "vacuous"] →
    unsupportedIn f = [] ∧ unobservableIn f = [] ∧
    ∃ m s empty never, buildModel t b = some m ∧ Closed m ∧ Model.satE m f b = .ok s ∧
      ctlOutcome t f b = .checked m (Model.get s 0) empty never ∧
      (Model.get s 0 = true → unreached m f.leanConditions b = .ok empty) :=
  exhausted_search_in t (Thunk.mk fun _ => buildModel t b) f b rfl

/-- A formula with an unobservable atom (predicate, derived, field) is never decided, whatever model is
shared. -/
theorem hidden_atoms_unknown_in (built : Thunk (Option Model)) (f : Formula) (b : Bounds) (h : unobservableIn f ≠ []) :
    (ctlOutcomeIn built f b).verdict = "unsupported" ∨ (ctlOutcomeIn built f b).verdict = "unknown" := by
  unfold ctlOutcomeIn
  by_cases hu : (unsupportedIn f).isEmpty = true
  · have ho : (unobservableIn f).isEmpty = false := by
      cases e : (unobservableIn f).isEmpty
      · rfl
      · exact absurd (List.isEmpty_iff.mp e) h
    simp [hu, ho, CtlOutcome.verdict]
  · simp [hu, CtlOutcome.verdict]

/-- A formula with an unobservable atom (predicate, derived, field) is never decided. -/
theorem hidden_atoms_unknown (t : TaskModel) (f : Formula) (b : Bounds) (h : unobservableIn f ≠ []) :
    (ctlOutcome t f b).verdict = "unsupported" ∨ (ctlOutcome t f b).verdict = "unknown" :=
  hidden_atoms_unknown_in _ f b h

/-- classify_requirement never classes a predicate text observable. -/
theorem text_never_observable (cat : Catalog) (task : Option TaskModel) (text : String) :
    textClass cat task text ≠ "observable" := by
  unfold textClass; split <;> decide

/-- Required proof Hidden predicates never pass as observable, for classify_requirement. -/
theorem hidden_never_observable (cat : Catalog) (task : Option TaskModel) (text name : String) :
    atomClass cat task (.predicate text) ≠ "observable" ∧ atomClass cat task (.derived name) ≠ "observable" :=
  ⟨by simpa [atomClass] using text_never_observable cat task text, by simp [atomClass]⟩

/-- Both required proofs, as LeanFM's implementation list names them. -/
theorem bounds_honest :
    (∀ t f b, (ctlOutcome t f b).verdict ∈ ["proved", "disproved", "vacuous"] →
      unsupportedIn f = [] ∧ unobservableIn f = [] ∧
      ∃ m s empty never, buildModel t b = some m ∧ Closed m ∧ Model.satE m f b = .ok s ∧
        ctlOutcome t f b = .checked m (Model.get s 0) empty never ∧
        (Model.get s 0 = true → unreached m f.leanConditions b = .ok empty)) ∧
    (∀ t f b, unobservableIn f ≠ [] →
      (ctlOutcome t f b).verdict = "unsupported" ∨ (ctlOutcome t f b).verdict = "unknown") ∧
    (∀ cat task text name, atomClass cat task (.predicate text) ≠ "observable" ∧
      atomClass cat task (.derived name) ≠ "observable") :=
  ⟨exhausted_search_never_proves, hidden_atoms_unknown, hidden_never_observable⟩

/-! ## Generated models: check_protocol and check_reassembly -/

section Generated
open LeanFM.Session

/-- A protocol model that is not marked truncated holds every move of every one of its states: an
edge with the move's label to a state equal to the move's world. -/
theorem protocol_explore_closed (p : Attack.Protocol) (limit : Nat)
    (h : (p.explore limit).truncated = false) (i : Nat) (hi : i < (p.explore limit).states.size) :
    ∀ mv ∈ p.moves (p.explore limit).states[i], ∃ jl ∈ ((p.explore limit).outs[i]?.getD []),
      jl.2 = mv.label ∧ (p.explore limit).states[jl.1]? = some mv.next := by
  simp only [Attack.Protocol.explore, Bool.or_eq_false_iff, Bool.not_eq_false'] at h hi ⊢
  have hc := h.2
  simp only [Attack.Model.closedUnder, Array.all_eq_true_iff_forall_mem, Array.mem_range,
    List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  intro mv hmv
  have := hc i hi mv (by simpa [getElem!_pos, hi] using hmv)
  obtain ⟨jl, hjl, hl, hs⟩ := this
  exact ⟨jl, hjl, hl, hs⟩

/-- A reassembly model that is not marked truncated holds every segment's step from every one of
its states: the step stays in place or an edge reaches a state equal to its result. -/
theorem reassembly_explore_closed (c : Reassembly.Config) (limit : Nat)
    (h : (c.explore limit).truncated = false) (i : Nat) (hi : i < (c.explore limit).states.size) :
    ∀ seg ∈ c.segments, ∀ t claims, c.step (c.explore limit).states[i] seg = some (t, claims) →
      (c.explore limit).states[i]? = some t ∨
      ∃ j ∈ ((c.explore limit).outs[i]?.getD []), (c.explore limit).states[j]? = some t := by
  simp only [Reassembly.Config.explore, Bool.or_eq_false_iff, Bool.not_eq_false'] at h hi ⊢
  have hc := h.2
  simp only [Reassembly.Model.closedUnder, Array.all_eq_true_iff_forall_mem, Array.mem_range,
    List.all_eq_true] at hc
  intro seg hseg t claims hstep
  have := hc i hi seg hseg
  have e : (c.exploreRaw limit).states[i]! = (c.exploreRaw limit).states[i] := by simp [hi]
  rw [e, hstep] at this
  simp only [Reassembly.Model.outs] at this ⊢
  simpa [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] using this

/-- A generated model's verdict is decided only when its exploration was not cut. -/
theorem generated_decided {tr : Bool} {o : CtlOutcome}
    (h : generatedVerdict tr o ∈ ["proved", "disproved", "vacuous"]) :
    tr = false ∧ o.verdict ∈ ["proved", "disproved", "vacuous"] := by
  unfold generatedVerdict at h
  cases tr <;> simp_all

/-- A secret is kept or leaked only when check_ctl decided it over an uncut model. -/
theorem secret_decided {tr : Bool} {o : Except String CtlOutcome}
    (h : secretVerdict tr o = "kept" ∨ secretVerdict tr o = "leaked") :
    tr = false ∧ ∃ o', o = .ok o' ∧ (o'.verdict = "proved" ∨ o'.verdict = "disproved") := by
  unfold secretVerdict at h
  cases tr
  · cases o with
    | error e => simp at h
    | ok o' =>
      refine ⟨rfl, o', rfl, ?_⟩
      by_cases hp : o'.verdict = "proved"
      · exact .inl hp
      · by_cases hd : o'.verdict = "disproved"
        · exact .inr hd
        · simp [hp, hd] at h
  · simp at h

/-- Without a formula, proved means every secret was kept, and disproved that one leaked. -/
theorem secrets_decided (vs : List String) :
    (secretsVerdict vs = "proved" → ∀ v ∈ vs, v = "kept") ∧
    (secretsVerdict vs = "disproved" → "leaked" ∈ vs) := by
  unfold secretsVerdict
  constructor
  · intro h v hv
    split at h
    · simp at h
    · split at h
      · rename_i ha
        simpa using (List.all_eq_true.mp ha) v hv
      · simp at h
  · intro h
    split at h
    · rename_i hl
      simpa using hl
    · split at h <;> simp at h

/-- Required proof Exhausted search never proves, for check_protocol and check_reassembly: a decided
verdict over a generated model means the exploration was complete and check_ctl's own outcome
passed every bound (exhausted_search_never_proves). This one is check_ctl's outcome over a
generated model's draft, behind generatedVerdict. -/
theorem generated_ctl_decided (tr : Bool) (t : TaskModel) (f : Formula) (b : Bounds)
    (h : generatedVerdict tr (ctlOutcome t f b) ∈ ["proved", "disproved", "vacuous"]) :
    tr = false ∧ unsupportedIn f = [] ∧ unobservableIn f = [] ∧ ∃ m, buildModel t b = some m ∧ Closed m := by
  obtain ⟨htr, hv⟩ := generated_decided h
  obtain ⟨hu, ho, m, _, _, _, hm, hc, _⟩ := exhausted_search_never_proves t f b hv
  exact ⟨htr, hu, ho, m, hm, hc⟩

/-- Both explorations are complete when not cut, and every verdict over them is decided only then. -/
theorem generated_never_proves_past_bounds :
    type_of% @protocol_explore_closed ∧ type_of% @reassembly_explore_closed ∧
    type_of% @generated_ctl_decided ∧ type_of% @secret_decided ∧ type_of% @secrets_decided :=
  ⟨protocol_explore_closed, reassembly_explore_closed, generated_ctl_decided, secret_decided, secrets_decided⟩

end Generated

end LeanFM.LogicProofs

namespace LeanFM.LogicProofs

/-- Every logic tool's verdict passes its bounds: check_ctl and classify_requirement (bounds_honest),
check_protocol and check_reassembly (generated_never_proves_past_bounds). -/
theorem logic_bounds_honest : type_of% @bounds_honest ∧ type_of% @generated_never_proves_past_bounds ∧
    type_of% @exhausted_search_in ∧ type_of% @hidden_atoms_unknown_in :=
  ⟨bounds_honest, generated_never_proves_past_bounds, exhausted_search_in, hidden_atoms_unknown_in⟩

end LeanFM.LogicProofs
