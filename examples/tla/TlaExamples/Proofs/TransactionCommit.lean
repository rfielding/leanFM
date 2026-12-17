import TlaExamples.TransactionCommit
import LeanFM.InductiveTactic

/-! # Transaction commit: consistency for every number of resource managers

Three specifications, each proved for every number `n` of resource managers (TLC's configs have 3):

* `TCommit.cfg`: `TCTypeOK` and `TCConsistent` (no RM aborted while another committed). Consistency
  is inductive as it stands: an RM commits only when all are prepared or committed (so none is
  aborted), and aborts only when none is committed.
* `TwoPhase.cfg`: `TPTypeOK`, inductive as it stands.
* `2PCwithBTM.cfg`: `TypeOK` and `Consistency` of two-phase commit with a backup TM that takes over
  when the TM fails (for either value of `RMMAYFAIL` and `TMMAYFAIL`). Consistency is not inductive
  alone. The strengthening says what each decision implies: once commit is decided (`CommitD`: the
  TM is at `TC`/`F1`, the TM state is `commit`, the backup is at `BTC`, or an RM committed) no RM is
  aborted or working; once abort is decided (`AbortD`) no RM is committed; the two are never
  decided together. It needs where the TM and the backup can be: the TM state is `init` until the
  TM decides, `hidden` only after it is done, and the backup acts only when it is `hidden`. The key
  case is the backup deciding abort after the TM decided commit and failed: it may, because an RM
  failed, but only while no RM has committed, and with the TM state hidden no RM can commit.

The RM step (`RS`) is proved by hand (`btm_inv_rm`: one RM moves to a new state, and what its guard
gives); the TM and backup steps change only control state, and `grind` closes them. -/

namespace TlaExamples.Proofs.TransactionCommit
open LeanFM.Inductive TlaExamples.TransactionCommit

/-- A value of `l.set r v` is a value of `l` or `v`. -/
theorem mem_set' {α} {l : List α} {r : Nat} {v x : α} (h : x ∈ l.set r v) : x ∈ l ∨ x = v :=
  List.mem_or_eq_of_mem_set h

/-! ### TCommit -/

def tcStates : List String := ["working", "prepared", "committed", "aborted"]

/-- `TCTypeOK` and `TCConsistent`, which is inductive with it as it stands. -/
structure TCInv (s : TC) : Prop where
  type : ∀ x ∈ s.rmState, x ∈ tcStates
  consistent : ¬ ("aborted" ∈ s.rmState ∧ "committed" ∈ s.rmState)

theorem tc_init (n : Nat) : ∀ s ∈ (tcommit n).init, TCInv s := by
  simp only [tcommit, List.mem_singleton]
  rintro s rfl
  refine ⟨fun x hx => ?_, fun ⟨h, _⟩ => ?_⟩ <;> simp [List.mem_replicate] at * <;> simp_all [tcStates]

theorem tc_step (n : Nat) : ∀ a ∈ (tcommit n).actions, ∀ s, TCInv s → ∀ t ∈ a.2 s, TCInv t := by
  simp only [tcommit, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl) s ⟨hty, hc⟩ t ht
  · simp only [List.mem_filterMap] at ht
    obtain ⟨r, -, ht⟩ := ht
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    subst ht
    refine ⟨fun x hx => ?_, fun ⟨ha, hco⟩ => hc ⟨?_, ?_⟩⟩
    · rcases mem_set' hx with h | rfl
      · exact hty x h
      · simp [tcStates]
    · rcases mem_set' ha with h | h
      · exact h
      · simp at h
    · rcases mem_set' hco with h | h
      · exact h
      · simp at h
  · simp only [List.mem_flatMap, List.mem_append] at ht
    obtain ⟨r, -, ht | ht⟩ := ht <;> split at ht <;> simp only [List.mem_singleton, List.not_mem_nil] at ht <;>
      subst ht <;> rename_i hg
    · -- commit: every RM prepared or committed, so none aborted
      have hcan := hg.2
      simp only [List.all_eq_true, decide_eq_true_eq] at hcan
      refine ⟨fun x hx => ?_, fun ⟨ha, _⟩ => ?_⟩
      · rcases mem_set' hx with h | rfl
        · exact hty x h
        · simp [tcStates]
      · rcases mem_set' ha with h | h
        · have := hcan _ h; simp at this
        · simp at h
    · -- abort: no RM committed
      have hnc := hg.2
      simp only [List.all_eq_true, decide_eq_true_eq] at hnc
      refine ⟨fun x hx => ?_, fun ⟨_, hco⟩ => ?_⟩
      · rcases mem_set' hx with h | rfl
        · exact hty x h
        · simp [tcStates]
      · rcases mem_set' hco with h | h
        · exact hnc _ h rfl
        · simp at h

/-- `TCTypeOK` and `TCConsistent` of `TCommit.cfg` (there 3 resource managers) in every reachable
state of `tcommit n`, for every number `n` of resource managers. -/
theorem TCommit_invariants (n : Nat) : ∀ s, (tcommit n).toSpec.Reachable s →
    s.rmState.all (· ∈ ["working", "prepared", "committed", "aborted"]) = true ∧ tcConsistent s = true := by
  intro s hs
  obtain ⟨hty, hc⟩ := invariant (tcommit n) TCInv (tc_init n) (tc_step n) s hs
  refine ⟨by simpa [List.all_eq_true, tcStates] using hty, ?_⟩
  simp only [tcConsistent, Bool.not_eq_true', Bool.and_eq_false_iff, List.any_eq_false, decide_eq_true_eq]
  by_cases ha : "aborted" ∈ s.rmState
  · right; rintro x hx rfl; exact hc ⟨ha, hx⟩
  · left; rintro x hx rfl; exact ha hx

/-! ### TwoPhase -/

/-- `TPTypeOK`, inductive as it stands (only the message and `tmPrepared` fields are left out). -/
structure TPInv (s : TP) : Prop where
  rm : ∀ x ∈ s.rmState, x ∈ tcStates
  tm : s.tmState ∈ ["init", "committed", "aborted"]

/-- Setting one RM to a state of `tcStates` keeps the RMs typed. -/
theorem set_typed {l : List String} (h : ∀ x ∈ l, x ∈ tcStates) (r : Nat) (v : String) (hv : v ∈ tcStates) :
    ∀ x ∈ l.set r v, x ∈ tcStates := fun x hx => by
  rcases mem_set' hx with h' | rfl
  · exact h x h'
  · exact hv

theorem tp_step (n : Nat) : ∀ a ∈ (twoPhase n).actions, ∀ s, TPInv s → ∀ t ∈ a.2 s, TPInv t := by
  simp only [twoPhase, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl) s ⟨hrm, htm⟩ t ht <;>
    simp only [List.mem_filterMap, List.mem_ite_nil_right, List.mem_singleton] at ht
  · exact ht.2 ▸ ⟨hrm, by simp⟩
  · exact ht.2 ▸ ⟨hrm, by simp⟩
  all_goals
    obtain ⟨r, -, ht⟩ := ht
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    subst ht
    first
      | exact ⟨hrm, htm⟩
      | exact ⟨set_typed hrm r _ (by simp [tcStates]), htm⟩

/-- `TPTypeOK` of `TwoPhase.cfg` (there 3 resource managers) in every reachable state of
`twoPhase n`, for every number `n` of resource managers. -/
theorem TwoPhase_invariants (n : Nat) : ∀ s, (twoPhase n).toSpec.Reachable s → tpTypeOK s = true := by
  intro s hs
  obtain ⟨hrm, htm⟩ := invariant (twoPhase n) TPInv
    (fun s hs => by
      simp only [twoPhase, List.mem_singleton] at hs; subst hs
      exact ⟨fun x hx => by simp [List.mem_replicate] at hx; simp [hx.2, tcStates], by simp⟩)
    (tp_step n) s hs
  simp only [tpTypeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun x hx => by simpa [tcStates] using hrm x hx, htm⟩

/-! ### 2PCwithBTM -/

/-- Commit has been decided: by the TM (about to, or just did), by the backup TM, or an RM committed. -/
def CommitD (s : BTM) : Prop :=
  s.pcTM = "TC" ∨ s.pcTM = "F1" ∨ s.tmState = "commit" ∨ s.pcBTM = "BTC" ∨ "committed" ∈ s.rmState
/-- Abort has been decided, by the TM or the backup TM. -/
def AbortD (s : BTM) : Prop := s.pcTM = "TA" ∨ s.pcTM = "F2" ∨ s.tmState = "abort" ∨ s.pcBTM = "BTA"

def btmStates : List String := ["working", "prepared", "committed", "aborted", "failed"]

/-- `TypeOK`, the two decisions' consequences, and where the TM and the backup TM can be. -/
structure BTMInv (s : BTM) : Prop where
  rm : ∀ x ∈ s.rmState, x ∈ btmStates
  tm : s.tmState ∈ ["init", "commit", "abort", "hidden"]
  commit : CommitD s → "aborted" ∉ s.rmState ∧ "working" ∉ s.rmState
  abort : AbortD s → "committed" ∉ s.rmState
  excl : ¬ (CommitD s ∧ AbortD s)
  hidden : s.tmState = "hidden" → s.pcTM = "Done"
  tmStart : (s.pcTM = "TS" ∨ s.pcTM = "TC" ∨ s.pcTM = "TA") → s.tmState = "init" ∧ s.pcBTM = "BTS"
  tmF1 : s.pcTM = "F1" → s.tmState = "commit" ∧ s.pcBTM = "BTS"
  tmF2 : s.pcTM = "F2" → s.tmState = "abort" ∧ s.pcBTM = "BTS"
  btm : (s.pcBTM = "BTC" ∨ s.pcBTM = "BTA") → s.tmState = "hidden" ∧ s.pcTM = "Done"

/-- A value read with `l[r]!` that is not the default is in `l`. -/
theorem mem_of_getElem! {l : List String} {r : Nat} {x : String} (h : l[r]! = x) (hx : x ≠ "") : x ∈ l := by
  by_cases hr : r < l.length
  · have : l[r]! = l[r] := by simp [hr]
    rw [this] at h; rw [← h]; exact List.getElem_mem hr
  · simp [getElem!_def, List.getElem?_eq_none (Nat.le_of_not_lt hr)] at h; exact absurd h hx

/-- An RM step changes only `rmState[r]`, to `v`. -/
abbrev setRM (s : BTM) (r : Nat) (v : String) : BTM := { s with rmState := s.rmState.set r v }

theorem commitD_of_set {s : BTM} {r : Nat} {v : String} (hv : v ≠ "committed") (h : CommitD (setRM s r v)) :
    CommitD s := by
  unfold CommitD at *
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases mem_set' h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd h.symm hv

theorem not_mem_set {l : List String} {r : Nat} {v x : String} (h : x ∉ l) (hv : x ≠ v) : x ∉ l.set r v :=
  fun hm => by rcases mem_set' hm with h' | h' <;> simp_all

/-- One RM moves to `v`; its guard is summed up by `hstep`. -/
theorem btm_inv_rm {s : BTM} (h : BTMInv s) (r : Nat) (v : String) (hv : v ∈ btmStates)
    (hstep : (v = "prepared" ∧ s.rmState[r]! = "working") ∨ (v = "committed" ∧ s.tmState = "commit") ∨
      (v = "aborted" ∧ (s.rmState[r]! = "working" ∨ s.tmState = "abort")) ∨ v = "failed") :
    BTMInv (setRM s r v) := by
  obtain ⟨hrm, htm, hc, ha, hx, h1, h2, h3, h4, h5⟩ := h
  have hrm' : ∀ x ∈ (setRM s r v).rmState, x ∈ btmStates := fun x hx' => by
    rcases mem_set' hx' with h' | rfl
    · exact hrm x h'
    · exact hv
  have hA : AbortD (setRM s r v) ↔ AbortD s := Iff.rfl
  refine ⟨hrm', htm, ?_, ?_, ?_, h1, h2, h3, h4, h5⟩
  · rcases hstep with ⟨rfl, hw⟩ | ⟨rfl, hcm⟩ | ⟨rfl, hab⟩ | rfl
    · intro hC
      exact absurd (mem_of_getElem! hw (by decide)) (hc (commitD_of_set (by decide) hC)).2
    · intro _
      have := hc (Or.inr (Or.inr (Or.inl hcm)))
      exact ⟨not_mem_set this.1 (by decide), not_mem_set this.2 (by decide)⟩
    · intro hC
      have hCs := commitD_of_set (by decide) hC
      rcases hab with hw | hab
      · exact absurd (mem_of_getElem! hw (by decide)) (hc hCs).2
      · exact absurd ⟨hCs, Or.inr (Or.inr (Or.inl hab))⟩ hx
    · intro hC
      have := hc (commitD_of_set (by decide) hC)
      exact ⟨not_mem_set this.1 (by decide), not_mem_set this.2 (by decide)⟩
  · intro hAt
    have hnc := ha (hA.mp hAt)
    rcases hstep with ⟨rfl, -⟩ | ⟨rfl, hcm⟩ | ⟨rfl, -⟩ | rfl
    · exact not_mem_set hnc (by decide)
    · exact absurd ⟨Or.inr (Or.inr (Or.inl hcm)), hA.mp hAt⟩ hx
    · exact not_mem_set hnc (by decide)
    · exact not_mem_set hnc (by decide)
  · rintro ⟨hC, hAt⟩
    rcases hstep with ⟨rfl, -⟩ | ⟨rfl, hcm⟩ | ⟨rfl, -⟩ | rfl
    · exact hx ⟨commitD_of_set (by decide) hC, hAt⟩
    · exact hx ⟨Or.inr (Or.inr (Or.inl hcm)), hAt⟩
    · exact hx ⟨commitD_of_set (by decide) hC, hAt⟩
    · exact hx ⟨commitD_of_set (by decide) hC, hAt⟩

theorem btm_step (n : Nat) (rf tf : Bool) : ∀ a ∈ (btm n rf tf).actions, ∀ s, BTMInv s → ∀ t ∈ a.2 s, BTMInv t := by
  simp only [btm, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) s h t ht
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    simp only [List.mem_flatMap] at ht
    obtain ⟨r, -, ht⟩ := ht
    split at ht
    · simp at ht
    · split at ht
      · rename_i hrs
        simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at ht
        have hws : s.rmState[r]! = "working" ∨ s.rmState[r]! = "prepared" := by simpa using hrs
        rcases ht with (((⟨hw, rfl⟩ | ⟨hcm, rfl⟩) | ⟨hab, rfl⟩) | rfl)
        · exact btm_inv_rm h r _ (by decide) (Or.inl ⟨rfl, hw⟩)
        · exact btm_inv_rm h r _ (by decide) (Or.inr (Or.inl ⟨rfl, hcm⟩))
        · exact btm_inv_rm h r _ (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, hab⟩)))
        · split
          · exact btm_inv_rm h r _ (by decide) (Or.inr (Or.inr (Or.inr rfl)))
          · exact h
      · simp only [List.mem_singleton] at ht; subst ht
        exact ⟨h.rm, h.tm, h.commit, h.abort, h.excl, h.hidden, h.tmStart, h.tmF1, h.tmF2, h.btm⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    simp only at ht
    split at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact h
    · simp at ht
  all_goals
    obtain ⟨hrm, htm, hc, ha, hx, h1, h2, h3, h4, h5⟩ := h
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_ite_nil_left] at ht
    houdini_destruct
    all_goals refine ⟨hrm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> (try split) <;>
      simp only [CommitD, AbortD, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Bool.and_eq_true, Bool.not_eq_true'] at * <;> grind

theorem btm_init (n : Nat) (rf tf : Bool) : ∀ s ∈ (btm n rf tf).init, BTMInv s := by
  simp only [btm, List.mem_singleton]
  rintro s rfl
  have hw : ∀ x ∈ List.replicate n "working", x = "working" := fun x hx => (List.mem_replicate.mp hx).2
  refine ⟨fun x hx => by rw [hw x hx]; decide, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [CommitD, AbortD] <;> intro h <;> simp_all

/-- `TypeOK` and `Consistency` of `2PCwithBTM.cfg` (there 3 resource managers, `RMMAYFAIL` and
`TMMAYFAIL` both true) in every reachable state of `btm n rf tf`, for every number `n` of resource
managers and either choice of whether RMs and the TM may fail. -/
theorem TwoPCwithBTM_invariants (n : Nat) (rf tf : Bool) : ∀ s, (btm n rf tf).toSpec.Reachable s →
    btmTypeOK s = true ∧ btmConsistency s = true := by
  intro s hs
  have h := invariant (btm n rf tf) BTMInv (btm_init n rf tf) (btm_step n rf tf) s hs
  refine ⟨?_, ?_⟩
  · simp only [btmTypeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun x hx => by simpa [btmStates] using h.rm x hx, h.tm⟩
  · simp only [btmConsistency, Bool.not_eq_true', Bool.and_eq_false_iff, List.any_eq_false, decide_eq_true_eq]
    by_cases hc : "committed" ∈ s.rmState
    · left; rintro x hx rfl; exact (h.commit (Or.inr (Or.inr (Or.inr (Or.inr hc))))).1 hx
    · right; rintro x hx rfl; exact hc hx

/-- info: 'TlaExamples.Proofs.TransactionCommit.TCommit_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TCommit_invariants
/-- info: 'TlaExamples.Proofs.TransactionCommit.TwoPhase_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TwoPhase_invariants
/--
info: 'TlaExamples.Proofs.TransactionCommit.TwoPCwithBTM_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms TwoPCwithBTM_invariants

end TlaExamples.Proofs.TransactionCommit
