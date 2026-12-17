import TlaExamples.LocksAuxiliaryVars
import LeanFM.InductiveTactic

/-! # Locks with auxiliary variables: the three models, two processes each

`Lock.cfg`, `LockHS.cfg` and `Peterson.cfg` fix two processes, and so does each proof here; what
the proofs replace is the search, with one induction step per action.

The method, for a small control-state protocol: write the invariant as "the state has this shape"
(`pc = [a, b]`, each label from a short list, the other variables from their few values, the
dependent ones given by the labels), conjoined with the TLA+ invariant. Then the induction step
splits on the labels and values, and in each case `simp` computes the successor and `decide` checks
the invariant of that one successor. This is not a search of the state space: it checks each
*kind* of state against each action once, whether or not it is reachable.

* `Lock`: the lock is free exactly when neither process holds it (at `cs` or `l2`), and at most
  one does. Mutual exclusion alone is not inductive; tying the lock to the labels makes it so.
* `Peterson`: the TLA+ `Inv` (each flag says whether its process is between `a2` and `a4`, and a
  process in its critical section has the turn or the other has not yet set it) is inductive with
  `TypeOK`, and implies mutual exclusion.
* `LockHS`: the lock with a history variable and a stuttering variable. The lock's invariant
  and `InvHS` are inductive together with the ranges of the two auxiliary variables. -/

namespace TlaExamples.Proofs.LocksAuxiliaryVars
open LeanFM.Inductive TlaExamples.LocksAuxiliaryVars

/-! ### Lock -/

/-- In the critical section or about to release (`lockcs` of one process). -/
def held (x : String) : Bool := x == "cs" || x == "l2"

/-- Two processes, each at a label; the lock is free exactly when neither holds it, and at most one does. -/
def LInv (s : Lock) : Prop :=
  ∃ a b, s.pc = [a, b] ∧ a ∈ ["l0", "l1", "cs", "l2"] ∧ b ∈ ["l0", "l1", "cs", "l2"] ∧
    (s.lock = if held a || held b then 0 else 1) ∧ !(held a && held b)

theorem linv_step : ∀ a ∈ lockSpec.actions, ∀ s, LInv s → ∀ t ∈ a.2 s, LInv t := by
  simp only [lockSpec, List.mem_singleton]
  rintro _ rfl ⟨pc, lock⟩ ⟨a, b, hpc, ha, hb, hl, hx⟩ t ht
  simp only at hpc hl; subst hpc hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [procs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨p, rfl | rfl, ht⟩ := ht <;>
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp [lockStep, held] at ht hx <;> houdini_destruct <;> exact ⟨_, _, rfl, by decide⟩

/-! ### Peterson -/

def petersonLabels : List String := ["a0", "a1", "a2", "a3", "cs", "a4"]

/-- Two processes at labels, two flags, the turn 1 or 2, and the TLA+ `Inv`, which is inductive. -/
def PInv (s : Peterson) : Prop :=
  ∃ a b c0 c1, s.pc = [a, b] ∧ s.c = [c0, c1] ∧ a ∈ petersonLabels ∧ b ∈ petersonLabels ∧
    (s.turn = 1 ∨ s.turn = 2) ∧ petersonInv s = true

set_option maxHeartbeats 0 in
theorem pinv_step : ∀ a ∈ petersonSpec.actions, ∀ s, PInv s → ∀ t ∈ a.2 s, PInv t := by
  simp only [petersonSpec, List.mem_singleton]
  rintro _ rfl ⟨pc, c, turn⟩ ⟨a, b, c0, c1, hpc, hc, ha, hb, ht, hinv⟩ t htt
  simp only at hpc hc ht; subst hpc hc
  simp only [petersonLabels, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [procs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at htt
  obtain ⟨p, rfl | rfl, htt⟩ := htt <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl <;> cases c0 <;> cases c1 <;>
    simp [petersonInv, procs, other] at hinv <;>
    simp [petersonStep, other] at htt <;> houdini_destruct <;> exact ⟨_, _, _, _, rfl, rfl, by decide⟩

/-! ### LockHS -/

/-- The lock's invariant, the history variable 1 or 2, the stuttering counter one of its five values,
and the TLA+ `InvHS`. -/
def HInv (s : LockHS) : Prop :=
  ∃ a b, s.pc = [a, b] ∧ a ∈ ["l0", "l1", "cs", "l2"] ∧ b ∈ ["l0", "l1", "cs", "l2"] ∧
    (s.lock = if held a || held b then 0 else 1) ∧ (held a && held b) = false ∧
    (s.hTurn = 1 ∨ s.hTurn = 2) ∧
    (s.st = none ∨ s.st = some (0, 1) ∨ s.st = some (0, 2) ∨ s.st = some (1, 1) ∨ s.st = some (1, 2)) ∧
    invHS s = true

set_option maxHeartbeats 0 in
theorem hinv_step : ∀ a ∈ lockHSSpec.actions, ∀ s, HInv s → ∀ t ∈ a.2 s, HInv t := by
  simp only [lockHSSpec, List.mem_singleton]
  rintro _ rfl ⟨pc, lock, hTurn, st⟩ ⟨a, b, hpc, ha, hb, hl, hx, hh, hst, hinv⟩ t htt
  simp only at hpc hl hh hst hinv; subst hpc hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [procs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at htt
  obtain ⟨p, rfl | rfl, htt⟩ := htt <;>
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hh with rfl | rfl <;> rcases hst with rfl | rfl | rfl | rfl | rfl <;>
    simp [held] at hx <;> simp [invHS, procs, other] at hinv <;>
    simp [noStutter, l1HS, lockStep, held, other] at htt <;> houdini_destruct <;>
    exact ⟨_, _, rfl, by decide⟩

/-- `TypeOK` and `LockInv` of `Lock.cfg` in every reachable state of `lockSpec` (two processes). -/
theorem Lock_invariants : ∀ s, lockSpec.toSpec.Reachable s → lockTypeOK s = true ∧ lockInv s.pc s.lock = true := by
  intro s hs
  obtain ⟨a, b, hpc, ha, hb, hl, hx⟩ := invariant lockSpec LInv
    (fun s hs => by simp only [lockSpec, List.mem_singleton] at hs; subst hs; exact ⟨_, _, rfl, by decide⟩)
    linv_step s hs
  obtain ⟨pc, lock⟩ := s
  simp only at hpc hl; subst hpc hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> revert hx <;> decide

/-- `TypeOKHS`, `InvHS` and `LockInv` of `LockHS.cfg` in every reachable state of `lockHSSpec`
(two processes). -/
theorem LockHS_invariants : ∀ s, lockHSSpec.toSpec.Reachable s →
    typeOKHS s = true ∧ invHS s = true ∧ lockInv s.pc s.lock = true := by
  intro s hs
  obtain ⟨a, b, hpc, ha, hb, hl, hx, hh, hst, hinv⟩ := invariant lockHSSpec HInv
    (fun s hs => by simp only [lockHSSpec, List.mem_singleton] at hs; subst hs; exact ⟨_, _, rfl, by decide⟩)
    hinv_step s hs
  obtain ⟨pc, lock, hTurn, st⟩ := s
  simp only at hpc hl hh hst hinv; subst hpc hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hh with rfl | rfl <;> rcases hst with rfl | rfl | rfl | rfl | rfl <;> revert hx hinv <;> decide

/-- `TypeOK` and `Inv` of `Peterson.cfg` in every reachable state of `petersonSpec` (two processes):
`Inv` implies mutual exclusion. -/
theorem Peterson_invariants : ∀ s, petersonSpec.toSpec.Reachable s →
    petersonTypeOK s = true ∧ petersonInv s = true := by
  intro s hs
  obtain ⟨a, b, c0, c1, hpc, hc, ha, hb, ht, hinv⟩ := invariant petersonSpec PInv
    (fun s hs => by simp only [petersonSpec, List.mem_singleton] at hs; subst hs; exact ⟨_, _, _, _, rfl, rfl, by decide⟩)
    pinv_step s hs
  refine ⟨?_, hinv⟩
  simp only [petersonLabels, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  simp only [petersonTypeOK, hpc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨ht, ?_⟩
  rintro x (rfl | rfl) <;> simp_all

/-- info: 'TlaExamples.Proofs.LocksAuxiliaryVars.Lock_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lock_invariants
/-- info: 'TlaExamples.Proofs.LocksAuxiliaryVars.LockHS_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LockHS_invariants
/-- info: 'TlaExamples.Proofs.LocksAuxiliaryVars.Peterson_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Peterson_invariants

end TlaExamples.Proofs.LocksAuxiliaryVars
