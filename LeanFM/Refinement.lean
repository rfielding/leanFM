/-!
# Refinement mappings, as TLA+ has them (selfhost.logic.refinement-mapping)

A state machine is written as TLA+ writes one: the states it may start in and the steps it may
take. Its behaviors are infinite and closed under stuttering: a step may leave the state as it is.
A refinement mapping reads each concrete state as an abstract one. When it maps a start to a start
and each step to a step or a stutter, every concrete behavior, read through it, is an abstract
behavior. That is proved here once, for every mapping, so a project proves only its four
obligations. An invariant of the concrete machine comes with the mapping, since a step usually
maps correctly only from the states the machine can reach.

This is safety: what the abstract machine allows, the concrete does too, step for step. Liveness
is a separate requirement, stated under fairness.
-/

namespace LeanFM.Refinement

/-- A state machine over states `σ`: where it may start and the steps it may take. -/
structure Spec (σ : Type) where
  init : σ → Prop
  next : σ → σ → Prop

variable {κ β α : Type}

/-- A step of `S` or a stutter: the state stays as it is. -/
def Spec.StepOrStay (S : Spec σ) (s t : σ) : Prop := S.next s t ∨ t = s

/-- An infinite behavior of `S`, closed under stuttering: it starts in `init` and each step is a
step of `S` or stays. -/
def Spec.Behavior (S : Spec σ) (b : Nat → σ) : Prop :=
  S.init (b 0) ∧ ∀ n, S.StepOrStay (b n) (b (n + 1))

/-- The states `S` can reach from a start. -/
inductive Spec.Reachable (S : Spec σ) : σ → Prop
  | init {s : σ} : S.init s → S.Reachable s
  | step {s t : σ} : S.Reachable s → S.next s t → S.Reachable t

/-- A refinement mapping from `C` to `A`: `abs` reads a concrete state as an abstract one, and
`inv` is an invariant of `C`. The four obligations: the invariant holds at a start and is kept by
every step; a start maps to a start; a step from a state where the invariant holds maps to an
abstract step or a stutter. -/
structure Mapping (C : Spec κ) (A : Spec α) where
  abs : κ → α
  inv : κ → Prop
  initInv : ∀ s, C.init s → inv s
  stepInv : ∀ s t, inv s → C.next s t → inv t
  initMaps : ∀ s, C.init s → A.init (abs s)
  stepMaps : ∀ s t, inv s → C.next s t → A.StepOrStay (abs s) (abs t)

namespace Mapping

variable {C : Spec κ} {B : Spec β} {A : Spec α}

/-- The invariant holds in every reachable concrete state. -/
theorem inv_of_reachable (m : Mapping C A) {s : κ} (h : C.Reachable s) : m.inv s := by
  induction h with
  | init hi => exact m.initInv _ hi
  | step _ hn ih => exact m.stepInv _ _ ih hn

/-- The invariant holds at every point of a concrete behavior. -/
theorem inv_behavior (m : Mapping C A) {b : Nat → κ} (hb : C.Behavior b) : ∀ n, m.inv (b n) := by
  intro n
  induction n with
  | zero => exact m.initInv _ hb.1
  | succ n ih =>
    rcases hb.2 n with h | h
    · exact m.stepInv _ _ ih h
    · rw [h]; exact ih

/-- Every concrete behavior, read through the mapping, is an abstract behavior. -/
theorem refines (m : Mapping C A) {b : Nat → κ} (hb : C.Behavior b) : A.Behavior (m.abs ∘ b) := by
  refine ⟨m.initMaps _ hb.1, fun n => ?_⟩
  rcases hb.2 n with h | h
  · exact m.stepMaps _ _ (m.inv_behavior hb n) h
  · right; simp [Function.comp, h]

/-- Every reachable concrete state maps to a reachable abstract state. -/
theorem reachable (m : Mapping C A) {s : κ} (h : C.Reachable s) : A.Reachable (m.abs s) := by
  induction h with
  | init hi => exact .init (m.initMaps _ hi)
  | @step s t hs hn ih =>
    rcases m.stepMaps s t (m.inv_of_reachable hs) hn with h | h
    · exact .step ih h
    · rw [h]; exact ih

/-- An invariant of the abstract machine holds of every reachable concrete state, read through the
mapping. -/
theorem invariant (m : Mapping C A) {P : α → Prop} (hP : ∀ a, A.Reachable a → P a) {s : κ}
    (h : C.Reachable s) : P (m.abs s) :=
  hP _ (m.reachable h)

/-- Two mappings compose: `C` refines `B` and `B` refines `A`, so `C` refines `A`. The composed
invariant carries that the middle state is reachable, where the second mapping's invariant holds. -/
def trans (m₁ : Mapping C B) (m₂ : Mapping B A) : Mapping C A where
  abs s := m₂.abs (m₁.abs s)
  inv s := m₁.inv s ∧ B.Reachable (m₁.abs s)
  initInv s hi := ⟨m₁.initInv s hi, .init (m₁.initMaps s hi)⟩
  stepInv s t h hn := ⟨m₁.stepInv s t h.1 hn, by
    rcases m₁.stepMaps s t h.1 hn with h' | h'
    · exact .step h.2 h'
    · rw [h']; exact h.2⟩
  initMaps s hi := m₂.initMaps _ (m₁.initMaps s hi)
  stepMaps s t h hn := by
    rcases m₁.stepMaps s t h.1 hn with h' | h'
    · exact m₂.stepMaps _ _ (m₂.inv_of_reachable h.2) h'
    · right; rw [h']

end Mapping

/-- The library's laws in one statement, the evidence LeanFM's requirement MappingsRefine names: for
every mapping, every concrete behavior read through it is an abstract behavior, and every reachable
concrete state maps to a reachable abstract state. -/
theorem mapping_laws : ∀ {κ α : Type} {C : Spec κ} {A : Spec α} (m : Mapping C A),
    (∀ b, C.Behavior b → A.Behavior (m.abs ∘ b)) ∧ (∀ s, C.Reachable s → A.Reachable (m.abs s)) :=
  fun m => ⟨fun _ hb => m.refines hb, fun _ hs => m.reachable hs⟩

/-! ## Checks of the library itself

A machine refines itself through the identity, and a mapping's abstract invariant transfers: the
counter that counts up by one, read modulo two, is a bit that flips, and a bit is always 0 or 1. -/

/-- The identity mapping, with no invariant to speak of. -/
def Mapping.id (S : Spec σ) : Mapping S S where
  abs s := s
  inv _ := True
  initInv _ _ := trivial
  stepInv _ _ _ _ := trivial
  initMaps _ h := h
  stepMaps _ _ _ h := .inl h

/-- A counter from 0, one up at a time. -/
def counter : Spec Nat := { init := (· = 0), next := fun s t => t = s + 1 }

/-- A bit from 0 that flips. -/
def bit : Spec Nat := { init := (· = 0), next := fun s t => t = 1 - s }

/-- The counter read modulo two is the bit; its invariant is trivial. -/
def counterIsBit : Mapping counter bit where
  abs s := s % 2
  inv _ := True
  initInv _ _ := trivial
  stepInv _ _ _ _ := trivial
  initMaps s h := by simp [counter, bit] at *; simp [h]
  stepMaps s t _ h := by
    left; simp only [counter, bit] at *; subst h; omega

/-- The bit is always 0 or 1, so the counter modulo two is too: the abstract invariant, transferred. -/
theorem counter_mod_two {s : Nat} (h : counter.Reachable s) : s % 2 ≤ 1 :=
  counterIsBit.invariant (P := (· ≤ 1)) (fun a ha => by
    induction ha with
    | init hi => simp [bit] at hi; omega
    | step _ hn _ => simp [bit] at hn; omega) h

end LeanFM.Refinement
