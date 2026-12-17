import TlaExamples.NbaccRay97

/-! # nbacc_ray97: TypeOK, proved for every number of processes

What is proved: for every number of processes `N`, every reachable state of `NbaccRay97.spec N` has
TypeOK: every message sent is one of the 2N (a YES or a NO from a process), every pc is one of the six
labels, and every message received is one of the 2N. TLC checks N = 2 (nbacc_ray97.cfg, 3016 states);
the theorem covers every N.

The strengthening: TypeOK speaks of `rcvd` on its own, but a process receives a *subset of the
messages sent*, so the inductive invariant (`Inv`) says every message received was sent; messages
received are then in range because messages sent are, and `sent` only grows.

The how-to: the action is written as an imperative `Id.run do` with nested `for` loops that push
successors onto a list. `forIn_inv` (a loop keeps any property of its accumulator each pass keeps)
turns that into one obligation per pass; splitting the pass's ifs leaves a literal list of
successors, each with the shape `StepShape` names (a subset of `sent` received, the pc set to a
label, at most the process's own message sent). The invariant is proved over that shape, not over
the loop. -/

namespace TlaExamples.Proofs.NbaccRay97
open LeanFM.Inductive TlaExamples.NbaccRay97

/-- A `for` loop in `Id` keeps any property of its accumulator that each pass keeps. -/
theorem forIn_inv {α β : Type} (P : β → Prop) (l : List α) (b : β) (f : α → β → Id (ForInStep β))
    (h0 : P b) (hf : ∀ a ∈ l, ∀ b, P b → ∀ c, (f a b = .yield c ∨ f a b = .done c) → P c) :
    P (forIn l b f).run := by
  induction l generalizing b with
  | nil => exact h0
  | cons a as ih =>
    rw [List.forIn_cons]
    cases h : f a b with
    | done c => exact hf a List.mem_cons_self b h0 c (Or.inr h)
    | yield c =>
      exact ih c (hf a List.mem_cons_self b h0 c (Or.inl h)) (fun a h => hf a (List.mem_cons_of_mem _ h))

/-- A pass that always continues gives the accumulator it made. -/
theorem yielded {β : Type} {b c : β} (h : ForInStep.yield b = .yield c ∨ ForInStep.yield b = .done c) : b = c := by
  rcases h with h | h
  · exact ForInStep.yield.inj h
  · cases h

theorem mem_subsets {l r : List Nat} (h : r ∈ subsets l) : ∀ x ∈ r, x ∈ l := by
  induction l generalizing r with
  | nil => simp [subsets] at h; simp [h]
  | cons y ys ih =>
    simp only [subsets, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨r', hr', rfl | rfl⟩ := h
    · intro x hx; exact List.mem_cons_of_mem _ (ih hr' x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih hr' x hx)

theorem mem_insertSorted {x y : Nat} {l : List Nat} : y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  unfold insertSorted
  split
  · constructor
    · exact Or.inr
    · rintro (rfl | h) <;> assumption
  · simp [List.mem_mergeSort]

theorem mem_funs {α : Type} {vs : List α} : ∀ {n} {f : List α}, f ∈ funs vs n → ∀ x ∈ f, x ∈ vs
  | 0, f, h => by simp [funs] at h; simp [h]
  | n + 1, f, h => by
    simp only [funs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, hg, v, hv, rfl⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact mem_funs hg x hx
    · simp at hx; subst hx; exact hv

def pcs : List String := ["NO", "YES", "ABORT", "COMMIT", "SENT", "CRASH"]

/-- What one process's step can do: receive a subset `r` of the messages sent, set its failure
detector, change its own pc, and send one of its two messages. -/
def StepShape (s : St) (self : Nat) (t : St) : Prop :=
  ∃ r ∈ subsets s.sent,
    t.pc ∈ [s.pc, s.pc.set self "SENT", s.pc.set self "CRASH", s.pc.set self "ABORT", s.pc.set self "COMMIT"] ∧
    t.rcvd = s.rcvd.set self r ∧
    t.sent ∈ [s.sent, insertSorted (2 * self) s.sent, insertSorted (2 * self + 1) s.sent]

theorem step_shape (n : Nat) (s : St) (self : Nat) : ∀ t ∈ step n s self, StepShape s self t := by
  unfold step
  apply forIn_inv (fun out => ∀ t ∈ out, StepShape s self t)
  · simp
  intro r hr out hout c hc
  split at hc
  · replace hc := yielded hc
    subst hc
    apply forIn_inv (fun out => ∀ t ∈ out, StepShape s self t) _ _ _ hout
    intro f _ out hout c hc
    dsimp only at hc
    repeat' split at hc
    all_goals
      replace hc := yielded hc
      subst hc
      simp only [List.forall_mem_cons]
      and_intros
      all_goals first | exact hout | exact ⟨r, hr, by simp, rfl, by simp⟩
  · replace hc := yielded hc
    exact hc ▸ hout

/-- The strengthened invariant: every message sent is one of the 2n, every pc is one of the six,
and every message received was sent. -/
def Inv (n : Nat) (s : St) : Prop :=
  (∀ x ∈ s.sent, x < 2 * n) ∧ (∀ p ∈ s.pc, p ∈ pcs) ∧ (∀ l ∈ s.rcvd, ∀ x ∈ l, x ∈ s.sent)

theorem sent_grows {s : St} {self : Nat} {l : List Nat}
    (h : l ∈ [s.sent, insertSorted (2 * self) s.sent, insertSorted (2 * self + 1) s.sent]) :
    ∀ x ∈ s.sent, x ∈ l := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [mem_insertSorted, hx]

theorem inv_step (n : Nat) (s : St) (self : Nat) (hself : self < n) (h : Inv n s) (t : St)
    (ht : StepShape s self t) : Inv n t := by
  obtain ⟨hsent, hpc, hrcvd⟩ := h
  obtain ⟨r, hr, tpc, trcvd, tsent⟩ := ht
  have grow := sent_grows tsent
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at tsent
    rcases tsent with h | h | h <;> rw [h] at hx
    · exact hsent x hx
    all_goals rcases mem_insertSorted.mp hx with rfl | hx <;> first | omega | exact hsent x hx
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at tpc
    rcases tpc with h | h | h | h | h <;> rw [h] at hp <;>
      first | exact hpc p hp | (rcases List.mem_or_eq_of_mem_set hp with hp | rfl <;>
        first | exact hpc p hp | simp [pcs])
  · intro l hl x hx
    rw [trcvd] at hl
    rcases List.mem_or_eq_of_mem_set hl with hl | rfl
    · exact grow x (hrcvd l hl x hx)
    · exact grow x (mem_subsets hr x hx)

theorem inv_reachable (n : Nat) : ∀ s, (spec n).toSpec.Reachable s → Inv n s := by
  apply invariant
  · simp only [spec, List.mem_flatMap, List.mem_map]
    rintro s ⟨pc, hpc, fd, -, rfl⟩
    refine ⟨by simp, fun p hp => ?_, fun l hl => ?_⟩
    · have := mem_funs hpc p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp [pcs]
    · simp only [List.mem_replicate] at hl
      simp [hl.2]
  · simp only [spec, List.mem_singleton, forall_eq, List.mem_flatMap, List.mem_range]
    rintro s h t ⟨self, hself, ht⟩
    exact inv_step n s self hself h t (step_shape n s self t ht)

/-- nbacc_ray97.cfg (N = 2), for every number of processes N: TypeOK in every reachable state. -/
theorem nbacc_ray97_invariants (n : Nat) : ∀ s, (spec n).toSpec.Reachable s → typeOK n s = true := by
  intro s hs
  obtain ⟨hsent, hpc, hrcvd⟩ := inv_reachable n s hs
  simp only [typeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨hsent, fun p hp => by simpa [pcs] using hpc p hp⟩, fun l hl x hx => hsent x (hrcvd l hl x hx)⟩

/-- info: 'TlaExamples.Proofs.NbaccRay97.nbacc_ray97_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nbacc_ray97_invariants

end TlaExamples.Proofs.NbaccRay97
