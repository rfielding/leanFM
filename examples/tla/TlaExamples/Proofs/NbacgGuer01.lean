import TlaExamples.NbacgGuer01

/-! # nbacg_guer01: the type invariant proved for any number of processes

`TypeOK` holds in every reachable state of `spec N`, for every `N` (nbacg_guer01.cfg checks
`N = 3`, 24922 states).

`TypeOK` bounds the four message counters by `N`, which no single step can see. The strengthening
counts processes: every message sent (`nSntYes`, `nSntNo`, and the faulty ones counted at a crash)
moved one process out of its initial vote (`pc` 0 or 1) for good, so the four counters together are
at most the processes past their vote, at most `N`. It is an inequality, not an equation, because
an abort also moves a process past its vote without sending. The receive bounds are already in
`TypeOK` and stay true since the sent counters only grow. -/

namespace TlaExamples.Proofs.NbacgGuer01
open LeanFM.Inductive TlaExamples.NbacgGuer01

/-- A process past its initial vote. -/
def moved (p : Nat) : Bool := decide (2 ≤ p)

/-- The strengthened invariant. -/
structure Inv (N : Nat) (s : St) : Prop where
  pcLen : s.pc.length = N
  failLen : s.someFail.length = N
  pcLe : ∀ p ∈ s.pc, p ≤ 5
  sent : s.nSntYes + s.nSntNo + s.nSntYesF + s.nSntNoF ≤ s.pc.countP moved
  rYes : ∀ x ∈ s.nRcvdYes, x ≤ s.nSntYes + s.nSntYesF
  rNo : ∀ x ∈ s.nRcvdNo, x ≤ s.nSntNo + s.nSntNoF

theorem mem_choices {α} (opts : List α) : ∀ n l, l ∈ choices opts n → l.length = n ∧ ∀ x ∈ l, x ∈ opts
  | 0, l, h => by simp [choices] at h; simp [h]
  | n + 1, l, h => by
    simp only [choices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨l', hl', x, hx, rfl⟩ := h
    have := mem_choices opts n l' hl'
    refine ⟨by simp [this.1], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact this.2 y hy

theorem mem_set_le (l : List Nat) (i b : Nat) (h : ∀ x ∈ l, x ≤ b) (v : Nat) (hv : v ≤ b) :
    ∀ x ∈ l.set i v, x ≤ b := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

theorem mono (l : List Nat) (b c : Nat) (h : ∀ x ∈ l, x ≤ b) (hbc : b ≤ c) : ∀ x ∈ l, x ≤ c :=
  fun x hx => Nat.le_trans (h x hx) hbc

/-- Setting an entry of a list that is in range changes the count by the two entries. -/
theorem count_set (p : Nat → Bool) (l : List Nat) (i : Nat) (v : Nat) (h : i < l.length) :
    (l.set i v).countP p + (if p l[i]! then 1 else 0) = l.countP p + (if p v then 1 else 0) := by
  rw [List.countP_set h]
  have : l[i]! = l[i] := by simp [h]
  rw [this]
  split
  · have : 0 < l.countP p := List.countP_pos_iff.2 ⟨l[i], List.getElem_mem h, by assumption⟩
    split <;> omega
  · split <;> omega

theorem inv_init (N : Nat) : ∀ s ∈ (spec N).init, Inv N s := by
  intro s hs
  simp only [spec, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨pc, hpc, f, hf, rfl⟩ := hs
  have h1 := mem_choices _ N pc hpc
  have h2 := mem_choices _ N f hf
  refine ⟨h1.1, h2.1, fun p hp => ?_, ?_, ?_, ?_⟩
  · have := h1.2 p hp; simp at this; omega
  · simp
  · intro x hx; simp [List.eq_of_mem_replicate hx]
  · intro x hx; simp [List.eq_of_mem_replicate hx]

/-- Setting a process's location to `v ≥ 2` keeps the invariant's shape and adds at most one to the count. -/
theorem setPc (N : Nat) (s : St) (hs : Inv N s) (i v : Nat) (hi : i < N) (hv : 2 ≤ v) (hv5 : v ≤ 5) :
    (s.pc.set i v).length = N ∧ (∀ p ∈ s.pc.set i v, p ≤ 5) ∧
    s.pc.countP moved + (if moved s.pc[i]! then 0 else 1) = (s.pc.set i v).countP moved := by
  have hc := count_set moved s.pc i v (by rw [hs.pcLen]; exact hi)
  refine ⟨by simp [hs.pcLen], mem_set_le _ _ _ hs.pcLe _ hv5, ?_⟩
  have : moved v = true := by simp [moved, hv]
  rw [this] at hc
  split at hc <;> simp_all <;> omega

theorem inv_step (N : Nat) : ∀ a ∈ (spec N).actions, ∀ s, Inv N s → ∀ s' ∈ a.2 s, Inv N s' := by
  intro a ha s hs s' hs'
  have := hs.sent; have hrY := hs.rYes; have hrN := hs.rNo
  simp only [spec, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_flatMap, List.mem_range] at hs'
  · -- Crash
    obtain ⟨i, hi, h⟩ := hs'
    split at h
    · simp only [List.mem_singleton] at h; subst h
      rename_i hp
      obtain ⟨hl, h5, hc⟩ := setPc N s hs i 5 hi (by omega) (Nat.le_refl _)
      refine ⟨hl, hs.failLen, h5, ?_, ?_, ?_⟩ <;> dsimp only
      · generalize s.pc[i]! = p at hp hc
        rcases Nat.lt_or_ge p 2 with h2 | h2
        · have : moved p = false := by simp [moved]; omega
          rw [this] at hc; simp only [Bool.false_eq_true, reduceIte] at hc
          split <;> split <;> omega
        · have : moved p = true := by simp [moved]; omega
          rw [this] at hc; simp only [reduceIte] at hc
          split <;> split <;> omega
      · exact mono _ _ _ hrY (by split <;> omega)
      · exact mono _ _ _ hrN (by split <;> omega)
    · simp at h
  · -- Receive
    obtain ⟨i, hi, h⟩ := hs'
    split at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h <;>
        subst h
      · exact ⟨hs.pcLen, hs.failLen, hs.pcLe, hs.sent, mem_set_le _ _ _ hrY _ (by omega), hrN⟩
      · exact ⟨hs.pcLen, hs.failLen, hs.pcLe, hs.sent, hrY, mem_set_le _ _ _ hrN _ (by omega)⟩
      · exact hs
    · simp at h
  · obtain ⟨i, hi, h⟩ := hs'
    split at h
    · simp only [List.mem_singleton] at h; subst h
      rename_i hg
      obtain ⟨hl, h5, hc⟩ := setPc N s hs i 2 hi (by omega) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have : moved s.pc[i]! = false := by simp [moved, hg.1]
      rw [this] at hc; simp only [Bool.false_eq_true, reduceIte] at hc
      exact ⟨hl, hs.failLen, h5, by dsimp only; omega, mono _ _ _ hrY (by dsimp only; omega), hrN⟩
    · simp at h
  · obtain ⟨i, hi, h⟩ := hs'
    split at h
    · simp only [List.mem_singleton] at h; subst h
      rename_i hg
      obtain ⟨hl, h5, hc⟩ := setPc N s hs i 2 hi (by omega) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have : moved s.pc[i]! = false := by simp [moved, hg.1]
      rw [this] at hc; simp only [Bool.false_eq_true, reduceIte] at hc
      exact ⟨hl, hs.failLen, h5, by dsimp only; omega, hrY, mono _ _ _ hrN (by dsimp only; omega)⟩
    · simp at h
  all_goals first
    | (obtain ⟨i, hi, h⟩ := hs'
       split at h
       · simp only [List.mem_singleton] at h; subst h
         rename_i hg
         simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
         first
           | (obtain ⟨hl, h5, hc⟩ := setPc N s hs i 3 hi (by omega) (by omega)
              exact ⟨hl, hs.failLen, h5, by dsimp only; split at hc <;> omega, hrY, hrN⟩)
           | (obtain ⟨hl, h5, hc⟩ := setPc N s hs i 4 hi (by omega) (by omega)
              exact ⟨hl, hs.failLen, h5, by dsimp only; split at hc <;> omega, hrY, hrN⟩)
       · simp at h)
    | (split at hs' <;> simp only [List.mem_singleton, List.not_mem_nil] at hs'
       subst hs'; exact hs)

theorem inv_reachable (N : Nat) : ∀ s, (spec N).toSpec.Reachable s → Inv N s :=
  invariant _ _ (inv_init N) (inv_step N)

/-- nbacg_guer01.cfg (`N = 3`), for every `N`: `TypeOK` in every reachable state. -/
theorem nbacg_guer01_invariants (N : Nat) : ∀ s, (spec N).toSpec.Reachable s → typeOK N s = true := by
  intro s h
  have hs := inv_reachable N s h
  have hc : s.pc.countP moved ≤ N := hs.pcLen ▸ List.countP_le_length
  have := hs.sent
  simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, hs.rYes⟩, hs.rNo⟩, hs.pcLe⟩, hs.pcLen⟩, hs.failLen⟩

/-- info: 'TlaExamples.Proofs.NbacgGuer01.nbacg_guer01_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nbacg_guer01_invariants

end TlaExamples.Proofs.NbacgGuer01
