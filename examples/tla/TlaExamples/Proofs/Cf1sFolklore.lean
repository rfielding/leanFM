import TlaExamples.Cf1sFolklore

/-! # cf1s-folklore: the type invariant proved for any number of processes

cf1s_folklore.cfg (`N = 4`, `T = 1`, `F = 1`) has 2,057,174 states, too many for the search here,
so no model covers it; this proof does, and for every `n`, `t` and `f`. `specOf n t f` is the
transliteration with the three constants as parameters (`spec` is `specOf 4 1 1` by `rfl`).

`TypeOK` bounds each message counter by `N`, and is not inductive alone: nothing in it stops a
fifth `Propose`. The insight is a conservation law: the processes that have left their initial
location (`V0` or `V1`) are exactly the messages sent, `nSnt0 + nSnt1 + nSnt0F`, since `Propose`
moves one process and sends one message, a fault at `V0` moves one and counts one faulty `0`, and
every other step moves a process between non-initial locations. The count of a list of `n`
locations is at most `n`. Each receive counter is bounded by the messages it may receive
(`nRcvd0[i] ≤ nSnt0 + nSnt0F`, the guard of `Receive`), `nSnt1F` stays 0, and `nFaulty ≤ f` is
`Faulty`'s guard. -/

namespace TlaExamples.Proofs.Cf1sFolklore
open LeanFM.Inductive TlaExamples.Cf1sFolklore

/-- `spec` with `N`, `T` and `F` as parameters. -/
def specOf (n t f : Nat) : Search St where
  init := ((List.range n).foldl (fun acc _ => acc.flatMap fun l => [Loc.V0 :: l, Loc.V1 :: l]) [[]]).map fun pc =>
    ⟨0, 0, 0, 0, 0, pc, (List.range n).map fun _ => 0, (List.range n).map fun _ => 0⟩
  actions :=
    [("Receive", fun s => (List.range n).flatMap fun i =>
        (if s.nRcvd0[i]! < s.nSnt0 + s.nSnt0F then [{ s with nRcvd0 := s.nRcvd0.set i (s.nRcvd0[i]! + 1) }] else []) ++
        (if s.nRcvd1[i]! < s.nSnt1 + s.nSnt1F then [{ s with nRcvd1 := s.nRcvd1.set i (s.nRcvd1[i]! + 1) }] else [])),
     ("Propose", fun s => (List.range n).filterMap fun i => match s.pc[i]! with
        | .V0 => some { s with pc := s.pc.set i .S0, nSnt0 := s.nSnt0 + 1 }
        | .V1 => some { s with pc := s.pc.set i .S1, nSnt1 := s.nSnt1 + 1 }
        | _ => none),
     ("Decide", fun s => (List.range n).flatMap fun i =>
        let l := s.pc[i]!
        let r0 := s.nRcvd0[i]!
        let r1 := s.nRcvd1[i]!
        if (l = .S0 ∨ l = .S1) ∧ r0 + r1 ≥ n - t then
          (if r0 ≥ n - t then [{ s with pc := s.pc.set i .D0 }] else []) ++
          (if r1 ≥ n - t then [{ s with pc := s.pc.set i .D1 }] else []) ++
          (if r0 < n - t ∧ r1 < n - t ∧ l = .S0 then [{ s with pc := s.pc.set i .U0 }] else []) ++
          (if r0 < n - t ∧ r1 < n - t ∧ l = .S1 then [{ s with pc := s.pc.set i .U1 }] else [])
        else []),
     ("Faulty", fun s => (List.range n).filterMap fun i =>
        let l := s.pc[i]!
        if s.nFaulty < f ∧ l ≠ .BYZ ∧ l ≠ .V1 then
          some { s with pc := s.pc.set i .BYZ, nFaulty := s.nFaulty + 1,
                        nSnt0F := if l = .V0 then s.nSnt0F + 1 else s.nSnt0F }
        else none),
     ("Stutter", fun s => [s])]
  key := fun s => s!"{s.nSnt0}|{s.nSnt1}|{s.nSnt0F}|{s.nSnt1F}|{s.nFaulty}|{repr s.pc}|{s.nRcvd0}|{s.nRcvd1}"

theorem spec_eq : spec = specOf n t f := rfl

/-- A process has left its initial location. -/
def moved (l : Loc) : Bool := l != .V0 && l != .V1

@[simp] theorem moved_V0 : moved .V0 = false := rfl
@[simp] theorem moved_V1 : moved .V1 = false := rfl
@[simp] theorem moved_S0 : moved .S0 = true := rfl
@[simp] theorem moved_S1 : moved .S1 = true := rfl
@[simp] theorem moved_D0 : moved .D0 = true := rfl
@[simp] theorem moved_D1 : moved .D1 = true := rfl
@[simp] theorem moved_U0 : moved .U0 = true := rfl
@[simp] theorem moved_U1 : moved .U1 = true := rfl
@[simp] theorem moved_BYZ : moved .BYZ = true := rfl

/-- The strengthened invariant. -/
structure Inv (n f : Nat) (s : St) : Prop where
  len : s.pc.length = n
  moved : s.pc.countP moved = s.nSnt0 + s.nSnt1 + s.nSnt0F
  snt1F : s.nSnt1F = 0
  faulty : s.nFaulty ≤ f
  rcvd0 : ∀ x ∈ s.nRcvd0, x ≤ s.nSnt0 + s.nSnt0F
  rcvd1 : ∀ x ∈ s.nRcvd1, x ≤ s.nSnt1 + s.nSnt1F

theorem initial_pcs : ∀ (xs : List Nat) (acc : List (List Loc)) (m : Nat),
    (∀ l ∈ acc, l.length = m ∧ l.countP moved = 0) →
    ∀ l ∈ xs.foldl (fun acc _ => acc.flatMap fun l => [Loc.V0 :: l, Loc.V1 :: l]) acc,
      l.length = m + xs.length ∧ l.countP moved = 0
  | [], acc, m, h => by simpa using h
  | _ :: xs, acc, m, h => by
    intro l hl
    have := initial_pcs xs _ (m + 1) (by
      intro l hl
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨l', hl', rfl | rfl⟩ := hl <;>
        simp [(h l' hl').1, (h l' hl').2, moved]) l hl
    simp only [List.length_cons] at this ⊢
    omega

theorem mem_set_le (l : List Nat) (i b : Nat) (h : ∀ x ∈ l, x ≤ b) (v : Nat) (hv : v ≤ b) :
    ∀ x ∈ l.set i v, x ≤ b := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

theorem mono (l : List Nat) (b c : Nat) (h : ∀ x ∈ l, x ≤ b) (hbc : b ≤ c) : ∀ x ∈ l, x ≤ c :=
  fun x hx => Nat.le_trans (h x hx) hbc

/-- Setting a location of a list that is in range changes the count by the two locations. -/
theorem count_set (l : List Loc) (i : Nat) (v : Loc) (h : i < l.length) :
    (l.set i v).countP moved + (if moved l[i]! then 1 else 0) = l.countP moved + (if moved v then 1 else 0) := by
  rw [List.countP_set h]
  have : l[i]! = l[i] := by simp [h]
  rw [this]
  split
  · have : 0 < l.countP moved := List.countP_pos_iff.2 ⟨l[i], List.getElem_mem h, by assumption⟩
    split <;> omega
  · split <;> omega

theorem inv_init (n f : Nat) : ∀ s ∈ (specOf n t f).init, Inv n f s := by
  intro s hs
  simp only [specOf, List.mem_map] at hs
  obtain ⟨pc, hpc, rfl⟩ := hs
  have := initial_pcs _ [[]] 0 (by simp) pc hpc
  refine ⟨by simpa using this.1, by simpa using this.2, rfl, Nat.zero_le _, ?_, ?_⟩ <;>
    · intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.le_refl _

theorem inv_step (n t f : Nat) : ∀ a ∈ (specOf n t f).actions, ∀ s, Inv n f s → ∀ s' ∈ a.2 s, Inv n f s' := by
  intro a ha s hs s' hs'
  have hlen := hs.len; have hm := hs.moved; have h1F := hs.snt1F; have hf := hs.faulty
  simp only [specOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_append, List.mem_singleton] at hs'
  · -- Receive
    obtain ⟨i, hi, h⟩ := hs'
    rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h
    · exact ⟨hlen, hm, h1F, hf, mem_set_le _ _ _ hs.rcvd0 _ (by omega), hs.rcvd1⟩
    · exact ⟨hlen, hm, h1F, hf, hs.rcvd0, mem_set_le _ _ _ hs.rcvd1 _ (by omega)⟩
  · -- Propose
    obtain ⟨i, hi, h⟩ := hs'
    have hc := count_set s.pc i
    generalize hl : s.pc[i]! = l at h hc
    cases l <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · have := hc .S0 (by omega); simp at this
      exact ⟨by simp [hlen], by dsimp only; omega, h1F, hf, mono _ _ _ hs.rcvd0 (by dsimp only; omega), hs.rcvd1⟩
    · have := hc .S1 (by omega); simp at this
      exact ⟨by simp [hlen], by dsimp only; omega, h1F, hf, hs.rcvd0, mono _ _ _ hs.rcvd1 (by dsimp only; omega)⟩
  · -- Decide
    obtain ⟨i, hi, h⟩ := hs'
    have hc := count_set s.pc i
    generalize hl : s.pc[i]! = l at h hc
    split at h
    · rename_i hg
      have hS : moved l = true := by rcases hg.1 with h | h <;> simp [h]
      simp only [List.mem_append] at h
      rcases h with ((h | h) | h) | h <;> split at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h
      all_goals
        refine ⟨by simp [hlen], ?_, h1F, hf, hs.rcvd0, hs.rcvd1⟩
        dsimp only
      · have := hc .D0 (by omega); simp [hS] at this; omega
      · have := hc .D1 (by omega); simp [hS] at this; omega
      · have := hc .U0 (by omega); simp [hS] at this; omega
      · have := hc .U1 (by omega); simp [hS] at this; omega
    · simp at h
  · -- Faulty
    obtain ⟨i, hi, h⟩ := hs'
    have hc := count_set s.pc i .BYZ (by omega)
    generalize hl : s.pc[i]! = l at h hc
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    rename_i hg
    refine ⟨by simp [hlen], ?_, h1F, by dsimp only; omega, mono _ _ _ hs.rcvd0 (by dsimp only; split <;> omega), hs.rcvd1⟩
    dsimp only
    cases l <;> simp at hg hc ⊢ <;> omega
  · -- Stutter
    subst hs'; exact hs

theorem inv_reachable (n t f : Nat) : ∀ s, (specOf n t f).toSpec.Reachable s → Inv n f s :=
  invariant _ _ (inv_init n f) (inv_step n t f)

/-- cf1s_folklore.cfg (`N = 4`, `T = 1`, `F = 1`), for every `n`, `t` and `f`: `TypeOK` in
every reachable state of `specOf n t f`. -/
theorem Cf1sFolklore_invariants_all (n t f : Nat) : ∀ s, (specOf n t f).toSpec.Reachable s →
    s.nSnt0 ≤ n ∧ s.nSnt1 ≤ n ∧ s.nSnt0F ≤ n ∧ s.nSnt1F ≤ n ∧ s.nFaulty ≤ f ∧
      (∀ x ∈ s.nRcvd0, x ≤ n) ∧ (∀ x ∈ s.nRcvd1, x ≤ n) := by
  intro s h
  have hs := inv_reachable n t f s h
  have hc : s.pc.countP moved ≤ n := hs.len ▸ List.countP_le_length
  have := hs.moved; have := hs.snt1F
  exact ⟨by omega, by omega, by omega, by omega, hs.faulty, mono _ _ _ hs.rcvd0 (by omega),
    mono _ _ _ hs.rcvd1 (by omega)⟩

/-- cf1s_folklore.cfg: `TypeOK` in every reachable state of `spec` (2,057,174 states, which no
model here searches). -/
theorem cf1s_folklore_invariants : ∀ s, spec.toSpec.Reachable s → typeOK s = true := by
  intro s h
  have := Cf1sFolklore_invariants_all n t f s (spec_eq ▸ h)
  simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨this.1, this.2.1⟩, this.2.2.1⟩, this.2.2.2.1⟩, this.2.2.2.2.1⟩, this.2.2.2.2.2.1⟩,
    this.2.2.2.2.2.2⟩

/-- info: 'TlaExamples.Proofs.Cf1sFolklore.cf1s_folklore_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cf1s_folklore_invariants

end TlaExamples.Proofs.Cf1sFolklore
