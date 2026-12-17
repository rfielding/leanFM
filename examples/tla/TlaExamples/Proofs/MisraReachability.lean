import TlaExamples.MisraReachability

/-! # Misra's reachability algorithm: the invariants of both models, proved

What is proved, for the configs' graph (every node's successors are {n1, n2}, root n1, as TLC's
CHOOSE of ConnectedToSomeButNotAll fixes it):

* MCReachable.cfg: in every reachable state of `reachableSpec`, TypeOK, Inv1, Inv2, Inv3 and
  PartialCorrectness (`MCReachable_invariants`).
* MCParReach.cfg: in every reachable state of `parSpec` (two processes), Inv (`MCParReach_invariants`).

Both are for the configs' constants. Misra's own Inv1–Inv3 are stated over `ReachableFrom`, a loop to
a fixed point; on this graph it has a closed form (`reachableFrom_eq`: a nonempty set plus {n1, n2}),
so the invariants become facts about two 2-bit masks. The strengthening for Reachable (`P`): both
masks stay within {n1, n2}; once something is marked, marked ∪ vroot covers {n1, n2}; an empty vroot
means both are marked. For ParReach, each process's part (`Q`): its toVroot is empty outside "c",
and in "b" the node it took is still in vroot or already marked. The insight there is that another
process may remove that node from vroot, but only after marking it, so vroot ∪ marked never loses it
(`Q_drop`).

The how-to: facts about bit masks below 4 (a handful of values) are checked by `decide` as lemmas
(`P_mark`, `P_drop`, `drop_mem`, `mark_lt`), never the state space; the proof then follows each action
by hand, one process at a time. -/

namespace TlaExamples.Proofs.MisraReachability
open LeanFM.Inductive TlaExamples.MisraReachability

/-- With every node's successors {n1, n2}, what is reachable from a nonempty set is that set and n1, n2. -/
theorem reachableFrom_eq : ∀ S < 16, reachableFrom S = if S = 0 then 0 else S ||| 3 := by decide

theorem reachable_eq : reachable = 3 := by decide

/-- The strengthening, on the two masks: both within {n1, n2}; once anything is marked, marked and
vroot together cover {n1, n2}; an empty vroot means everything is marked. -/
def P (m r : Nat) : Bool := m < 4 && r < 4 && (m == 0 || m ||| r == 3) && (r != 0 || m == 3) && (m != 0 || r == 1)

/-- One step of the loop body keeps `P`: marking an unmarked `v` and adding its successors, or
dropping an already marked `v` from vroot. -/
theorem P_mark : ∀ m < 4, ∀ r < 4, ∀ v < 4, P m r = true ∧ mem v r = true ∧
    mem v m = false → P (m ||| bit v) (r ||| succ[v]!) = true := by decide
theorem P_drop : ∀ m < 4, ∀ r < 4, ∀ v < 4, P m r = true ∧ mem v r = true ∧
    mem v m = true → P m (r - bit v) = true := by decide

/-- The invariant of `Reachable`: `P` on the masks, and `Done` only with vroot empty. -/
def Inv (s : St) : Prop := P s.marked s.vroot = true ∧ (s.pc = "a" ∨ s.pc = "Done" ∧ s.vroot = 0)

theorem mem_elems {v S : Nat} (h : v ∈ elems S) : v < 4 ∧ mem v S = true := by
  simp only [elems, nodes, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨hv, hm⟩ := h
  exact ⟨by omega, hm⟩

theorem P_lt {m r : Nat} (h : P m r = true) : m < 4 ∧ r < 4 := by
  simp only [P, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem inv_reachable : ∀ s, reachableSpec.toSpec.Reachable s → Inv s := by
  apply invariant
  · simp [reachableSpec, Inv]; decide
  · simp only [reachableSpec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
    refine ⟨?_, ?_⟩
    · rintro ⟨m, r, pc⟩ ⟨hP, hpc⟩ t ht
      simp only at hP hpc ht
      have ⟨hm, hr⟩ := P_lt hP
      split at ht
      · simp at ht
      · split at ht
        · simp only [List.mem_map] at ht
          obtain ⟨v, hv, rfl⟩ := ht
          have ⟨hv4, hvr⟩ := mem_elems hv
          split
          · rename_i hvm
            exact ⟨P_mark m hm r hr v hv4 ⟨hP, hvr, by simpa using hvm⟩, by simp_all⟩
          · rename_i hvm
            exact ⟨P_drop m hm r hr v hv4 ⟨hP, hvr, by simpa using hvm⟩, by simp_all⟩
        · simp only [List.mem_singleton] at ht
          subst ht
          refine ⟨hP, Or.inr ⟨rfl, by simpa using ‹¬r ≠ 0›⟩⟩
    · rintro _ rfl s hs t ht
      dsimp only at ht
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht; exact hs
      · simp at ht

/-- The model's invariants hold wherever `P` does (decided over the sixteen pairs of 2-bit masks). -/
theorem invariants_of_P_a : ∀ m < 4, ∀ r < 4, P m r = true →
    ∀ q ∈ reachableInvariants, q.2 ⟨m, r, "a"⟩ = true := by decide
theorem invariants_of_P_done : ∀ m < 4, P m 0 = true →
    ∀ q ∈ reachableInvariants, q.2 ⟨m, 0, "Done"⟩ = true := by decide

/-- MCReachable.cfg: TypeOK, Inv1, Inv2, Inv3 and PartialCorrectness in every reachable state (the
config's graph). -/
theorem MCReachable_invariants : ∀ s, reachableSpec.toSpec.Reachable s → ∀ q ∈ reachableInvariants, q.2 s = true := by
  rintro ⟨m, r, pc⟩ hs
  obtain ⟨hP, hpc⟩ := inv_reachable _ hs
  simp only at hP hpc
  have ⟨hm, hr⟩ := P_lt hP
  rcases hpc with rfl | ⟨rfl, rfl⟩
  · exact invariants_of_P_a m hm r hr hP
  · exact invariants_of_P_done m hm hP

/-! ### ParReach -/

/-- One process's part of the invariant: its pc is a label, its u and toVroot are within {n1, n2},
toVroot is empty outside "c", and in "b" the node it took is in vroot or already marked. -/
def Q (m r : Nat) (pc : String) (u t : Nat) : Prop :=
  (pc = "a" ∨ pc = "b" ∨ pc = "c" ∨ pc = "Done") ∧ u < 4 ∧ t < 4 ∧
  (pc = "a" ∨ pc = "b" ∨ pc = "Done" → t = 0) ∧ (pc = "b" → mem u (r ||| m) = true)

def PInv (s : PSt) : Prop :=
  s.marked < 4 ∧ s.vroot < 4 ∧ ∃ p0 p1 u0 u1 t0 t1, s.pc = [p0, p1] ∧ s.u = [u0, u1] ∧ s.toVroot = [t0, t1] ∧
    Q s.marked s.vroot p0 u0 t0 ∧ Q s.marked s.vroot p1 u1 t1

theorem mem_or {u a b : Nat} : mem u (a ||| b) = (mem u a || mem u b) := by simp [mem, Nat.testBit_or]

/-- Marking, or adding to vroot, keeps every process's part: vroot ∪ marked only grows. -/
theorem Q_mark {m r u t v : Nat} {pc : String} (h : Q m r pc u t) : Q (m ||| bit v) r pc u t := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, c, d, fun hb => by have := e hb; simp only [mem_or, Bool.or_eq_true] at this ⊢; rcases this with h | h <;> simp [h]⟩
theorem Q_add {m r u t w : Nat} {pc : String} (h : Q m r pc u t) : Q m (r ||| bit w) pc u t := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, c, d, fun hb => by have := e hb; simp only [mem_or, Bool.or_eq_true] at this ⊢; rcases this with h | h <;> simp [h]⟩

set_option synthInstance.maxSize 1024 in
theorem drop_mem : ∀ m < 4, ∀ r < 4, ∀ u < 4, ∀ v < 4,
    mem u (r ||| m) = true ∧ mem v m = true → mem u ((r - (r &&& bit v)) ||| m) = true := by decide
/-- Dropping an already marked node from vroot keeps every process's part. -/
theorem Q_drop {m r u t v : Nat} {pc : String} (hm : m < 4) (hr : r < 4) (hv : v < 4) (hvm : mem v m = true)
    (h : Q m r pc u t) : Q m (r - (r &&& bit v)) pc u t := by
  obtain ⟨a, b, c, d, e⟩ := h
  exact ⟨a, b, c, d, fun hb => drop_mem m hm r hr u b v hv ⟨e hb, hvm⟩⟩

theorem mark_lt : ∀ m < 4, ∀ r < 4, ∀ u < 4, mem u (r ||| m) = true → m ||| bit u < 4 := by decide
theorem add_lt : ∀ r < 4, ∀ t < 4, ∀ w < 4, mem w t = true → r ||| bit w < 4 := by decide
theorem succ_eq : ∀ u < 4, succ[u]?.getD 0 = 3 := by decide

theorem Q_a_b {m r u t v : Nat} (h : Q m r "a" u t) (hv : v < 4) (hvr : mem v r = true) : Q m r "b" v t := by
  obtain ⟨-, -, c, d, -⟩ := h
  exact ⟨by simp, hv, c, fun _ => d (by simp), fun _ => by simp [mem_or, hvr]⟩
theorem Q_a_done {m r u t : Nat} (h : Q m r "a" u t) : Q m r "Done" u t := by
  obtain ⟨-, b, c, d, -⟩ := h
  exact ⟨by simp, b, c, fun _ => d (by simp), by simp⟩
theorem Q_b_c {m r u t m' : Nat} (h : Q m r "b" u t) : Q m' r "c" u 3 := by
  obtain ⟨-, b, -, -, -⟩ := h
  exact ⟨by simp, b, by decide, by simp, by simp⟩
theorem Q_b_a {m r u t m' r' : Nat} (h : Q m r "b" u t) : Q m' r' "a" u t := by
  obtain ⟨-, b, c, d, -⟩ := h
  exact ⟨by simp, b, c, fun _ => d (by simp), by simp⟩
theorem Q_c_a {m r u : Nat} (h : Q m r "c" u 0) : Q m r "a" u 0 := by
  obtain ⟨-, b, c, -, -⟩ := h
  exact ⟨by simp, b, c, fun _ => rfl, by simp⟩
theorem Q_c_c {m r u t r' x : Nat} (h : Q m r "c" u t) : Q m r' "c" u (t - x) := by
  obtain ⟨-, b, c, -, -⟩ := h
  exact ⟨by simp, b, by omega, by simp, by simp⟩

theorem parInv_reachable : ∀ s, parSpec.toSpec.Reachable s → PInv s := by
  apply invariant
  · simp only [parSpec, List.mem_singleton, forall_eq]
    exact ⟨by decide, by decide, _, _, _, _, _, _, rfl, rfl, rfl, by simp [Q, root], by simp [Q, root]⟩
  · simp only [parSpec, procs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      rintro ⟨m, r, pc, u, tv⟩ ⟨hm, hr, p0, p1, u0, u1, t0, t1, hpc, hu, ht', q0, q1⟩ t ht
      simp only at hpc hu ht' hm hr q0 q1
      subst hpc hu ht'
    all_goals simp only [List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, List.getElem!_cons_zero, List.getElem!_cons_succ, List.set_cons_zero,
      List.set_cons_succ, ne_eq, ite_not, List.mem_ite_nil_right] at ht
    · -- a: take a node of vroot, or finish when vroot is empty
      rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;> split at ht <;>
        simp only [List.mem_singleton, List.mem_map] at ht
      · subst ht; exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, Q_a_done q0, q1⟩
      · obtain ⟨v, hv, rfl⟩ := ht
        have ⟨hv4, hvr⟩ := mem_elems hv
        exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, Q_a_b q0 hv4 hvr, q1⟩
      · subst ht; exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, q0, Q_a_done q1⟩
      · obtain ⟨v, hv, rfl⟩ := ht
        have ⟨hv4, hvr⟩ := mem_elems hv
        exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, q0, Q_a_b q1 hv4 hvr⟩
    · -- b: mark the node taken and remember its successors, or drop it from vroot if already marked
      rcases ht with ht | ht <;> split at ht <;> (try simp at ht) <;> split at ht <;>
        simp only [Option.some.injEq] at ht <;> subst ht <;> rename_i hb hmem <;> subst hb
      · have hmem' := q0.2.2.2.2 rfl
        have hlt := mark_lt m hm r hr u0 q0.2.1 hmem'
        exact ⟨hlt, hr, _, _, _, _, _, _, rfl, rfl, rfl, by rw [succ_eq u0 q0.2.1]; exact Q_b_c q0, Q_mark q1⟩
      · simp at hmem
        exact ⟨hm, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr, _, _, _, _, _, _, rfl, rfl, rfl, Q_b_a q0,
          Q_drop hm hr q0.2.1 hmem q1⟩
      · have hmem' := q1.2.2.2.2 rfl
        have hlt := mark_lt m hm r hr u1 q1.2.1 hmem'
        exact ⟨hlt, hr, _, _, _, _, _, _, rfl, rfl, rfl, Q_mark q0, by rw [succ_eq u1 q1.2.1]; exact Q_b_c q1⟩
      · simp at hmem
        exact ⟨hm, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr, _, _, _, _, _, _, rfl, rfl, rfl,
          Q_drop hm hr q1.2.1 hmem q0, Q_b_a q1⟩
    · -- c: add one of the remembered successors to vroot, or go back to a when none is left
      rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;> split at ht <;>
        simp only [List.mem_singleton, List.mem_map] at ht
      · subst ht; subst_vars; exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, Q_c_a q0, q1⟩
      · obtain ⟨w, hw, rfl⟩ := ht
        have ⟨hw4, hwt⟩ := mem_elems hw
        exact ⟨hm, add_lt r hr t0 q0.2.2.1 w hw4 hwt, _, _, _, _, _, _, rfl, rfl, rfl, Q_c_c q0, Q_add q1⟩
      · subst ht; subst_vars; exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, q0, Q_c_a q1⟩
      · obtain ⟨w, hw, rfl⟩ := ht
        have ⟨hw4, hwt⟩ := mem_elems hw
        exact ⟨hm, add_lt r hr t1 q1.2.2.1 w hw4 hwt, _, _, _, _, _, _, rfl, rfl, rfl, Q_add q0, Q_c_c q1⟩
    · -- Terminating
      obtain ⟨-, rfl⟩ := ht
      exact ⟨hm, hr, _, _, _, _, _, _, rfl, rfl, rfl, q0, q1⟩

/-- MCParReach.cfg: Inv in every reachable state (the config's graph and two processes). -/
theorem MCParReach_invariants : ∀ s, parSpec.toSpec.Reachable s → parInv s = true := by
  intro s hs
  obtain ⟨hm, hr, p0, p1, u0, u1, t0, t1, hpc, hu, ht, ⟨a0, b0, c0, d0, e0⟩, ⟨a1, b1, c1, d1, e1⟩⟩ :=
    parInv_reachable s hs
  simp only [parInv, hpc, hu, ht, procs, List.all_cons, List.all_nil, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases a0 with rfl | rfl | rfl | rfl <;> rcases a1 with rfl | rfl | rfl | rfl <;>
    simp_all [mem_or] <;> omega

/-- info: 'TlaExamples.Proofs.MisraReachability.MCReachable_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCReachable_invariants
/-- info: 'TlaExamples.Proofs.MisraReachability.MCParReach_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCParReach_invariants

end TlaExamples.Proofs.MisraReachability
