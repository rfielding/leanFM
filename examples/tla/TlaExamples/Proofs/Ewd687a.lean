import TlaExamples.Ewd687a
import Lean

/-! # EWD687a: all four invariants proved, for counters of any size

MCEWD687a.cfg checks four invariants of Dijkstra and Scholten's termination detection, over the
graph MCEWD687a.tla fixes (four processes, four edges) and under a state constraint (counters below
3). All four are proved here, for every reachable state of `spec` with *no* constraint, so for
counters of any size:

* `CountersConsistent`: on each edge, messages sent and not yet acknowledged are those received and
  not acknowledged, plus acknowledgements in flight, plus messages in flight. It is inductive with
  the lists' lengths (so each counter written is the one read): every step moves one unit between
  two of the four counters of one edge, and a decrement happens only on a positive counter (the
  one `RcvAck` decrements, `sentUnacked`, is at least the positive `acks` by the invariant itself).
* `TypeOK`: a process's up edge, when it has one, is one of its incoming edges, since `RcvMsg`
  sets it to the edge the message came in on and `SendAck` only clears it.

* `TreeWithRoot` and `DT1Inv` (`MCEWD687a_TreeWithRoot_DT1Inv`): the up edges form a tree rooted at
  the leader over the non-neutral processes, and a neutral leader means every process is neutral. The
  strengthening (`J`) is Dijkstra and Scholten's: a process's up edge carries a message it has received
  and not yet acknowledged, so its parent's counter of unacknowledged messages on that edge is positive
  (by `CountersConsistent`) and the parent is not neutral; a process that is not neutral has an up edge,
  since it takes one when engaged from neutral and drops it only on becoming neutral; and processes 1 and
  2, which have edges both ways, are not each other's parent, since whichever was engaged second found
  the other not neutral. Following parents from any non-neutral process then reaches the leader, the
  only process without an up edge that can be non-neutral. Over the fixed graph each list has four
  entries, so the proof names them (`len4`) and each step's obligations are linear arithmetic over the
  counters (`k_step`); the tree is checked for each of the twelve combinations of up edges. -/

namespace TlaExamples.Proofs.Ewd687a
open LeanFM.Inductive TlaExamples.Ewd687a

theorem getElem!_set {α} [Inhabited α] (l : List α) (i j : Nat) (v : α) (h : i < l.length) :
    (l.set i v)[j]! = if i = j then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> simp_all

theorem mem_inEdges {e p : Nat} (h : e ∈ inEdges p) : e < 4 ∧ edges[e]!.2 = p := by
  simp only [inEdges, eids, List.mem_filter, List.mem_range, beq_iff_eq] at h
  exact ⟨by simpa [edges] using h.1, h.2⟩

theorem mem_outEdges {e p : Nat} (h : e ∈ outEdges p) : e < 4 := by
  simp only [outEdges, eids, List.mem_filter, List.mem_range] at h
  simpa [edges] using h.1

/-- The strengthened invariant. -/
structure Inv (s : St) : Prop where
  lenS : s.sentUnacked.length = 4
  lenR : s.rcvdUnacked.length = 4
  lenM : s.msgs.length = 4
  lenA : s.acks.length = 4
  up : ∀ p e : Nat, s.upEdge[p]! = some e → edges[e]!.2 = p
  cc : ∀ e < 4, s.sentUnacked[e]! = s.rcvdUnacked[e]! + s.acks[e]! + s.msgs[e]!

theorem inc_len (l : List Nat) (e : Nat) : (inc l e).length = l.length := by simp [inc]
theorem dec_len (l : List Nat) (e : Nat) : (dec l e).length = l.length := by simp [dec]
theorem inc_get (l : List Nat) (e d : Nat) (h : e < l.length) :
    (inc l e)[d]! = if e = d then l[e]! + 1 else l[d]! := getElem!_set _ _ _ _ h
theorem dec_get (l : List Nat) (e d : Nat) (h : e < l.length) :
    (dec l e)[d]! = if e = d then l[e]! - 1 else l[d]! := getElem!_set _ _ _ _ h

/-- Clearing an up edge or setting it to an incoming edge keeps `up`. -/
theorem up_set (u : List (Option Nat)) (p : Nat) (v : Option Nat)
    (hu : ∀ q e : Nat, u[q]! = some e → edges[e]!.2 = q) (hv : ∀ e : Nat, v = some e → edges[e]!.2 = p) :
    ∀ q e : Nat, (u.set p v)[q]! = some e → edges[e]!.2 = q := by
  intro q e h
  by_cases hp : p < u.length
  · rw [getElem!_set _ _ _ _ hp] at h
    split at h
    · rename_i hpq; subst hpq; exact hv e h
    · exact hu q e h
  · rw [List.set_eq_of_length_le (by omega)] at h; exact hu q e h

theorem inv_step : ∀ a ∈ spec.actions, ∀ s, Inv s → ∀ t ∈ a.2 s, Inv t := by
  intro a ha s hs t ht
  have cc := hs.cc
  simp only [spec, actions, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_flatMap, List.mem_filterMap] at ht
  · -- SendMsg
    obtain ⟨p, _, h⟩ := ht
    split at h
    · simp at h
    · simp only [List.mem_map] at h
      obtain ⟨e, he, rfl⟩ := h
      have he := mem_outEdges he
      refine ⟨by simp [inc_len, hs.lenS], hs.lenR, by simp [inc_len, hs.lenM], hs.lenA, hs.up, ?_⟩
      intro d hd
      have := cc d hd
      simp only [inc_get _ _ _ (show e < s.sentUnacked.length by rw [hs.lenS]; exact he),
        inc_get _ _ _ (show e < s.msgs.length by rw [hs.lenM]; exact he)]
      split <;> subst_vars <;> omega
  · -- SendAck
    obtain ⟨p, _, e, he, h⟩ := ht
    have ⟨he4, hep⟩ := mem_inEdges he
    split at h
    · simp at h
    · rename_i hok
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [Option.some.injEq] at h; subst h
      refine ⟨hs.lenS, by simp [dec_len, hs.lenR], hs.lenM, by simp [inc_len, hs.lenA], ?_, ?_⟩
      · dsimp only; split
        · exact up_set _ _ _ hs.up (by simp)
        · exact hs.up
      · intro d hd
        have := cc d hd
        dsimp only
        simp only [dec_get _ _ _ (show e < s.rcvdUnacked.length by rw [hs.lenR]; exact he4),
          inc_get _ _ _ (show e < s.acks.length by rw [hs.lenA]; exact he4)]
        split <;> subst_vars <;> omega
  · -- RcvMsg
    obtain ⟨p, _, e, he, h⟩ := ht
    have ⟨he4, hep⟩ := mem_inEdges he
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hpos
      refine ⟨hs.lenS, by simp [inc_len, hs.lenR], by simp [dec_len, hs.lenM], hs.lenA, ?_, ?_⟩
      · dsimp only; split
        · exact up_set _ _ _ hs.up (by intro e' h'; simp only [Option.some.injEq] at h'; subst h'; exact hep)
        · exact hs.up
      · intro d hd
        have := cc d hd
        dsimp only
        simp only [dec_get _ _ _ (show e < s.msgs.length by rw [hs.lenM]; exact he4),
          inc_get _ _ _ (show e < s.rcvdUnacked.length by rw [hs.lenR]; exact he4)]
        split <;> subst_vars <;> omega
    · simp at h
  · -- RcvAck
    obtain ⟨p, _, e, he, h⟩ := ht
    have he4 := mem_outEdges he
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i hpos
      have := cc e he4
      refine ⟨by simp [dec_len, hs.lenS], hs.lenR, hs.lenM, by simp [dec_len, hs.lenA], hs.up, ?_⟩
      intro d hd
      have := cc d hd
      dsimp only
      simp only [dec_get _ _ _ (show e < s.acks.length by rw [hs.lenA]; exact he4),
        dec_get _ _ _ (show e < s.sentUnacked.length by rw [hs.lenS]; exact he4)]
      split <;> subst_vars <;> omega
    · simp at h
  · -- Idle
    obtain ⟨p, _, h⟩ := ht
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨hs.lenS, hs.lenR, hs.lenM, hs.lenA, hs.up, hs.cc⟩
    · simp at h

theorem inv_reachable : ∀ s, spec.toSpec.Reachable s → Inv s := by
  apply invariant
  · intro s hs
    simp only [spec, List.mem_singleton] at hs; subst hs
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro p e h
      have : p < 4 ∨ 4 ≤ p := by omega
      rcases this with h4 | h4
      · have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp at h
      · have : ([none, none, none, none] : List (Option Nat))[p]? = none :=
          List.getElem?_eq_none (by simpa using h4)
        simp [List.getElem!_eq_getElem?_getD, this] at h
    · intro e he
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
  · exact inv_step

/-- MCEWD687a.cfg, two of its four invariants: `TypeOK` and `CountersConsistent` in every
reachable state, with no state constraint. -/
theorem MCEWD687a_TypeOK_CountersConsistent : ∀ s, spec.toSpec.Reachable s →
    typeOK s = true ∧ countersConsistent s = true := by
  intro s h
  have hs := inv_reachable s h
  constructor
  · simp only [typeOK, List.all_eq_true]
    intro p _
    cases hu : s.upEdge[p]! with
    | none => simp
    | some e =>
      have := hs.up p e hu
      simp only [Bool.or_eq_true, beq_iff_eq, this, or_true]
  · simp only [countersConsistent, List.all_eq_true, beq_iff_eq]
    intro e he
    exact hs.cc e (by simpa [eids, edges] using he)

/-- info: 'TlaExamples.Proofs.Ewd687a.MCEWD687a_TypeOK_CountersConsistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MCEWD687a_TypeOK_CountersConsistent

/-! ## The tree: TreeWithRoot and DT1Inv -/

theorem len4 {α} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- The tree's invariant over the fixed graph: the leader has no up edge; a process's up edge is one
of its incoming edges with a message received and not yet acknowledged; a process that is not neutral
has an up edge; and processes 1 and 2 are not each other's parent. -/
def J (s : St) : Prop :=
  s.upEdge[0]! = none ∧
  (s.upEdge[1]! = none ∨ (s.upEdge[1]! = some 0 ∧ 1 ≤ s.rcvdUnacked[0]!) ∨
    (s.upEdge[1]! = some 2 ∧ 1 ≤ s.rcvdUnacked[2]!)) ∧
  (s.upEdge[2]! = none ∨ (s.upEdge[2]! = some 1 ∧ 1 ≤ s.rcvdUnacked[1]!)) ∧
  (s.upEdge[3]! = none ∨ (s.upEdge[3]! = some 3 ∧ 1 ≤ s.rcvdUnacked[3]!)) ∧
  (neutral s 1 = false → s.upEdge[1]! ≠ none) ∧
  (neutral s 2 = false → s.upEdge[2]! ≠ none) ∧
  (neutral s 3 = false → s.upEdge[3]! ≠ none) ∧
  ¬(s.upEdge[1]! = some 2 ∧ s.upEdge[2]! = some 1)

open Lean Elab Tactic Meta in
/-- Take apart every hypothesis that is an `∃`, an `∧` or an `∨`, one goal per case. -/
partial def splitHyps (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Exists || ty.isAppOf ``And || ty.isAppOf ``Or then
      let subgoals ← g.cases d.fvarId
      return (← subgoals.toList.mapM fun s => splitHyps s.mvarId).flatten
  return [g]

open Lean Elab Tactic in
elab "split_hyps" : tactic => do
  let gs ← (← getMainGoal).withContext do splitHyps (← getMainGoal)
  replaceMainGoal gs

theorem in0 : inEdges 0 = [] := rfl
theorem in1 : inEdges 1 = [0, 2] := rfl
theorem in2 : inEdges 2 = [1] := rfl
theorem in3 : inEdges 3 = [3] := rfl
theorem out0 : outEdges 0 = [0] := rfl
theorem out1 : outEdges 1 = [1] := rfl
theorem out2 : outEdges 2 = [2, 3] := rfl
theorem out3 : outEdges 3 = [] := rfl

structure K (s : St) : Prop where
  inv : Inv s
  lenAct : s.active.length = 4
  lenUp : s.upEdge.length = 4
  j : J s

set_option maxHeartbeats 4000000 in
theorem k_step : ∀ a ∈ spec.actions, ∀ s, K s → ∀ t ∈ a.2 s, K t := by
  intro a ha s hs t ht
  have hinv := inv_step a ha s hs.inv t ht
  obtain ⟨act, su, ru, up, ms, ak⟩ := s
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 act hs.lenAct
  obtain ⟨s0, s1, s2, s3, rfl⟩ := len4 su hs.inv.lenS
  obtain ⟨r0, r1, r2, r3, rfl⟩ := len4 ru hs.inv.lenR
  obtain ⟨u0, u1, u2, u3, rfl⟩ := len4 up hs.lenUp
  obtain ⟨m0, m1, m2, m3, rfl⟩ := len4 ms hs.inv.lenM
  obtain ⟨k0, k1, k2, k3, rfl⟩ := len4 ak hs.inv.lenA
  have cc := hs.inv.cc
  have c0 := cc 0 (by omega); have c1 := cc 1 (by omega); have c2 := cc 2 (by omega); have c3 := cc 3 (by omega)
  have hj := hs.j
  simp [J, neutral, in1, in2, in3, out1, out2, out3] at hj c0 c1 c2 c3
  simp only [spec, actions, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp [procs, in0, in1, in2, in3, out0, out1, out2, out3, inc, dec, neutral] at ht
  all_goals (revert hj; split_hyps)
  all_goals intro hj
  all_goals subst_vars
  all_goals refine ⟨hinv, by simp, by first | rfl | (split <;> rfl), ?_⟩
  all_goals (try split) <;> simp [J, neutral, in1, in2, in3, out1, out2, out3]
  all_goals (first | grind | (simp_all; done) | omega)

theorem k_reachable : ∀ s, spec.toSpec.Reachable s → K s := by
  apply invariant
  · intro s hs
    have hinv := inv_reachable s (LeanFM.Refinement.Spec.Reachable.init hs)
    simp only [spec, List.mem_singleton] at hs; subst hs
    exact ⟨hinv, rfl, rfl, by simp [J, neutral, in1, in2, in3, out1, out2, out3, procs, leader]⟩
  · exact k_step

theorem tree_dt1 (s : St) (hs : K s) : treeWithRoot s = true ∧ dt1Inv s = true := by
  obtain ⟨act, su, ru, up, ms, ak⟩ := s
  obtain ⟨a0, a1, a2, a3, rfl⟩ := len4 act hs.lenAct
  obtain ⟨s0, s1, s2, s3, rfl⟩ := len4 su hs.inv.lenS
  obtain ⟨r0, r1, r2, r3, rfl⟩ := len4 ru hs.inv.lenR
  obtain ⟨u0, u1, u2, u3, rfl⟩ := len4 up hs.lenUp
  obtain ⟨m0, m1, m2, m3, rfl⟩ := len4 ms hs.inv.lenM
  obtain ⟨k0, k1, k2, k3, rfl⟩ := len4 ak hs.inv.lenA
  have cc := hs.inv.cc
  have c0 := cc 0 (by omega); have c1 := cc 1 (by omega); have c2 := cc 2 (by omega); have c3 := cc 3 (by omega)
  have hj := hs.j
  simp [J, neutral, in1, in2, in3, out1, out2, out3] at hj c0 c1 c2 c3
  obtain ⟨rfl, h1, h2, h3, n1, n2, n3, hc⟩ := hj
  rcases h1 with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with rfl | ⟨rfl, _⟩ <;> rcases h3 with rfl | ⟨rfl, _⟩
  all_goals simp [treeWithRoot, dt1Inv, parent, neutral, procs, leader, edges, in1, in2, in3, out0, out1, out2, out3, List.range', List.forIn_cons, List.forIn_nil]
  all_goals (first | omega | grind | (simp_all; done))

#guard_msgs (drop info) in
/-- MCEWD687a.cfg, its other two invariants: `TreeWithRoot` and `DT1Inv` in every reachable state, with
no state constraint. -/
theorem MCEWD687a_TreeWithRoot_DT1Inv : ∀ s, spec.toSpec.Reachable s →
    treeWithRoot s = true ∧ dt1Inv s = true :=
  fun s h => tree_dt1 s (k_reachable s h)
/-- info: 'TlaExamples.Proofs.Ewd687a.MCEWD687a_TreeWithRoot_DT1Inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCEWD687a_TreeWithRoot_DT1Inv

end TlaExamples.Proofs.Ewd687a
