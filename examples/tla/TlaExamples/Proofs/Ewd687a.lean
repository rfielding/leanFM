import TlaExamples.Ewd687a

/-! # EWD687a: TypeOK and CountersConsistent proved

MCEWD687a.cfg checks four invariants of Dijkstra and Scholten's termination detection, over the
graph MCEWD687a.tla fixes (four processes, four edges) and under a state constraint (counters below
3). Two are proved here, for every reachable state of `spec` with *no* constraint, so for counters
of any size:

* `CountersConsistent`: on each edge, messages sent and not yet acknowledged are those received and
  not acknowledged, plus acknowledgements in flight, plus messages in flight. It is inductive with
  the lists' lengths (so each counter written is the one read): every step moves one unit between
  two of the four counters of one edge, and a decrement happens only on a positive counter (the
  one `RcvAck` decrements, `sentUnacked`, is at least the positive `acks` by the invariant itself).
* `TypeOK`: a process's up edge, when it has one, is one of its incoming edges, since `RcvMsg`
  sets it to the edge the message came in on and `SendAck` only clears it.

`TreeWithRoot` and `DT1Inv` are not proved: they are the algorithm's correctness (the up edges form
a tree rooted at the leader over the non-neutral processes), whose inductive argument is the
paper's, over the transliteration's bounded loop that follows parents. -/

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

end TlaExamples.Proofs.Ewd687a
