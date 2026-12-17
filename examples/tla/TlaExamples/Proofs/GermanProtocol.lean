import TlaExamples.GermanProtocol
import LeanFM.InductiveTactic

/-! # German's cache coherence protocol: `Coherence` from a per-node invariant

`MCGermanControl.cfg` checks `TypeOK` and `Coherence` (no node exclusive while another holds a copy)
with two nodes; `MCGermanCMPWithMutex.cfg` adds the abstract "other" node of the CMP method and checks
`Lemma_1` too. Both are proved here for the two nodes the models fix.

Coherence is far from inductive. The strengthening is one invariant per node (`NodeInv`), relating
its cache and channels to its bit in the directory (`shrSet`), to `invSet`, and to the home's
`exGntd` and `curCmd`: a node in `S` or `E`, or with a grant in flight, is a sharer; an exclusive
copy or grant means `exGntd`; a shared grant means not; an invalidation (`Inv` or `InvAck`) in
flight means the home is still serving the request that sent it. To these one global fact: while
`exGntd` holds there is at most one sharer, and that sharer is the exclusive holder (`holder`). Then
`Coherence` follows (an exclusive copy means `exGntd`, and two sharers contradict it), and so does
`Lemma_1`. `holder` is what the CMP abstraction needs: its `ABS_RecvInvAck` clears `exGntd` only when
no node is exclusive, so no invalidation for the exclusive copy can be left in flight.

Method: the state is written as its two nodes' fields (`cache = [c0, c1]` and so on), each action is
one lemma, `simp` computes the successor and `grind` checks each field of the invariant. Keep the
node invariants packed while `houdini_destruct` takes the step apart (their disjunctions, split, make
thousands of cases and exhaust memory); unpack them only for `grind`. `MCGermanData.cfg` (data values
and its seven invariants) is not proved here. -/

namespace TlaExamples.Proofs.GermanProtocol
set_option linter.unusedSimpArgs false
open LeanFM.Inductive TlaExamples.GermanProtocol

/-- What one node's cache, channels and directory bits say, given the home's `exGntd` and `curCmd`. -/
structure NodeInv (c a b d : String) (v h x : Bool) (cmd : String) : Prop where
  cache : c = "I" ∨ c = "S" ∨ c = "E"
  ch1 : a = "Empty" ∨ a = "ReqS" ∨ a = "ReqE"
  ch2 : b = "Empty" ∨ b = "Inv" ∨ b = "GntS" ∨ b = "GntE"
  ch3 : d = "Empty" ∨ d = "InvAck"
  shared : c = "S" → h = true
  excl : c = "E" → h = true ∧ x = true
  gntS : b = "GntS" → h = true ∧ x = false
  gntE : b = "GntE" → h = true ∧ x = true
  inv : b = "Inv" → h = true ∧ v = false ∧ d = "Empty" ∧ (cmd = "ReqE" ∨ (cmd = "ReqS" ∧ x = true))
  invAck : d = "InvAck" → h = true ∧ v = false ∧ b = "Empty" ∧ c = "I" ∧
    (cmd = "ReqE" ∨ (cmd = "ReqS" ∧ x = true))
  invSet : v = true → h = true
  holder : x = true → h = true → c = "E" ∨ b = "GntE" ∨ d = "InvAck"

/-- The protocol's state for two nodes, each node's invariant, at most one sharer while exclusive is
granted, and the home's command and pointer typed. -/
def Inv (cmp : Bool) (s : St) : Prop :=
  ∃ c0 c1 a0 a1 b0 b1 d0 d1 : String, ∃ v0 v1 h0 h1 : Bool,
    s.cache = [c0, c1] ∧ s.chan1 = [a0, a1] ∧ s.chan2 = [b0, b1] ∧ s.chan3 = [d0, d1] ∧
    s.invSet = [v0, v1] ∧ s.shrSet = [h0, h1] ∧
    NodeInv c0 a0 b0 d0 v0 h0 s.exGntd s.curCmd ∧ NodeInv c1 a1 b1 d1 v1 h1 s.exGntd s.curCmd ∧
    (s.exGntd = true → ¬ (h0 = true ∧ h1 = true)) ∧
    (s.curCmd = "Empty" ∨ s.curCmd = "ReqS" ∨ s.curCmd = "ReqE") ∧
    (s.curPtr = 0 ∨ s.curPtr = 1 ∨ s.curPtr = noNode ∨ (cmp = true ∧ s.curPtr = other))

set_option maxHeartbeats 0 in
/-- `SendReq` keeps the invariant. -/
theorem step_SendReq (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[0]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `RecvReq` keeps the invariant. -/
theorem step_RecvReq (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[1]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `SendInv` keeps the invariant. -/
theorem step_SendInv (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[2]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `SendInvAck` keeps the invariant. -/
theorem step_SendInvAck (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[3]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `RecvInvAck` keeps the invariant. -/
theorem step_RecvInvAck (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[4]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `SendGnt` keeps the invariant. -/
theorem step_SendGnt (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[5]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- `RecvGnt` keeps the invariant. -/
theorem step_RecvGnt (cmp : Bool) (s : St) (hs : Inv cmp s) (n : String) (f : St → Nat → List St)
    (hf : nodeActions[6]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), Inv cmp t := by
  intro t ht
  simp only [nodeActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [nodeActions, nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals
    simp at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

set_option maxHeartbeats 0 in
/-- The abstract node's actions keep the invariant. -/
theorem step_abs (s : St) (hs : Inv true s) : ∀ a ∈ absActions, ∀ t ∈ a.2 s, Inv true t := by
  intro a ha t ht
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  simp only [absActions, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  all_goals
    simp [nodes] at ht
    houdini_destruct
  all_goals
    cases n0; cases n1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind) | grind

theorem inv_step (cmp : Bool) : ∀ a ∈ (spec cmp).actions, ∀ s, Inv cmp s → ∀ t ∈ a.2 s, Inv cmp t := by
  intro a ha s hs t ht
  simp only [spec, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨⟨n, f⟩, hf, rfl⟩ | ha
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hf
    match k, hk with
    | 0, hk => exact step_SendReq cmp s hs n f hk t ht
    | 1, hk => exact step_RecvReq cmp s hs n f hk t ht
    | 2, hk => exact step_SendInv cmp s hs n f hk t ht
    | 3, hk => exact step_SendInvAck cmp s hs n f hk t ht
    | 4, hk => exact step_RecvInvAck cmp s hs n f hk t ht
    | 5, hk => exact step_SendGnt cmp s hs n f hk t ht
    | 6, hk => exact step_RecvGnt cmp s hs n f hk t ht
    | k + 7, hk => simp [nodeActions] at hk
  · cases cmp
    · simp at ha
    · simp only [ite_true] at ha; exact step_abs s hs a ha t ht

theorem inv_init (cmp : Bool) : ∀ s ∈ (spec cmp).init, Inv cmp s := by
  simp only [spec, List.mem_singleton]
  rintro s rfl
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (constructor <;> simp) | simp [init, noNode]

/-- What the invariant gives, for both configs. -/
theorem consequences (cmp : Bool) (s : St) (h : Inv cmp s) :
    typeOK cmp s = true ∧ coherenceOf s.cache = true ∧ lemma1 s = true := by
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, v0, v1, h0, h1, hc, ha1, hb, hd, hv, hh, n0, n1, hx, hcmd, hptr⟩ := h
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr n0 n1
  subst hc ha1 hb hd hv hh
  cases n0; cases n1
  simp only [typeOK, coherenceOf, lemma1, nodes, noNode, other]
  simp [nodes, noNode, other] at hptr ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

/-- `TypeOK` and `Coherence` of `MCGermanControl.cfg` in every reachable state of `spec false` (two nodes). -/
theorem MCGermanControl_invariants : ∀ s, (spec false).toSpec.Reachable s →
    typeOK false s = true ∧ coherenceOf s.cache = true := fun s hs =>
  let h := consequences false s (invariant (spec false) (Inv false) (inv_init false) (inv_step false) s hs)
  ⟨h.1, h.2.1⟩

/-- `TypeOK`, `Coherence` and `Lemma_1` of `MCGermanCMPWithMutex.cfg` in every reachable state of
`spec true` (two nodes and the abstract other node). -/
theorem MCGermanCMPWithMutex_invariants : ∀ s, (spec true).toSpec.Reachable s →
    typeOK true s = true ∧ coherenceOf s.cache = true ∧ lemma1 s = true := fun s hs =>
  consequences true s (invariant (spec true) (Inv true) (inv_init true) (inv_step true) s hs)

/--
info: 'TlaExamples.Proofs.GermanProtocol.MCGermanControl_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms MCGermanControl_invariants
/--
info: 'TlaExamples.Proofs.GermanProtocol.MCGermanCMPWithMutex_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms MCGermanCMPWithMutex_invariants

end TlaExamples.Proofs.GermanProtocol
