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
thousands of cases and exhaust memory); unpack them only for `grind`. `MCGermanData.cfg`'s seven data invariants are proved at the end. -/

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

/-! ## GermanData: the data invariants

`MCGermanData.cfg` adds data: a node in `E` may `Store` a new value (the latest, `auxData`), grants carry the
home's `memData`, and an `InvAck` carries the exclusive copy back. Its seven invariants follow from the control
invariant above, applied to the data model's control fields, and one data fact per node (`DNode`): a valid
copy, a grant in flight, and an `InvAck` while exclusive is granted all hold the latest value, and every
payload is a value or `noData`. Two global facts complete it: while exclusive is not granted, memory holds the
latest value, and the home's command is empty exactly when its pointer is `noNode`. One control fact is new,
needed by `Store`: a node with `GntE` in flight is invalid (`gntEI`), so the exclusive holder never has a stale
grant on its way. -/

/-- One node's data, given its control fields, `exGntd` and the latest value. -/
structure DNode (c b d : String) (e p q r : Nat) (x : Bool) (aux : Nat) : Prop where
  gntEI : b = "GntE" → c = "I"
  cdat : c ≠ "I" → e = aux
  bdat : b = "GntS" ∨ b = "GntE" → q = aux
  ddat : d = "InvAck" → x = true → r = aux
  pe : e ≤ 2
  pp : p ≤ 2
  pq : q ≤ 2
  pr : r ≤ 2

/-- The data model's invariant: the control invariant of each node, each node's data, at most one sharer
while exclusive is granted, and the home's fields. -/
def DInv (s : DSt) : Prop :=
  ∃ c0 c1 a0 a1 b0 b1 d0 d1 : String, ∃ e0 e1 p0 p1 q0 q1 r0 r1 : Nat, ∃ v0 v1 h0 h1 : Bool,
    s.cache = [(c0, e0), (c1, e1)] ∧ s.chan1 = [(a0, p0), (a1, p1)] ∧ s.chan2 = [(b0, q0), (b1, q1)] ∧
    s.chan3 = [(d0, r0), (d1, r1)] ∧ s.invSet = [v0, v1] ∧ s.shrSet = [h0, h1] ∧
    NodeInv c0 a0 b0 d0 v0 h0 s.exGntd s.curCmd ∧ NodeInv c1 a1 b1 d1 v1 h1 s.exGntd s.curCmd ∧
    DNode c0 b0 d0 e0 p0 q0 r0 s.exGntd s.auxData ∧ DNode c1 b1 d1 e1 p1 q1 r1 s.exGntd s.auxData ∧
    (s.exGntd = true → ¬ (h0 = true ∧ h1 = true)) ∧
    (s.curCmd = "Empty" ∨ s.curCmd = "ReqS" ∨ s.curCmd = "ReqE") ∧
    (s.curPtr = 0 ∨ s.curPtr = 1 ∨ s.curPtr = noNode) ∧
    (s.curCmd = "Empty" ↔ s.curPtr = noNode) ∧
    (s.exGntd = false → s.memData = s.auxData) ∧ s.memData < 2 ∧ s.auxData < 2

set_option hygiene false in
/-- One data action keeps `DInv`: the state taken apart into its two nodes, the step computed, each field
checked by `grind` with the node invariants unpacked. -/
macro "dstep_tac" : tactic => `(tactic| (
  intro t ht
  simp only [dataActions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, e0, e1, p0, p1, q0, q1, r0, r1, v0, v1, h0, h1,
    hc, ha1, hb, hd, hv, hh, n0, n1, m0, m1, hx, hcmd, hptr, hcp, hmem, hm2, ha2⟩ := hs
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr, mem, aux⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr hcp hmem hm2 ha2 n0 n1 m0 m1
  subst hc ha1 hb hd hv hh
  cases x
  all_goals simp only [nodes, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  all_goals obtain ⟨i, rfl | rfl, ht⟩ := ht
  all_goals simp at ht
  all_goals try houdini_destruct
  all_goals
    cases n0; cases n1; cases m0; cases m1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (apply NodeInv.mk <;> grind [noData, noNode]) | (apply DNode.mk <;> grind [noData, noNode]) | grind [noData, noNode]))

set_option maxHeartbeats 0 in
theorem dstep_Store (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[0]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_SendReq (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[1]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_RecvReq (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[2]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_SendInv (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[3]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_SendInvAck (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[4]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_RecvInvAck (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[5]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_SendGnt (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[6]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

set_option maxHeartbeats 0 in
theorem dstep_RecvGnt (s : DSt) (hs : DInv s) (n : String) (f : DSt → Nat → List DSt)
    (hf : dataActions[7]? = some (n, f)) : ∀ t ∈ nodes.flatMap (f s), DInv t := by dstep_tac

theorem dinv_step : ∀ a ∈ dspec.actions, ∀ s, DInv s → ∀ t ∈ a.2 s, DInv t := by
  intro a ha s hs t ht
  simp only [dspec, List.mem_map] at ha
  obtain ⟨⟨n, f⟩, hf, rfl⟩ := ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hf
  match k, hk with
  | 0, hk => exact dstep_Store s hs n f hk t ht
  | 1, hk => exact dstep_SendReq s hs n f hk t ht
  | 2, hk => exact dstep_RecvReq s hs n f hk t ht
  | 3, hk => exact dstep_SendInv s hs n f hk t ht
  | 4, hk => exact dstep_SendInvAck s hs n f hk t ht
  | 5, hk => exact dstep_RecvInvAck s hs n f hk t ht
  | 6, hk => exact dstep_SendGnt s hs n f hk t ht
  | 7, hk => exact dstep_RecvGnt s hs n f hk t ht
  | k + 8, hk => simp [dataActions] at hk

theorem dinv_init : ∀ s ∈ dspec.init, DInv s := by
  simp only [dspec, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl) <;>
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (apply NodeInv.mk <;> simp) | (apply DNode.mk <;> simp [noData]) | (simp [dinit, noNode, noData]; done) | rfl | decide

/-- What `DInv` gives: each of `MCGermanData.cfg`'s seven invariants. -/
theorem dconsequences (s : DSt) (h : DInv s) : ∀ p ∈ dinvariants, p.2 s = true := by
  obtain ⟨c0, c1, a0, a1, b0, b1, d0, d1, e0, e1, p0, p1, q0, q1, r0, r1, v0, v1, h0, h1,
    hc, ha1, hb, hd, hv, hh, n0, n1, m0, m1, hx, hcmd, hptr, hcp, hmem, hm2, ha2⟩ := h
  obtain ⟨cache, chan1, chan2, chan3, invSet, shrSet, x, cmd, ptr, mem, aux⟩ := s
  simp only at hc ha1 hb hd hv hh hx hcmd hptr hcp hmem hm2 ha2 n0 n1 m0 m1
  subst hc ha1 hb hd hv hh
  cases n0; cases n1; cases m0; cases m1
  simp only [dinvariants, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [dtypeOK, coherenceOf, nodes, noNode, noData] at hptr hcp ⊢ <;> grind

/-- `MCGermanData.cfg`: `TypeOK`, `Coherence`, `DataProp`, `TransactionConsistency`, `DirectoryAccurate`,
`ExclusiveIsolation` and `WritebackCarriesLatest` in every reachable state of `dspec` (two nodes, two data
values). -/
theorem MCGermanData_invariants : ∀ s, dspec.toSpec.Reachable s → ∀ p ∈ dinvariants, p.2 s = true :=
  fun s hs => dconsequences s (invariant dspec DInv dinv_init dinv_step s hs)

/-- info: 'TlaExamples.Proofs.GermanProtocol.MCGermanData_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCGermanData_invariants

end TlaExamples.Proofs.GermanProtocol
