import TlaExamples.SpecifyingSystems

/-! # Specifying Systems: the invariants of most models, proved

What is proved, each theorem naming the TLC configs it covers:

* HourClock.cfg: HCini (`HourClock_invariants`); HourClock2.cfg and LiveHourClock.cfg check no
  INVARIANT, only temporal properties.
* AsynchInterface.cfg and Channel.cfg: TypeInvariant (`Asynch_invariants`).
* MCInternalMemory.cfg: TypeInvariant (`MCInternalMemory_invariants`), for any processors, addresses
  and values whose addresses index the memory (the config's three addresses do, by `decide`).
* MCInnerFIFO.cfg: TypeInvariant (`MCInnerFIFO_invariants`).
* ABCorrectness.cfg: TypeInv (`ABCorrectness_invariants`); MCAlternatingBit.cfg: ABTypeInv
  (`MCAlternatingBit_invariants`).
* MCInnerSequential.cfg: DataInvariant (`MCInnerSequential_invariants`).

Where a config has a CONSTRAINT (InnerFIFO, AlternatingBit, InnerSequential), the theorem is about the
specification without it, so it is stronger: the constraint only removes states.

The strengthenings: the type invariants need only to know what a queue or buffer can hold (`fifoInv`,
`abInv`: messages already sent are typed; `intInv`: a request carries an address and value of the
right type, and memory is as long as the address space, so a read gets a value). InnerSequential's
DataInvariant counts the operations still on a register: the insight (`ProcOK`) is that a busy
register has exactly one queued operation on it, `findIdx?` finds it, and the response takes it off
(`countP_modify_found`).

Not proved here: MCWriteThroughCache.cfg (TypeInvariant, Coherence, LM_Inner_TypeInvariant; Coherence
needs every cached value to equal memory as the queued writes will leave it, `vmem`, which was not
attempted) and MCInnerSerial.cfg (DataInvariant, over the serialization order). -/

namespace TlaExamples.Proofs.SpecifyingSystems
open LeanFM.Inductive TlaExamples.SpecifyingSystems

/-! ## HourClock -/

/-- HourClock.cfg: HCini (the hour is 1..12) in every reachable state. -/
theorem HourClock_invariants : ∀ s, HourClock.spec.toSpec.Reachable s → HourClock.hcIni s = true := by
  apply invariant
  · simp [HourClock.spec, HourClock.hcIni]; omega
  · simp only [HourClock.spec, List.mem_singleton, forall_eq]
    intro s h
    simp only [HourClock.hcIni, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    unfold HourClock.hcNxt
    split <;> omega

/-! ## AsynchInterface and Channel -/

/-- AsynchInterface.cfg and Channel.cfg: TypeInvariant in every reachable state. -/
theorem Asynch_invariants : ∀ s, Asynch.spec.toSpec.Reachable s → Asynch.typeInvariant s = true := by
  apply invariant
  · simp [Asynch.spec, Asynch.data, Asynch.typeInvariant]
  · simp only [Asynch.spec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp only [Asynch.typeInvariant, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩ <;> intro s h t ht <;> split at ht <;> simp [Asynch.data] at ht
    · rcases ht with rfl | rfl | rfl <;> simp <;> omega
    · subst ht; simp; omega

/-! ## InnerFIFO -/

/-- A channel's part of TypeInvariant. -/
def chanOK (c : FIFO.Chan) : Prop := c.val < 3 ∧ c.rdy ≤ 1 ∧ c.ack ≤ 1

def fifoInv (s : FIFO.St) : Prop := chanOK s.inC ∧ chanOK s.outC ∧ ∀ m ∈ s.q, m < 3

theorem fifoInv_reachable : ∀ s, FIFO.spec.toSpec.Reachable s → fifoInv s := by
  apply invariant
  · simp only [FIFO.spec, FIFO.chanInits, FIFO.msgs, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro s ⟨i, ⟨v, hv, i', hi', rfl⟩, o, ⟨w, hw, o', ho', rfl⟩, rfl⟩
    simp only [fifoInv, chanOK, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · simp only [FIFO.spec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨i, o, q⟩ ⟨hi, ho, hq⟩ t ht
      split at ht
      · simp only [FIFO.msgs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
        obtain ⟨m, hm, rfl⟩ := ht
        refine ⟨?_, ho, hq⟩; simp only [chanOK] at hi ⊢; omega
      · simp at ht
    · rintro ⟨i, o, q⟩ ⟨hi, ho, hq⟩ t ht
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht
        refine ⟨?_, ho, fun m hm => ?_⟩
        · simp only [chanOK] at hi ⊢; omega
        · simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hq m hm
          · exact hi.1
      · simp at ht
    · rintro ⟨i, o, q⟩ ⟨hi, ho, hq⟩ t ht
      dsimp only at ht
      split at ht
      · split at ht
        · simp only [List.mem_singleton] at ht; subst ht
          refine ⟨hi, ?_, fun m hm => hq m (List.mem_cons_of_mem _ hm)⟩
          have := hq _ List.mem_cons_self
          simp only [chanOK] at ho ⊢; omega
        · simp at ht
      · simp at ht
    · rintro ⟨i, o, q⟩ ⟨hi, ho, hq⟩ t ht
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht
        refine ⟨hi, ?_, hq⟩; simp only [chanOK] at ho ⊢; omega
      · simp at ht

/-- MCInnerFIFO.cfg: TypeInvariant in every reachable state, with or without the config's CONSTRAINT
(a queue of at most three messages). -/
theorem MCInnerFIFO_invariants : ∀ s, FIFO.spec.toSpec.Reachable s → FIFO.typeInvariant s = true := by
  intro s hs
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, hq⟩ := fifoInv_reachable s hs
  simp only [FIFO.typeInvariant, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨a, b⟩, c⟩, ⟨⟨d, e⟩, f⟩⟩, hq⟩

/-! ## AlternatingBit and ABCorrectness -/

theorem cInits_typeInv : ∀ c ∈ AB.cInits, AB.typeInv c = true := by decide

theorem abc_step {s t : AB.C} (h : AB.typeInv s = true) (a : String × (AB.C → List AB.C))
    (ha : a ∈ AB.abcSpec.actions) (ht : t ∈ a.2 s) : AB.typeInv t = true := by
  simp only [AB.abcSpec, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [AB.typeInv, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases ha with rfl | rfl | rfl <;> dsimp only at ht <;> split at ht <;>
    simp [AB.data] at ht
  · rcases ht with rfl | rfl <;> simp <;> omega
  all_goals subst ht; simp; omega

/-- ABCorrectness.cfg: TypeInv in every reachable state. -/
theorem ABCorrectness_invariants : ∀ s, AB.abcSpec.toSpec.Reachable s → AB.typeInv s = true :=
  invariant _ _ cInits_typeInv fun a ha _ h _ ht => abc_step h a ha ht

def abInv (s : AB.St) : Prop :=
  (∀ x ∈ s.msgQ, x.1 ≤ 1 ∧ x.2 < 2) ∧ (∀ b ∈ s.ackQ, b ≤ 1) ∧ AB.typeInv s.c = true

theorem mem_loseOne {α : Type} {q q' : List α} (h : q' ∈ AB.loseOne q) : ∀ x ∈ q', x ∈ q := by
  simp only [AB.loseOne, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  exact fun x hx => List.mem_of_mem_eraseIdx hx

theorem abInv_reachable : ∀ s, AB.abSpec.toSpec.Reachable s → abInv s := by
  apply invariant
  · simp only [AB.abSpec, List.mem_map]
    rintro s ⟨c, hc, rfl⟩
    exact ⟨by simp, by simp, cInits_typeInv c hc⟩
  · simp only [AB.abSpec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | rintro ⟨mq, aq, ⟨sb, sa, rb, se, rc⟩⟩ ⟨hm, ha, hc⟩ t ht
             | rintro ⟨mq, aq, ⟨sb, sa, rb, se, rc⟩⟩ ⟨hm, ha, hc⟩) <;>
      simp only [AB.typeInv, Bool.and_eq_true, decide_eq_true_eq] at hm ha hc ⊢ <;> (try dsimp only at ht)
    · -- SndNewValue
      split at ht
      · simp only [AB.data, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
        obtain ⟨d, hd, rfl⟩ := ht
        refine ⟨fun x hx => ?_, ha, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hm x hx
          · simp; omega
        · simp [AB.typeInv]; omega
      · simp at ht
    · -- ReSndMsg
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht
        refine ⟨fun x hx => ?_, ha, by simp [AB.typeInv]; omega⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hm x hx
        · simp; omega
      · simp at ht
    · -- RcvMsg
      rcases mq with _ | ⟨⟨b, d⟩, tl⟩
      · simp at ht
      · simp only [List.mem_singleton] at ht; subst ht
        have := hm (b, d) List.mem_cons_self
        exact ⟨fun x hx => hm x (List.mem_cons_of_mem _ hx), ha, by simp [AB.typeInv]; omega⟩
    · -- SndAck
      refine ⟨hm, fun x hx => ?_, by simp [AB.typeInv]; omega⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ha x hx
      · omega
    · -- RcvAck
      rcases aq with _ | ⟨b, tl⟩
      · simp at ht
      · simp only [List.mem_singleton] at ht; subst ht
        have := ha b List.mem_cons_self
        exact ⟨hm, fun x hx => ha x (List.mem_cons_of_mem _ hx), by simp [AB.typeInv]; omega⟩
    · -- LoseMsg
      simp only [List.mem_map] at ht
      obtain ⟨q, hq, rfl⟩ := ht
      exact ⟨fun x hx => hm x (mem_loseOne hq x hx), ha, by simp [AB.typeInv]; omega⟩
    · -- LoseAck
      simp only [List.mem_map] at ht
      obtain ⟨q, hq, rfl⟩ := ht
      exact ⟨hm, fun x hx => ha x (mem_loseOne hq x hx), by simp [AB.typeInv]; omega⟩

/-- MCAlternatingBit.cfg: ABTypeInv in every reachable state, with or without the config's CONSTRAINT
(queues of at most two messages). -/
theorem MCAlternatingBit_invariants : ∀ s, AB.abSpec.toSpec.Reachable s → AB.abTypeInv s = true := by
  intro s hs
  obtain ⟨hm, ha, hc⟩ := abInv_reachable s hs
  simp only [AB.abTypeInv, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hc, and_true]
  exact ⟨fun x hx => hm x hx, ha⟩

/-! ## InternalMemory -/

section Memory
open Memory

theorem mems_spec (c : Consts) : ∀ m ∈ c.mems, m.length = c.adrs.length ∧ ∀ x ∈ m, x ∈ c.vals := by
  unfold Consts.mems
  induction c.adrs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_map]
    rintro m ⟨v, hv, m', hm', rfl⟩
    obtain ⟨h1, h2⟩ := ih m' hm'
    refine ⟨by simp [h1], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact h2 x hx

theorem mreq_typed (c : Consts) : ∀ r ∈ c.mreq, c.typeItem r = true := by
  simp only [Consts.mreq, List.mem_append, List.mem_map, List.mem_flatMap]
  rintro r (⟨a, ha, rfl⟩ | ⟨a, ha, v, hv, rfl⟩)
  · simp [Consts.typeItem, ha]
  · simp [Consts.typeItem, ha, hv]

/-- An entry read by index is an entry of the list, or the default when the index is past the end. -/
theorem getElem!_mem_or {α : Type} [Inhabited α] (l : List α) (i : Nat) : l[i]! ∈ l ∨ l[i]! = default := by
  by_cases h : i < l.length
  · left; simp [h]
  · right; simp [h]

theorem mem_set_of {α : Type} {P : α → Prop} {l : List α} {i : Nat} {a : α} (hl : ∀ x ∈ l, P x) (ha : P a) :
    ∀ x ∈ l.set i a, P x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hl x hx
  · exact ha

def intInv (c : Consts) (s : Internal.St) : Prop :=
  s.mem.length = c.adrs.length ∧ (∀ x ∈ s.mem, x ∈ c.vals) ∧
  (∀ x ∈ s.ctl, x = "rdy" ∨ x = "busy" ∨ x = "done") ∧ (∀ x ∈ s.buf, c.typeItem x = true)

theorem intInv_reachable (c : Consts) (hadr : ∀ a ∈ c.adrs, a < c.adrs.length) :
    ∀ s, (Internal.spec c).toSpec.Reachable s → intInv c s := by
  apply invariant
  · simp only [Internal.spec, List.mem_map]
    rintro s ⟨m, hm, rfl⟩
    obtain ⟨h1, h2⟩ := mems_spec c m hm
    exact ⟨h1, h2, by simp, by simp [Consts.typeItem]⟩
  · simp only [Internal.spec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.mem_flatMap]
    refine ⟨?_, ?_, ?_⟩ <;> rintro s ⟨h1, h2, h3, h4⟩ t ⟨p, -, ht⟩ <;> split at ht <;>
      (try simp at ht; done)
    · -- Req
      simp only [List.mem_map] at ht
      obtain ⟨r, hr, rfl⟩ := ht
      exact ⟨h1, h2, mem_set_of h3 (by simp), mem_set_of h4 (mreq_typed c r hr)⟩
    · -- Do
      have hb : c.typeItem s.buf[p]! = true := by
        rcases getElem!_mem_or s.buf p with h | h
        · exact h4 _ h
        · rw [h]; rfl
      split at ht <;> simp only [List.mem_singleton, List.not_mem_nil] at ht
      · subst ht
        rename_i a v heq
        rw [heq] at hb
        simp only [Consts.typeItem, Bool.and_eq_true, List.contains_iff_mem] at hb
        exact ⟨by simp [h1], mem_set_of h2 hb.2, mem_set_of h3 (by simp), mem_set_of h4 rfl⟩
      · subst ht
        rename_i a heq
        rw [heq] at hb
        simp only [Consts.typeItem, List.contains_iff_mem] at hb
        have ha := hadr a hb
        refine ⟨h1, h2, mem_set_of h3 (by simp), mem_set_of h4 ?_⟩
        simp only [Consts.typeItem, List.contains_iff_mem]
        exact h2 _ (by simp [h1, ha])
    · -- Rsp
      simp only [List.mem_singleton] at ht; subst ht
      exact ⟨h1, h2, mem_set_of h3 (by simp), h4⟩

/-- MCInternalMemory.cfg (two processors, three addresses, two values), for any constants whose
addresses are indexes into memory: TypeInvariant in every reachable state. -/
theorem MCInternalMemory_invariants (c : Consts) (hadr : ∀ a ∈ c.adrs, a < c.adrs.length) :
    ∀ s, (Internal.spec c).toSpec.Reachable s → Internal.typeInvariant c s = true := by
  intro s hs
  obtain ⟨-, h2, h3, h4⟩ := intInv_reachable c hadr s hs
  simp only [Internal.typeInvariant, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq]
  refine ⟨⟨h2, fun x hx => ?_⟩, h4⟩
  rcases h3 x hx with rfl | rfl | rfl <;> simp

/-- MCInternalMemory.cfg's own constants (two processors, three addresses, two values). -/
theorem MCInternalMemory_config : ∀ s, (Internal.spec ⟨[0, 1], [0, 1, 2], [0, 1]⟩).toSpec.Reachable s →
    Internal.typeInvariant ⟨[0, 1], [0, 1, 2], [0, 1]⟩ s = true :=
  MCInternalMemory_invariants _ (by decide)

end Memory

/-! ## InnerSequential -/

section Sequential
open Sequential

/-- Modifying the entry `findIdx?` found, so that it no longer matches, removes one match. -/
theorem countP_modify_found {α : Type} (p : α → Bool) (f : α → α) (hf : ∀ e, p (f e) = false) :
    ∀ (q : List α) (idx : Nat), q.findIdx? p = some idx → (q.modify idx f).countP p + 1 = q.countP p
  | [], _, h => by simp at h
  | x :: xs, idx, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      simp [*]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      rw [List.modify_succ_cons, List.countP_cons, List.countP_cons, ← countP_modify_found p f hf xs i hi]
      omega

theorem mem_modify {α : Type} {P : α → Prop} (f : α → α) (hf : ∀ x, P x → P (f x)) :
    ∀ (q : List α) (i : Nat), (∀ x ∈ q, P x) → ∀ x ∈ q.modify i f, P x
  | [], _, _ => by simp
  | y :: ys, i, h => by
    cases i with
    | zero =>
      rw [List.modify_zero_cons]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hf y (h y List.mem_cons_self)
      · exact h x (List.mem_cons_of_mem _ hx)
    | succ i =>
      rw [List.modify_succ_cons]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h _ List.mem_cons_self
      · exact mem_modify f hf ys i (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx

/-- A queued operation: on the one address, with one of the two values, on register r1 or done. -/
def EntryOK (e : Entry) : Prop := e.req.adr = 0 ∧ (e.req.val = 0 ∨ e.req.val = 1) ∧ (e.reg = none ∨ e.reg = some 0)

/-- One processor's register and queue: typed, and the register is busy exactly when one queued
operation is still on it. -/
def ProcOK (rv : RV) (q : List Entry) : Prop :=
  rv.adr = 0 ∧ (rv.val = 0 ∨ rv.val = 1) ∧ (∀ e ∈ q, EntryOK e) ∧
  q.countP (·.reg == some 0) = (if rv.op = "Free" then 0 else 1)

def SeqInv (s : St) : Prop :=
  ∃ rv0 rv1 q0 q1 m, s.regFile = [[rv0], [rv1]] ∧ s.opQ = [q0, q1] ∧ s.mem = [m] ∧ (m = 0 ∨ m = 1) ∧
    ProcOK rv0 q0 ∧ ProcOK rv1 q1

theorem issue_ok {rv req : RV} {q : List Entry} (h : ProcOK rv q) (hf : rv.op = "Free") (hr : req ∈ requests) :
    ProcOK req (q ++ [⟨req, some 0⟩]) := by
  obtain ⟨-, -, he, hc⟩ := h
  simp only [requests, adrs, vals, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  obtain ⟨op, hop, a, rfl, v, hv, rfl⟩ := hr
  refine ⟨rfl, hv, fun e he' => ?_, ?_⟩
  · rcases List.mem_append.mp he' with he' | he'
    · exact he e he'
    · simp only [List.mem_singleton] at he'; subst he'; exact ⟨rfl, hv, Or.inr rfl⟩
  · rw [hf] at hc; simp at hc
    rcases hop with rfl | rfl <;> simpa [List.countP_append] using hc

theorem respond_ok {rv rv' : RV} {q : List Entry} {idx : Nat} (g : Entry → Entry) (h : ProcOK rv q)
    (hop : rv.op ≠ "Free") (hidx : q.findIdx? (·.reg == some 0) = some idx)
    (hg : ∀ e, EntryOK e → EntryOK (g e)) (hgn : ∀ e, (g e).reg = none)
    (h1 : rv'.adr = 0) (h2 : rv'.val = 0 ∨ rv'.val = 1) (h3 : rv'.op = "Free") : ProcOK rv' (q.modify idx g) := by
  obtain ⟨-, -, he, hc⟩ := h
  refine ⟨h1, h2, mem_modify g hg q idx he, ?_⟩
  have := countP_modify_found (·.reg == some 0) g (fun e => by simp [hgn]) q idx hidx
  rw [hc, ite_eq_right hop] at this
  rw [h3]; simp only [↓reduceIte]; omega

theorem internal_ok {rv : RV} {e : Entry} {tl : List Entry} (hp : ProcOK rv (e :: tl)) (hn : e.reg.isSome = false) :
    ProcOK rv tl ∧ EntryOK e := by
  obtain ⟨a, b, he, hc⟩ := hp
  have hr : e.reg = none := by cases h : e.reg <;> simp_all
  refine ⟨⟨a, b, fun x hx => he x (List.mem_cons_of_mem _ hx), ?_⟩, he e List.mem_cons_self⟩
  rw [← hc, List.countP_cons]; simp [hr]

theorem seqInv_reachable : ∀ s, Sequential.spec.toSpec.Reachable s → SeqInv s := by
  apply invariant
  · simp only [Sequential.spec, procs, regs, adrs, vals, frees, funs, List.foldr, List.flatMap,
      List.map, List.flatten, List.append, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨_, _, _, _, _, rfl, rfl, rfl, by simp, by simp [ProcOK], by simp [ProcOK]⟩
  · simp only [Sequential.spec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rintro s ⟨rv0, rv1, q0, q1, m, hrf, hq, hm, hmv, h0, h1⟩ t ht <;>
      simp only [procs, regs, hrf, hq, hm, setRV, modifyAt, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left, List.getElem!_cons_zero, List.getElem!_cons_succ,
        List.modify_zero_cons, List.modify_succ_cons, List.set_cons_zero, ne_eq, ite_not,
        List.mem_ite_nil_right] at ht
    · -- IssueRequest
      rcases ht with ⟨hf, ht⟩ | ⟨hf, ht⟩ <;> simp only [List.mem_map] at ht <;> obtain ⟨req, hr, rfl⟩ := ht
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, issue_ok h0 hf hr, h1⟩
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, h0, issue_ok h1 hf hr⟩
    · -- RespondToRd
      rcases ht with ⟨hop, ht⟩ | ⟨hop, ht⟩ <;> split at ht <;> (try simp at ht; done) <;>
        simp only [List.mem_map, vals, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
        obtain ⟨v, hv, rfl⟩ := ht <;> rename_i idx hidx
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv,
          respond_ok _ h0 (by rw [hop]; decide) hidx (fun e ⟨a, _, _⟩ => ⟨a, hv, Or.inl rfl⟩) (fun _ => rfl)
            h0.1 hv rfl, h1⟩
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, h0,
          respond_ok _ h1 (by rw [hop]; decide) hidx (fun e ⟨a, _, _⟩ => ⟨a, hv, Or.inl rfl⟩) (fun _ => rfl)
            h1.1 hv rfl⟩
    · -- RespondToWr
      rcases ht with ⟨hop, ht⟩ | ⟨hop, ht⟩ <;> split at ht <;> (try simp at ht; done) <;>
        simp only [List.mem_singleton] at ht <;> subst ht <;> rename_i idx hidx
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv,
          respond_ok _ h0 (by rw [hop]; decide) hidx (fun e ⟨a, b, _⟩ => ⟨a, b, Or.inl rfl⟩) (fun _ => rfl)
            h0.1 h0.2.1 rfl, h1⟩
      · exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, h0,
          respond_ok _ h1 (by rw [hop]; decide) hidx (fun e ⟨a, b, _⟩ => ⟨a, b, Or.inl rfl⟩) (fun _ => rfl)
            h1.1 h1.2.1 rfl⟩
    · -- Internal
      rcases ht with ht | ht
      · rcases q0 with _ | ⟨e, tl⟩
        · simp at ht
        · dsimp only at ht
          split at ht
          · simp at ht
          rename_i hn
          split at ht
          · simp at ht
          simp only [List.mem_singleton] at ht; subst ht
          obtain ⟨hp, ⟨ha, hv, -⟩⟩ := internal_ok h0 (by simpa using hn)
          by_cases hrd : e.req.op = "Rd"
          · simp only [hrd, ↓reduceIte]; exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, hp, h1⟩
          · simp only [hrd, ↓reduceIte, ha, List.set_cons_zero]; exact ⟨_, _, _, _, _, rfl, rfl, rfl, hv, hp, h1⟩
      · rcases q1 with _ | ⟨e, tl⟩
        · simp at ht
        · dsimp only at ht
          split at ht
          · simp at ht
          rename_i hn
          split at ht
          · simp at ht
          simp only [List.mem_singleton] at ht; subst ht
          obtain ⟨hp, ⟨ha, hv, -⟩⟩ := internal_ok h1 (by simpa using hn)
          by_cases hrd : e.req.op = "Rd"
          · simp only [hrd, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
            exact ⟨_, _, _, _, _, rfl, rfl, rfl, hmv, h0, hp⟩
          · simp only [hrd, ↓reduceIte, ha, List.set_cons_succ, List.set_cons_zero]
            exact ⟨_, _, _, _, _, rfl, rfl, rfl, hv, h0, hp⟩

/-- MCInnerSequential.cfg: DataInvariant in every reachable state, with or without the config's
CONSTRAINT (queues of at most two operations); the config's constants. -/
theorem MCInnerSequential_invariants : ∀ s, Sequential.spec.toSpec.Reachable s → dataInvariant s = true := by
  intro s hs
  obtain ⟨rv0, rv1, q0, q1, m, hrf, hq, hm, hmv, ⟨a0, v0, -, c0⟩, ⟨a1, v1, -, c1⟩⟩ := seqInv_reachable s hs
  simp only [dataInvariant, hrf, hq, hm, procs, regs, adrs, vals, List.all_cons, List.all_nil,
    List.getElem!_cons_zero, List.getElem!_cons_succ, ← List.countP_eq_length_filter, c0, c1, a0, a1,
    Bool.and_true]
  rcases v0 with h | h <;> rcases v1 with h' | h' <;> rcases hmv with h'' | h'' <;> simp [h, h', h'']

end Sequential
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.HourClock_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms HourClock_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.Asynch_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Asynch_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.MCInnerFIFO_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCInnerFIFO_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.ABCorrectness_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ABCorrectness_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.MCAlternatingBit_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCAlternatingBit_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.MCInternalMemory_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCInternalMemory_invariants
/-- info: 'TlaExamples.Proofs.SpecifyingSystems.MCInnerSequential_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MCInnerSequential_invariants

end TlaExamples.Proofs.SpecifyingSystems
