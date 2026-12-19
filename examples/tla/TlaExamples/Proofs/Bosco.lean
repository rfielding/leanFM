import TlaExamples.Bosco

/-! # BOSCO: no two correct processes decide differently, for bosco.cfg's 1,072,452 states

bosco.cfg (N = 4, T = 1, F = 1: three correct processes and one faulty, which may send both `ECHO0` and
`ECHO1`) checks `TypeOK`, `Lemma3_0` and `Lemma3_1` (no process decides 0 while another decides 1) and
`Lemma4_0` and `Lemma4_1` (no process decides 0 while another underlies 1, and the reverse). TLC lists
1,072,452 states, past what the search here runs; all five are proved for every reachable state of
`spec params` (`bosco_invariants`).

The argument is counting. A correct process sends one echo, `ECHO0` from `V0` or `ECHO1` from `V1`, and never
the other (`one`); what a process receives is a subset of what was sent and the faulty process's two echoes
(`rc`). Deciding 0 needs four `ECHO0`, so all three correct processes sent `ECHO0` and none sent `ECHO1`;
deciding 1 needs four `ECHO1`; both cannot hold. Underlying 1 needs two `ECHO1` received, or the process's
own `ECHO1`, so some correct process sent `ECHO1`, which again rules out deciding 0. Since what has been sent
only grows, the counts a decision saw stay true of everything sent since (`d0`, `d1`, `u0`, `u1`). -/

namespace TlaExamples.Proofs.Bosco
set_option linter.unusedSimpArgs false
open LeanFM.Inductive TlaExamples.Bosco

def pcs : List String := ["V0", "V1", "S0", "S1", "D0", "D1", "U0", "U1"]

/-- One correct process's control state, given everything sent. -/
structure NodeOK (c : String) (q sent : Nat) : Prop where
  typ : c ∈ pcs
  v : c = "V0" ∨ c = "V1" → sent.testBit (2 * q) = false ∧ sent.testBit (2 * q + 1) = false
  s0 : c = "S0" → sent.testBit (2 * q) = true
  s1 : c = "S1" → sent.testBit (2 * q + 1) = true
  d0 : c = "D0" → 4 ≤ count0 params (sent ||| 192)
  d1 : c = "D1" → 4 ≤ count1 params (sent ||| 192)
  u0 : c = "U0" → ∃ k < 3, sent.testBit (2 * k) = true
  u1 : c = "U1" → ∃ k < 3, sent.testBit (2 * k + 1) = true

/-- The invariant: three correct processes, only their echoes sent and each at most one, each process's
state consistent with what was sent, and what each received among what was sent or the faulty one's. -/
structure Inv (s : St) : Prop where
  lp : s.pc.length = 3
  lr : s.rcvd.length = 3
  b64 : s.sent < 64
  node : ∀ q < 3, NodeOK s.pc[q]! q s.sent
  one : ∀ q < 3, ¬ (s.sent.testBit (2 * q) = true ∧ s.sent.testBit (2 * q + 1) = true)
  rc : ∀ q < 3, s.rcvd[q]! &&& (s.sent ||| 192) = s.rcvd[q]!

/-! ## Bits and counts -/

theorem count0_eq (m : Nat) : count0 params m =
    (if m.testBit 0 then 1 else 0) + (if m.testBit 2 then 1 else 0) + (if m.testBit 4 then 1 else 0) +
      (if m.testBit 6 then 1 else 0) := by
  simp only [count0, params, show List.range 4 = [0, 1, 2, 3] from rfl, List.countP_cons, List.countP_nil,
    Nat.reduceMul]
  omega

theorem count1_eq (m : Nat) : count1 params m =
    (if m.testBit 1 then 1 else 0) + (if m.testBit 3 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
      (if m.testBit 7 then 1 else 0) := by
  simp only [count1, params, show List.range 4 = [0, 1, 2, 3] from rfl, List.countP_cons, List.countP_nil,
    Nat.reduceMul, Nat.reduceAdd]
  omega

theorem tb192 (s i : Nat) (h : i < 6) : (s ||| 192).testBit i = s.testBit i := by
  have : (192 : Nat).testBit i = false := by
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  simp [Nat.testBit_or, this]

theorem tb192_6 (s : Nat) : (s ||| 192).testBit 6 = true := by rw [Nat.testBit_or]; simp; exact Or.inr (by decide)
theorem tb192_7 (s : Nat) : (s ||| 192).testBit 7 = true := by rw [Nat.testBit_or]; simp; exact Or.inr (by decide)

theorem tb_set (s k i : Nat) : (s ||| 1 <<< k).testBit i = (s.testBit i || decide (k = i)) := by
  simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- A subset of `m`, as `r &&& m = r`, has only `m`'s bits. -/
theorem sub_bit {r m i : Nat} (h : r &&& m = r) (hr : r.testBit i = true) : m.testBit i = true := by
  rw [← h, Nat.testBit_and] at hr; simp at hr; exact hr.2

theorem sub_mono {r m m' : Nat} (h : r &&& m = r) (hm : ∀ i, m.testBit i = true → m'.testBit i = true) :
    r &&& m' = r := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  cases hri : r.testBit i
  · simp
  · simp [hm i (sub_bit h hri)]

theorem count0_mono {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) :
    count0 params a ≤ count0 params b := by
  rw [count0_eq, count0_eq]
  have h0 := h 0; have h2 := h 2; have h4 := h 4; have h6 := h 6
  revert h0 h2 h4 h6
  cases a.testBit 0 <;> cases a.testBit 2 <;> cases a.testBit 4 <;> cases a.testBit 6 <;>
    cases b.testBit 0 <;> cases b.testBit 2 <;> cases b.testBit 4 <;> cases b.testBit 6 <;> simp

theorem count1_mono {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) :
    count1 params a ≤ count1 params b := by
  rw [count1_eq, count1_eq]
  have h1 := h 1; have h3 := h 3; have h5 := h 5; have h7 := h 7
  revert h1 h3 h5 h7
  cases a.testBit 1 <;> cases a.testBit 3 <;> cases a.testBit 5 <;> cases a.testBit 7 <;>
    cases b.testBit 1 <;> cases b.testBit 3 <;> cases b.testBit 5 <;> cases b.testBit 7 <;> simp

/-- Two `ECHO0` received: one at least from a correct process. -/
theorem two0 {r sent : Nat} (h : r &&& (sent ||| 192) = r) (h2 : 2 ≤ count0 params r) :
    ∃ k < 3, sent.testBit (2 * k) = true := by
  rw [count0_eq] at h2
  by_cases a : r.testBit 0 = true
  · exact ⟨0, by omega, by rw [← tb192 sent 0 (by omega)]; exact sub_bit h a⟩
  by_cases b : r.testBit 2 = true
  · exact ⟨1, by omega, by rw [← tb192 sent 2 (by omega)]; exact sub_bit h b⟩
  by_cases c : r.testBit 4 = true
  · exact ⟨2, by omega, by rw [← tb192 sent 4 (by omega)]; exact sub_bit h c⟩
  simp only [Bool.not_eq_true] at a b c
  simp [a, b, c] at h2; split at h2 <;> omega

theorem two1 {r sent : Nat} (h : r &&& (sent ||| 192) = r) (h2 : 2 ≤ count1 params r) :
    ∃ k < 3, sent.testBit (2 * k + 1) = true := by
  rw [count1_eq] at h2
  by_cases a : r.testBit 1 = true
  · exact ⟨0, by omega, by rw [← tb192 sent 1 (by omega)]; exact sub_bit h a⟩
  by_cases b : r.testBit 3 = true
  · exact ⟨1, by omega, by rw [← tb192 sent 3 (by omega)]; exact sub_bit h b⟩
  by_cases c : r.testBit 5 = true
  · exact ⟨2, by omega, by rw [← tb192 sent 5 (by omega)]; exact sub_bit h c⟩
  simp only [Bool.not_eq_true] at a b c
  simp [a, b, c] at h2; split at h2 <;> omega

/-- Four `ECHO0` among what was sent: every correct process sent `ECHO0`. -/
theorem four0 {sent : Nat} (h : 4 ≤ count0 params (sent ||| 192)) :
    sent.testBit 0 = true ∧ sent.testBit 2 = true ∧ sent.testBit 4 = true := by
  rw [count0_eq, tb192 sent 0 (by omega), tb192 sent 2 (by omega), tb192 sent 4 (by omega), tb192_6] at h
  revert h; cases sent.testBit 0 <;> cases sent.testBit 2 <;> cases sent.testBit 4 <;> simp

theorem four1 {sent : Nat} (h : 4 ≤ count1 params (sent ||| 192)) :
    sent.testBit 1 = true ∧ sent.testBit 3 = true ∧ sent.testBit 5 = true := by
  rw [count1_eq, tb192 sent 1 (by omega), tb192 sent 3 (by omega), tb192 sent 5 (by omega), tb192_7] at h
  revert h; cases sent.testBit 1 <;> cases sent.testBit 3 <;> cases sent.testBit 5 <;> simp

/-! ## Lists of three -/

theorem get_set {α} [Inhabited α] (l : List α) (self q : Nat) (v : α) (hl : l.length = 3) (hq : q < 3) :
    (l.set self v)[q]! = if self = q then v else l[q]! := by
  rw [getElem!_pos (l.set self v) q (by simp; omega), getElem!_pos l q (by omega), List.getElem_set]

/-! ## The step -/

theorem node_mono {c : String} {q sent sent' : Nat} (h : NodeOK c q sent)
    (hmono : ∀ i, sent.testBit i = true → sent'.testBit i = true)
    (h0 : sent'.testBit (2 * q) = sent.testBit (2 * q)) (h1 : sent'.testBit (2 * q + 1) = sent.testBit (2 * q + 1)) :
    NodeOK c q sent' := by
  have hm : ∀ i, (sent ||| 192).testBit i = true → (sent' ||| 192).testBit i = true := by
    intro i; simp only [Nat.testBit_or, Bool.or_eq_true]; exact fun h => h.elim (fun h => Or.inl (hmono i h)) Or.inr
  refine ⟨h.typ, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [h0, h1]; exact h.v hc
  · rw [h0]; exact h.s0 hc
  · rw [h1]; exact h.s1 hc
  · exact Nat.le_trans (h.d0 hc) (count0_mono hm)
  · exact Nat.le_trans (h.d1 hc) (count1_mono hm)
  · obtain ⟨k, hk, b⟩ := h.u0 hc; exact ⟨k, hk, hmono _ b⟩
  · obtain ⟨k, hk, b⟩ := h.u1 hc; exact ⟨k, hk, hmono _ b⟩

/-- A step of process `self` to control state `v`, having received `r`, with `sent'` sent afterwards,
keeps the invariant when `sent'` adds only `self`'s echoes and `v` is consistent with it. -/
theorem inv_go (s : St) (hs : Inv s) (self : Nat) (_hself : self < 3) (r : Nat)
    (hr : r &&& (s.sent ||| 192) = r) (v : String) (sent' : Nat)
    (hmono : ∀ i, s.sent.testBit i = true → sent'.testBit i = true)
    (hnew : ∀ i, sent'.testBit i = true → s.sent.testBit i = true ∨ i = 2 * self ∨ i = 2 * self + 1)
    (h64 : sent' < 64) (hone : ¬ (sent'.testBit (2 * self) = true ∧ sent'.testBit (2 * self + 1) = true))
    (hnode : NodeOK v self sent') :
    Inv ⟨s.pc.set self v, s.rcvd.set self r, sent'⟩ := by
  obtain ⟨lp, lr, _, node, one, rc⟩ := hs
  -- `self`'s two bits aside, sent' has exactly sent's bits
  have same : ∀ i, i ≠ 2 * self → i ≠ 2 * self + 1 → sent'.testBit i = s.sent.testBit i := by
    intro i h1 h2
    cases e : s.sent.testBit i
    · cases e' : sent'.testBit i
      · rfl
      · rcases hnew i e' with h | h | h
        · rw [e] at h; exact absurd h (by simp)
        · exact absurd h h1
        · exact absurd h h2
    · exact hmono i e
  have hm : ∀ i, (s.sent ||| 192).testBit i = true → (sent' ||| 192).testBit i = true := by
    intro i; simp only [Nat.testBit_or, Bool.or_eq_true]; exact fun h => h.elim (fun h => Or.inl (hmono i h)) Or.inr
  refine ⟨by simp [lp], by simp [lr], h64, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp only
    rw [get_set _ _ _ _ lp hq]
    split
    · subst q; exact hnode
    · exact node_mono (node q hq) hmono (same _ (by omega) (by omega)) (same _ (by omega) (by omega))
  · by_cases e : self = q
    · subst e; exact hone
    · rw [same _ (by omega) (by omega), same _ (by omega) (by omega)]; exact one q hq
  · simp only
    rw [get_set _ _ _ _ lr hq]
    split
    · exact sub_mono hr hm
    · exact sub_mono (rc q hq) hm

theorem lt64_set (s k : Nat) (hs : s < 64) (hk : k < 6) : s ||| 1 <<< k < 64 := by
  have : 1 <<< k < 2 ^ 6 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hk
  exact Nat.or_lt_two_pow (by simpa using hs) this

theorem mem_between {lo m r : Nat} (h : r ∈ between lo m) : r &&& m = r := by
  simp only [between, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1

theorem fm : params.faultyMsgs = 192 := by decide
theorem corr : params.corr = List.range 3 := rfl
theorem m3 : params.more3 = 4 := rfl
theorem mm : params.moreMinus = 2 := rfl

theorem inv_step : ∀ a ∈ (spec params).actions, ∀ s, Inv s → ∀ t ∈ a.2 s, Inv t := by
  intro a ha s hs t ht
  simp only [spec, List.mem_singleton] at ha
  subst ha
  simp only [corr, List.mem_flatMap, List.mem_range] at ht
  obtain ⟨self, hself, ht⟩ := ht
  simp only [step, List.mem_flatMap, fm] at ht
  obtain ⟨r, hr, ht⟩ := ht
  have hr := mem_between hr
  have hn := hs.node self hself
  have h64 := hs.b64
  have hrefl : ∀ i, s.sent.testBit i = true → s.sent.testBit i = true := fun _ h => h
  have hsame : ∀ i, s.sent.testBit i = true → s.sent.testBit i = true ∨ i = 2 * self ∨ i = 2 * self + 1 :=
    fun _ h => Or.inl h
  have hsr : ∀ i, r.testBit i = true → (s.sent ||| 192).testBit i = true := fun _ h => sub_bit hr h
  simp only [List.mem_append, List.mem_singleton] at ht
  -- a step that sends nothing, to state v
  have keep : ∀ v, NodeOK v self s.sent → Inv ⟨s.pc.set self v, s.rcvd.set self r, s.sent⟩ := fun v hv =>
    inv_go s hs self hself r hr v s.sent hrefl hsame h64 (hs.one self hself) hv
  rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · -- V0: send ECHO0
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    have hv := hn.v (Or.inl hc)
    apply inv_go s hs self hself r hr "S0" _
    · intro i h; rw [tb_set]; simp [h]
    · intro i h; rw [tb_set] at h; simp at h
      rcases h with h | h
      · exact Or.inl h
      · omega
    · exact lt64_set _ _ h64 (by omega)
    · rw [tb_set, tb_set]; simp [hv.1, hv.2]
    · refine ⟨by simp [pcs], by simp, fun _ => by rw [tb_set]; simp, by simp, by simp, by simp, by simp, by simp⟩
  · -- V1: send ECHO1
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    have hv := hn.v (Or.inr hc)
    apply inv_go s hs self hself r hr "S1" _
    · intro i h; rw [tb_set]; simp [h]
    · intro i h; rw [tb_set] at h; simp at h
      rcases h with h | h
      · exact Or.inl h
      · omega
    · exact lt64_set _ _ h64 (by omega)
    · rw [tb_set, tb_set]; simp [hv.1, hv.2]; try omega
    · refine ⟨by simp [pcs], by simp, by simp, fun _ => by rw [tb_set]; simp, by simp, by simp, by simp, by simp⟩
  · -- decide 0
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    exact keep "D0" ⟨by simp [pcs], by simp, by simp, by simp,
      fun _ => Nat.le_trans hc.2.2 (count0_mono hsr), by simp, by simp, by simp⟩
  · -- decide 1
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    exact keep "D1" ⟨by simp [pcs], by simp, by simp, by simp, by simp,
      fun _ => Nat.le_trans hc.2.2 (count1_mono hsr), by simp, by simp⟩
  · -- underlie 0
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    exact keep "U0" ⟨by simp [pcs], by simp, by simp, by simp, by simp, by simp,
      fun _ => two0 hr hc.2.2.1, by simp⟩
  · -- underlie 1
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    exact keep "U1" ⟨by simp [pcs], by simp, by simp, by simp, by simp, by simp, by simp,
      fun _ => two1 hr hc.2.2.1⟩
  · -- both counts high: keep the own echo's value
    rw [List.mem_ite_nil_right] at ht
    obtain ⟨hc, ht⟩ := ht
    simp only [List.mem_singleton] at ht; subst ht
    split
    · rename_i h0
      exact keep "U0" ⟨by simp [pcs], by simp, by simp, by simp, by simp, by simp,
        fun _ => ⟨self, hself, hn.s0 h0⟩, by simp⟩
    · rename_i h0
      have h1 : s.pc[self]! = "S1" := hc.1.resolve_left h0
      exact keep "U1" ⟨by simp [pcs], by simp, by simp, by simp, by simp, by simp, by simp,
        fun _ => ⟨self, hself, hn.s1 h1⟩⟩
  · -- only receive
    subst ht
    have := keep s.pc[self]! hn
    have e : s.pc.set self s.pc[self]! = s.pc := by
      rw [getElem!_pos s.pc self (by rw [hs.lp]; exact hself)]; exact List.set_getElem_self _
    rwa [e] at this

theorem mem_funs {vs : List α} : ∀ {n} {f : List α}, f ∈ funs vs n → f.length = n ∧ ∀ x ∈ f, x ∈ vs
  | 0, f, h => by simp [funs] at h; subst h; simp
  | n + 1, f, h => by
    simp only [funs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, hg, v, hv, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_funs hg
    refine ⟨by simp [h1], fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact hv

theorem inv_init : ∀ s ∈ (spec params).init, Inv s := by
  intro s hs
  simp only [spec, corr, List.mem_map] at hs
  obtain ⟨pc, hpc, rfl⟩ := hs
  obtain ⟨hl, hv⟩ := mem_funs hpc
  simp only [List.length_range] at hl
  refine ⟨hl, by simp, by simp, fun q hq => ?_, fun q hq => by simp, fun q hq => ?_⟩
  · have hm : pc[q]! ∈ ["V0", "V1"] := by
      rw [getElem!_pos pc q (by omega)]; exact hv _ (List.getElem_mem _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine ⟨by rcases hm with h | h <;> simp [h, pcs], fun _ => by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hm <;> simp at hm
  · rw [getElem!_pos _ q (by simp; omega)]; simp

/-- What the invariant gives: the five invariants of bosco.cfg. -/
theorem inv_props (s : St) (h : Inv s) : ∀ p ∈ invariants params, p.2 s = true := by
  obtain ⟨lp, lr, h64, node, one, rc⟩ := h
  have pc3 : ∀ x ∈ s.pc, ∃ q < 3, s.pc[q]! = x := fun x hx => by
    obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.mp hx
    exact ⟨q, by omega, by rw [getElem!_pos s.pc q hq]; exact e⟩
  -- deciding 0 rules out deciding 1 and underlying 1; and the reverse
  have no01 : ∀ q < 3, ∀ q' < 3, s.pc[q]! = "D0" → s.pc[q']! = "D1" ∨ s.pc[q']! = "U1" → False := by
    intro q hq q' hq' h0 h1
    obtain ⟨a, b, c⟩ := four0 ((node q hq).d0 h0)
    have : ∃ k < 3, s.sent.testBit (2 * k + 1) = true := by
      rcases h1 with h1 | h1
      · obtain ⟨d, _, _⟩ := four1 ((node q' hq').d1 h1); exact ⟨0, by omega, d⟩
      · exact (node q' hq').u1 h1
    obtain ⟨k, hk, e⟩ := this
    match k, hk with
    | 0, _ => exact one 0 (by omega) ⟨a, e⟩
    | 1, _ => exact one 1 (by omega) ⟨b, e⟩
    | 2, _ => exact one 2 (by omega) ⟨c, e⟩
  have no10 : ∀ q < 3, ∀ q' < 3, s.pc[q]! = "D1" → s.pc[q']! = "U0" → False := by
    intro q hq q' hq' h1 h0
    obtain ⟨a, b, c⟩ := four1 ((node q hq).d1 h1)
    obtain ⟨k, hk, e⟩ := (node q' hq').u0 h0
    match k, hk with
    | 0, _ => exact one 0 (by omega) ⟨e, a⟩
    | 1, _ => exact one 1 (by omega) ⟨e, b⟩
    | 2, _ => exact one 2 (by omega) ⟨e, c⟩
  have lemmaOK : ∀ d o, (∀ q < 3, ∀ q' < 3, s.pc[q]! = d → s.pc[q']! = o → False) → lemma s d o = true := by
    intro d o hno
    simp only [lemma, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
      decide_eq_true_eq]
    by_cases hd : ∃ x ∈ s.pc, x = d
    · right
      obtain ⟨x, hx, rfl⟩ := hd
      obtain ⟨q, hq, e⟩ := pc3 x hx
      intro y hy ey
      obtain ⟨q', hq', e'⟩ := pc3 y hy
      exact hno q hq q' hq' e (e'.trans ey)
    · left
      intro x hx e
      exact hd ⟨x, hx, by simpa using e⟩
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, show (4 : Nat) ^ params.n = 256 from rfl]
    refine ⟨⟨by omega, fun x hx => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := pc3 x hx
      simpa [pcs] using (node q hq).typ
    · obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.mp hx
      have := rc q (by omega)
      rw [getElem!_pos s.rcvd q hq, e] at this
      have hle : x ≤ s.sent ||| 192 := by rw [← this]; exact Nat.and_le_right
      have : s.sent ||| 192 < 2 ^ 8 := Nat.or_lt_two_pow (by omega) (by decide)
      simp; omega
  · exact lemmaOK _ _ fun q hq q' hq' h0 h1 => no01 q hq q' hq' h0 (Or.inl h1)
  · exact lemmaOK _ _ fun q hq q' hq' h1 h0 => no01 q' hq' q hq h0 (Or.inl h1)
  · exact lemmaOK _ _ fun q hq q' hq' h0 h1 => no01 q hq q' hq' h0 (Or.inr h1)
  · exact lemmaOK _ _ fun q hq q' hq' h1 h0 => no10 q hq q' hq' h1 h0

/-- bosco.cfg (N = 4, T = 1, F = 1): `TypeOK`, `Lemma3_0`, `Lemma3_1`, `Lemma4_0` and `Lemma4_1` in every
reachable state, all 1,072,452 of them. -/
theorem bosco_invariants : ∀ s, (spec params).toSpec.Reachable s → ∀ p ∈ invariants params, p.2 s = true :=
  fun s hs => inv_props s (invariant _ Inv inv_init inv_step s hs)

/-- info: 'TlaExamples.Proofs.Bosco.bosco_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bosco_invariants

end TlaExamples.Proofs.Bosco
