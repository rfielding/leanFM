import TlaExamples.Byihive

/-! # byihive's voucher protocols: every invariant, proved for every size

What is proved, each for every number of vouchers and (for the two-phase-commit modules) every number
of parties on each side, where TLC checks three of each:

* VoucherLifeCycle.cfg: VTypeOK and VConsistent (`VoucherLifeCycle_invariants`). The strengthening
  (`C`) lists, per voucher, the pairs of states that go together; each action moves one voucher from
  one pair to another.
* VoucherCancel.cfg, VoucherIssue.cfg, VoucherRedeem.cfg and VoucherTransfer.cfg: VTPTypeOK and
  VTPConsistent (`twoPhase_invariants`, one theorem for the four modules, which share one shape).

The insight for the two-phase commit (`TInv`): VTPConsistent (no party committed while another
aborted) holds because no party ever commits. A commit needs every party "Prepared" (`c`), "Prepared"
is recorded only for a party that sent the message (`pa`, `pb`), and a party sends it only on moving to
state 1 (`ma`, `mb`), which it never leaves. `ARcvCommitMsg` and `BRcvCommitMsg` need the party still in
state 0, so once a commit is made they are never enabled (`no_commit_a`, `no_commit_b`).
This is in the original specifications, not the transliteration: VoucherCancel.tla's `HRcvCancelMsg(h)`
needs `hState[h] = "holding"`, while the VTP cancels only when `vtpCPrepared = H \cup I`, after every holder
has moved to "prepared". So no party ever reaches the committed outcome, and VTPConsistent holds vacuously:
a proof shows this at once, where TLC's search, finding no violation, reports success.

The how-to: per-index facts over lists of any length use `getElem!_set'` (reading a list after a
`set`), and `mem_getElem!` turns a `List.all` over the entries back into one over the indexes. -/

namespace TlaExamples.Proofs.Byihive
open LeanFM.Inductive TlaExamples.Byihive

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (a : α) :
    (l.set i a)[j]! = if i = j ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · simp [h]

/-- Every entry of a list is its entry at some index. -/
theorem mem_getElem! {α : Type} [Inhabited α] {l : List α} {x : α} (h : x ∈ l) : ∃ i < l.length, l[i]! = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [hi]⟩

/-! ## VoucherLifeCycle -/

/-- The voucher states that go together. -/
def C (st lc : Nat) : Prop := (st = 0 ∧ lc = 0) ∨ (st = 1 ∧ lc = 1) ∨ (st = 2 ∧ lc = 2) ∨ (st = 3 ∧ lc = 2)

def LInv (nV : Nat) (s : LC) : Prop :=
  s.vState.length = nV ∧ s.vlcState.length = nV ∧ ∀ v < nV, C s.vState[v]! s.vlcState[v]!

theorem lInv_reachable (nV : Nat) : ∀ s, (lifeCycle nV).toSpec.Reachable s → LInv nV s := by
  apply invariant
  · simp only [lifeCycle, List.mem_singleton, forall_eq]
    refine ⟨by simp, by simp, fun v hv => ?_⟩
    simp [hv, C]
  · simp only [lifeCycle, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.mem_filterMap, List.mem_range]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro s ⟨h1, h2, hc⟩ t ⟨v, hv, ht⟩ <;> split at ht <;>
      (try (simp at ht; done))
    all_goals simp only [Option.some.injEq] at ht; subst ht
    all_goals
      first
      | exact ⟨h1, h2, hc⟩
      | refine ⟨by simp [h1], by simp [h2], fun w hw => ?_⟩
        simp only [getElem!_set', h1, h2]
        by_cases hvw : v = w
        · subst hvw; simp [hv, C]
        · rw [ite_eq_right (by simp [hvw]), ite_eq_right (by simp [hvw])]; exact hc w hw

/-- VoucherLifeCycle.cfg, for every number of vouchers: VTypeOK and VConsistent. -/
theorem VoucherLifeCycle_invariants (nV : Nat) : ∀ s, (lifeCycle nV).toSpec.Reachable s →
    vTypeOK s = true ∧ vConsistent s = true := by
  intro s hs
  obtain ⟨h1, h2, hc⟩ := lInv_reachable nV s hs
  simp only [vTypeOK, vConsistent, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_getElem! hx
    rcases hc i (by omega) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · obtain ⟨i, hi, rfl⟩ := mem_getElem! hx
    rcases hc i (by omega) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · rcases hc v (by omega) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-! ## The two-phase-commit modules -/

/-- The inductive invariant of `twoPhase`. The insight: a committed party is impossible, not merely
consistent. A commit needs every party's "Prepared" (`c`, `pa`, `pb`), a party sends it only on
preparing (`ma`, `mb`), and a prepared party never leaves state 1, so `ARcvCommitMsg` and
`BRcvCommitMsg`, which need a party still in state 0, never fire after a commit. -/
structure TInv (nV n : Nat) (s : St) : Prop where
  lv : s.vState.length = nV
  llc : s.vlcState.length = nV
  la : s.aState.length = n
  lb : s.bState.length = n
  lp : s.prepared.length = 2 * n
  lma : s.msgA.length = n
  lmb : s.msgB.length = n
  v : ∀ x ∈ s.vState, x ≤ 1
  vlc : ∀ x ∈ s.vlcState, x ≤ 1
  a : ∀ h < n, s.aState[h]! = 0 ∨ s.aState[h]! = 1 ∨ s.aState[h]! = 3
  b : ∀ i < n, s.bState[i]! = 0 ∨ s.bState[i]! = 1 ∨ s.bState[i]! = 3
  ma : ∀ h < n, s.msgA[h]! = true → s.aState[h]! = 1
  mb : ∀ i < n, s.msgB[i]! = true → s.bState[i]! = 1
  pa : ∀ h < n, s.prepared[h]! = true → s.msgA[h]! = true
  pb : ∀ i < n, s.prepared[n + i]! = true → s.msgB[i]! = true
  c : s.msgCommit = true → ∀ j < 2 * n, s.prepared[j]! = true

theorem replicate_false (k j : Nat) : (List.replicate k false)[j]! = false := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem tInv_init (nV n : Nat) (cv : Bool) : ∀ s ∈ (twoPhase nV n cv).init, TInv nV n s := by
  simp only [twoPhase, List.mem_singleton, forall_eq]
  constructor <;> intros <;> simp_all [List.mem_replicate]
  all_goals rename_i hp; rw [List.getElem?_replicate] at hp; split at hp <;> simp at hp

theorem getElem!_mem {α : Type} [Inhabited α] {l : List α} {j : Nat} (hj : j < l.length) : l[j]! ∈ l := by
  simp [hj]

/-- `s.prepared.all id`, the commit's guard, as every index prepared. -/
theorem all_prepared {l : List Bool} (h : l.all id = true) : ∀ j < l.length, l[j]! = true := by
  intro j hj
  simp only [List.all_eq_true, id] at h
  exact h _ (getElem!_mem hj)

/-- A party still in state 0 has sent no "Prepared", so no commit has been made. -/
theorem no_commit_a {nV n : Nat} {s : St} (hs : TInv nV n s) {h : Nat} (hh : h < n) (h0 : s.aState[h]! = 0)
    (hc : s.msgCommit = true) : False := by
  have := hs.ma h hh (hs.pa h hh (hs.c hc h (by omega)))
  omega
theorem no_commit_b {nV n : Nat} {s : St} (hs : TInv nV n s) {i : Nat} (hi : i < n) (h0 : s.bState[i]! = 0)
    (hc : s.msgCommit = true) : False := by
  have := hs.mb i hi (hs.pb i hi (hs.c hc (n + i) (by omega)))
  omega

theorem tInv_reachable (nV n : Nat) (cv : Bool) : ∀ s, (twoPhase nV n cv).toSpec.Reachable s → TInv nV n s := by
  apply invariant _ _ (tInv_init nV n cv)
  simp only [twoPhase, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_filterMap, List.mem_flatMap, List.mem_range]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the actions of one party (or the voucher) first: ∃ index, a guarded successor
  all_goals first
    | rintro s hs t ⟨k, hk, ht⟩
      split at ht
      case isFalse => simp at ht
      simp only [Option.some.injEq] at ht; subst ht
      rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
    | rintro s hs t ⟨k, hk, i, hi, ht⟩
      split at ht
      case isFalse => simp at ht
      simp only [Option.some.injEq] at ht; subst ht
      rename_i hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
  · -- VTPCommit
    have hp := all_prepared hg.2
    refine { hs with lv := ?_, llc := ?_, v := ?_, vlc := ?_, c := (fun _ j hj => hp j (by rw [hs.lp]; exact hj)) } <;>
      cases cv <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_set, hs.lv, hs.llc]
    all_goals first
      | exact hs.v | exact hs.vlc
      | intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · first | exact hs.v x hx | exact hs.vlc x hx
        · omega
  · -- VTPAbort
    cases hs; constructor <;> assumption
  · -- VTPRcvPrepared(k, i): both prepared, each having sent its "Prepared"
    refine { hs with lp := (by simp [hs.lp]), pa := (fun j hj hp => ?_), pb := (fun j hj hp => ?_),
                     c := (fun hc j hj => ?_) } <;> simp only [getElem!_set', List.length_set, hs.lp] at *
    · split at hp
      · omega
      · split at hp
        · rename_i h; obtain ⟨rfl, -⟩ := h; exact hg.1.2
        · exact hs.pa j hj hp
    · split at hp
      · rename_i h; obtain ⟨h, -⟩ := h; have : i = j := by omega
        subst this; exact hg.2
      · split at hp
        · omega
        · exact hs.pb j hj hp
    · split
      · rfl
      · split
        · rfl
        · exact hs.c hc j hj
  · -- APrepare(k)
    refine { hs with la := (by simp [hs.la]), lma := (by simp [hs.lma]), a := (fun j hj => ?_),
                     ma := (fun j hj hm => ?_), pa := (fun j hj hp => ?_) } <;> simp only [getElem!_set', hs.la, hs.lma] at *
    · split
      · omega
      · exact hs.a j hj
    · split
      · rfl
      · split at hm
        · omega
        · exact hs.ma j hj hm
    · split
      · rfl
      · exact hs.pa j hj hp
  · -- AChooseToAbort(k)
    have h0 : s.aState[k]! = 0 := by first | exact hg.2 | exact hg.1.2
    refine { hs with la := (by simp [hs.la]), a := (fun j hj => ?_),
                     ma := (fun j hj hm => ?_) } <;> simp only [getElem!_set', hs.la] at *
    · split
      · omega
      · exact hs.a j hj
    · split
      · rename_i h; obtain ⟨rfl, -⟩ := h; have := hs.ma _ hj hm; omega
      · exact hs.ma j hj hm
  · -- ARcvAbortMsg(k)
    have h0 : s.aState[k]! = 0 := by first | exact hg.2 | exact hg.1.2
    refine { hs with la := (by simp [hs.la]), a := (fun j hj => ?_),
                     ma := (fun j hj hm => ?_) } <;> simp only [getElem!_set', hs.la] at *
    · split
      · omega
      · exact hs.a j hj
    · split
      · rename_i h; obtain ⟨rfl, -⟩ := h; have := hs.ma _ hj hm; omega
      · exact hs.ma j hj hm
  · -- ARcvCommitMsg(k): never enabled
    exact (no_commit_a hs hk hg.1 hg.2).elim
  · -- BPrepare(k)
    refine { hs with lb := (by simp [hs.lb]), lmb := (by simp [hs.lmb]), b := (fun j hj => ?_),
                     mb := (fun j hj hm => ?_), pb := (fun j hj hp => ?_) } <;>
      simp only [getElem!_set', hs.lb, hs.lmb] at *
    · split
      · omega
      · exact hs.b j hj
    · split
      · rfl
      · split at hm
        · omega
        · exact hs.mb j hj hm
    · split
      · rfl
      · exact hs.pb j hj hp
  · -- BChooseToAbort(k)
    have h0 : s.bState[k]! = 0 := by first | exact hg.2 | exact hg.1.2
    refine { hs with lb := (by simp [hs.lb]), b := (fun j hj => ?_),
                     mb := (fun j hj hm => ?_) } <;> simp only [getElem!_set', hs.lb] at *
    · split
      · omega
      · exact hs.b j hj
    · split
      · rename_i h; obtain ⟨rfl, -⟩ := h; have := hs.mb _ hj hm; omega
      · exact hs.mb j hj hm
  · -- BRcvAbortMsg(k)
    have h0 : s.bState[k]! = 0 := by first | exact hg.2 | exact hg.1.2
    refine { hs with lb := (by simp [hs.lb]), b := (fun j hj => ?_),
                     mb := (fun j hj hm => ?_) } <;> simp only [getElem!_set', hs.lb] at *
    · split
      · omega
      · exact hs.b j hj
    · split
      · rename_i h; obtain ⟨rfl, -⟩ := h; have := hs.mb _ hj hm; omega
      · exact hs.mb j hj hm
  · -- BRcvCommitMsg(k): never enabled
    exact (no_commit_b hs hk hg.1 hg.2).elim


/-- VoucherCancel.cfg, VoucherIssue.cfg, VoucherRedeem.cfg (`cv = true`) and VoucherTransfer.cfg
(`cv = false`), for every number of vouchers and of parties on each side: VTPTypeOK and
VTPConsistent. -/
theorem twoPhase_invariants (nV n : Nat) (cv : Bool) : ∀ s, (twoPhase nV n cv).toSpec.Reachable s →
    vtpTypeOK s = true ∧ vtpConsistent s = true := by
  intro s hs
  have h := tInv_reachable nV n cv s hs
  have aOK : ∀ x ∈ s.aState, x = 0 ∨ x = 1 ∨ x = 3 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_getElem! hx; exact h.a i (by rw [← h.la]; exact hi)
  have bOK : ∀ x ∈ s.bState, x = 0 ∨ x = 1 ∨ x = 3 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_getElem! hx; exact h.b i (by rw [← h.lb]; exact hi)
  simp only [vtpTypeOK, vtpConsistent, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨h.v, h.vlc⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, fun a ha b hb => ⟨?_, ?_⟩⟩
  · have := aOK x hx; omega
  · have := bOK x hx; omega
  · exact Or.inl (by have := aOK a ha; omega)
  · exact Or.inr (by have := bOK b hb; omega)

/-- info: 'TlaExamples.Proofs.Byihive.VoucherLifeCycle_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms VoucherLifeCycle_invariants
/-- info: 'TlaExamples.Proofs.Byihive.twoPhase_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms twoPhase_invariants

end TlaExamples.Proofs.Byihive
