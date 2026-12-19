import TlaExamples.Byzpaxos

/-! # byzpaxos VoteProof: its invariants and Consensus, for any constants

VoteProof.cfg checks `TypeOK` and `VInv1` to `VInv4` for two values, three acceptors, four quorums and
ballots 0..2 (6962 states). Here they hold in every reachable state of `voting k` for every `k`: any
number of acceptors, values and ballots and any quorums (`VoteProof_invariants`). From them, when every
two quorums share an acceptor, at most one value is ever chosen (`chosen_unique`; `VoteProof_consensus`
for the config's quorums), the theorem VoteProof.tla's TLAPS proof is written for.

The transliteration computes `SafeAt` with a loop over ballots; `safeAt_eq` turns the loop into a
recursion (`arr`, `SA`), each ballot's answer from those below it. The invariants are inductive as
VoteProof.tla states them, with `VInv4` read as no vote above an acceptor's ballot (`Inv`). `SafeAt` is
stable under every step, by induction over ballots (`SA_mono`): ballots only rise, and a new vote is
never below its acceptor's ballot (`Grows`). Consensus follows by Lamport's argument (`safe_chosen`):
a quorum that made `v` safe at `b` shares an acceptor with any quorum that chose below `b`. -/

namespace TlaExamples.Proofs.ByzpaxosVoteProof
open LeanFM.Inductive TlaExamples.Byzpaxos

/-- One pass of `safeAt`'s loop: whether `v` is safe at ballot `bb`, given the answers below it. -/
def ok (k : VConsts) (s : VSt) (v bb : Nat) (sa : Array Bool) : Bool :=
  bb = 0 || k.quorums.any fun q =>
    (q.all fun a => s.maxBal.getD a (-1) ≥ (bb : Int)) &&
    ((List.range (bb + 1)).any fun c1 =>
      let cOk := c1 = 0 || (sa.getD (c1 - 1) false &&
        q.all fun a => (List.range k.values).all fun w => !votedFor s a (c1 - 1) w || w = v)
      cOk && (List.range' c1 (bb - c1)).all fun d => q.all fun a => didNotVoteIn k s a d)

/-- The loop's array after its first `j` passes. -/
def arr (k : VConsts) (s : VSt) (v : Nat) : Nat → Array Bool
  | 0 => #[]
  | j + 1 => (arr k s v j).push (ok k s v j (arr k s v j))

theorem arr_foldl (k : VConsts) (s : VSt) (v n : Nat) :
    arr k s v n = (List.range' 0 n).foldl (fun sa bb => sa.push (ok k s v bb sa)) #[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, ← ih]
    simp [arr]

theorem safeAt_eq (k : VConsts) (s : VSt) (b v : Nat) : safeAt k s b v = (arr k s v (b + 1)).getD b false := by
  rw [arr_foldl]
  simp [safeAt, ok]

/-- VoteProof's `SafeAt(b, v)`, as the loop computes it. -/
def SA (k : VConsts) (s : VSt) (v b : Nat) : Bool := (arr k s v (b + 1)).getD b false

theorem arr_size (k : VConsts) (s : VSt) (v j : Nat) : (arr k s v j).size = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [arr, ih]

theorem arr_getD (k : VConsts) (s : VSt) (v : Nat) {i j : Nat} (h : i < j) :
    (arr k s v j).getD i false = SA k s v i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i < j
    · rw [← ih hij]
      simp [arr, Array.getD, arr_size, hij, Array.getElem_push]; omega
    · have : i = j := by omega
      subst this
      rfl

theorem SA_eq (k : VConsts) (s : VSt) (v b : Nat) : SA k s v b = ok k s v b (arr k s v b) := by
  simp [SA, arr, Array.getD, arr_size, Array.getElem_push]

/-- What a step does that `SafeAt` cannot notice: ballots only rise, and a new vote is never below its
acceptor's ballot. -/
structure Grows (s t : VSt) : Prop where
  bal : ∀ a : Nat, s.maxBal[a]?.getD (-1) ≤ t.maxBal[a]?.getD (-1)
  vote : ∀ a c w : Nat, votedFor t a c w = true → votedFor s a c w = true ∨ s.maxBal[a]?.getD (-1) ≤ (c : Int)

theorem ok_mono {k : VConsts} {s t : VSt} (g : Grows s t) {v bb : Nat} {sa sb : Array Bool}
    (hsa : ∀ i < bb, sa[i]?.getD false = true → sb[i]?.getD false = true)
    (h : ok k s v bb sa = true) : ok k t v bb sb = true := by
  simp [ok] at h ⊢
  rcases h with h | ⟨q, hq, hmax, c1, hc1, hc, hd⟩
  · exact .inl h
  · refine .inr ⟨q, hq, fun a ha => Int.le_trans (hmax a ha) (g.bal a), c1, hc1, ?_, ?_⟩
    · by_cases c0 : c1 = 0
      · exact .inl c0
      · rcases hc with h0 | ⟨hs, hw⟩
        · exact absurd h0 c0
        refine .inr ⟨hsa (c1 - 1) (by omega) hs, fun a ha w hw' => ?_⟩
        by_cases hvt : votedFor t a (c1 - 1) w = true
        · rcases g.vote a _ w hvt with ho | hlow
          · rcases hw a ha w hw' with h | h
            · simp_all
            · exact .inr h
          · have := hmax a ha; omega
        · exact .inl (by simpa using hvt)
    · intro d h1 h2 a ha
      have hn := hd d h1 h2 a ha
      simp only [didNotVoteIn, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hn ⊢
      intro w hw
      by_cases hvt : votedFor t a d w = true
      · rcases g.vote a d w hvt with ho | hlow
        · simp_all
        · have := hmax a ha; omega
      · simpa using hvt

theorem getD' (a : Array Bool) (i : Nat) : a[i]?.getD false = a.getD i false := by
  unfold Array.getD; split <;> simp [*]

/-- `SafeAt` is stable under a step that `Grows`. -/
theorem SA_mono {k : VConsts} {s t : VSt} (g : Grows s t) (v : Nat) :
    ∀ b, SA k s v b = true → SA k t v b = true := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro h
    rw [SA_eq] at h ⊢
    refine ok_mono g (fun i hi hs => ?_) h
    rw [getD', arr_getD _ _ _ hi] at hs ⊢
    exact ih i hi hs

theorem mem_ins (x y : Nat × Nat) (l : List (Nat × Nat)) : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  unfold ins
  split
  · rename_i h
    simp only [List.contains_iff_mem] at h
    constructor
    · exact .inr
    · rintro (rfl | h') <;> assumption
  · simp [List.mem_mergeSort]

theorem votedFor_iff (s : VSt) (a c w : Nat) : votedFor s a c w = true ↔ (c, w) ∈ s.votes[a]?.getD [] := by
  simp [votedFor, List.getD_eq_getElem?_getD]

theorem votedFor_lt {s : VSt} {a c w : Nat} (h : votedFor s a c w = true) : a < s.votes.length := by
  rw [votedFor_iff] at h
  refine Classical.byContradiction fun hn => ?_
  rw [List.getElem?_eq_none (by omega)] at h
  exact List.not_mem_nil h

theorem getD_set {α : Type} (l : List α) (i j : Nat) (x d : α) :
    (l.set i x)[j]?.getD d = if i = j ∧ i < l.length then x else l[j]?.getD d := by
  rw [List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · simp [h]

theorem mem_set_or {α : Type} {l : List α} {i : Nat} {x y : α} (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact .inr h
  · exact .inl h

/-- VoteProof.cfg's invariants, as Props, with `VInv4` read as: no vote above an acceptor's ballot. -/
structure Inv (k : VConsts) (s : VSt) : Prop where
  lv : s.votes.length = k.acceptors
  lm : s.maxBal.length = k.acceptors
  tv : ∀ a c w, votedFor s a c w = true → c < k.ballots ∧ w < k.values
  tm : ∀ x ∈ s.maxBal, -1 ≤ x ∧ x < k.ballots
  i4 : ∀ a c w, votedFor s a c w = true → (c : Int) ≤ s.maxBal[a]?.getD (-1)
  i3 : ∀ a₁ a₂ c w₁ w₂, votedFor s a₁ c w₁ = true → votedFor s a₂ c w₂ = true → w₁ = w₂
  i2 : ∀ a c w, votedFor s a c w = true → SA k s w c = true

theorem inv_raise {k : VConsts} {s : VSt} (inv : Inv k s) {self b : Nat} (hb : b < k.ballots)
    (hgt : s.maxBal[self]?.getD (-1) < (b : Int)) :
    Inv k { votes := s.votes, maxBal := s.maxBal.set self (b : Int) } := by
  have hbal : ∀ a : Nat, s.maxBal[a]?.getD (-1) ≤ (s.maxBal.set self (b : Int))[a]?.getD (-1) := by
    intro a
    rw [getD_set]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; omega
    · omega
  have g : Grows s { votes := s.votes, maxBal := s.maxBal.set self (b : Int) } :=
    ⟨hbal, fun a c w h => .inl h⟩
  refine ⟨inv.lv, by simp [inv.lm], inv.tv, ?_, ?_, inv.i3, ?_⟩
  · intro x hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tm x hx
  · intro a c w h
    exact Int.le_trans (inv.i4 a c w h) (hbal a)
  · intro a c w h
    exact SA_mono g w c (inv.i2 a c w h)

theorem inv_vote {k : VConsts} {s : VSt} (inv : Inv k s) {self b v : Nat} (hself : self < k.acceptors)
    (hb : b < k.ballots) (hv : v < k.values)
    (g1 : s.maxBal[self]?.getD (-1) ≤ (b : Int)) (g2 : didNotVoteIn k s self b = true)
    (g3 : ∀ x, x < k.acceptors → x = self ∨ ∀ w, w < k.values → votedFor s x b w = false ∨ w = v)
    (g4 : safeAt k s b v = true) :
    Inv k { votes := s.votes.set self (ins (b, v) (s.votes[self]?.getD [])), maxBal := s.maxBal.set self (b : Int) } := by
  let t : VSt := { votes := s.votes.set self (ins (b, v) (s.votes[self]?.getD [])), maxBal := s.maxBal.set self (b : Int) }
  have hvf : ∀ a c w, votedFor t a c w = true ↔ votedFor s a c w = true ∨ (a = self ∧ c = b ∧ w = v) := by
    intro a c w
    simp only [votedFor_iff, t, getD_set, inv.lv]
    by_cases ha : self = a
    · subst ha; simp [hself, mem_ins]; exact or_comm
    · simp [ha, Ne.symm ha]
  have hbal : ∀ a : Nat, t.maxBal[a]?.getD (-1) = if self = a then (b : Int) else s.maxBal[a]?.getD (-1) := by
    intro a
    simp only [t, getD_set, inv.lm, hself, and_true]
  have g : Grows s t := by
    refine ⟨fun a => ?_, fun a c w h => ?_⟩
    · rw [hbal]; split
      · subst_vars; exact g1
      · omega
    · rcases (hvf a c w).1 h with h | ⟨rfl, rfl, rfl⟩
      · exact .inl h
      · exact .inr g1
  have hnone : ∀ w, w < k.values → votedFor s self b w = false := by
    intro w hw
    simp only [didNotVoteIn, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at g2
    exact g2 w hw
  refine ⟨by simp [inv.lv], by simp [inv.lm], ?_, ?_, ?_, ?_, ?_⟩
  · intro a c w h
    rcases (hvf a c w).1 h with h | ⟨_, rfl, rfl⟩
    · exact inv.tv a c w h
    · exact ⟨hb, hv⟩
  · intro x hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tm x hx
  · intro a c w h
    rw [hbal]
    rcases (hvf a c w).1 h with o | ⟨rfl, rfl, rfl⟩
    · split
      · subst_vars; exact Int.le_trans (inv.i4 _ c w o) g1
      · exact inv.i4 a c w o
    · simp
  · intro a₁ a₂ c w₁ w₂ h₁ h₂
    rcases (hvf _ _ _).1 h₁ with o₁ | ⟨ha₁, hc₁, hw₁⟩ <;> rcases (hvf _ _ _).1 h₂ with o₂ | ⟨ha₂, hc₂, hw₂⟩
    · exact inv.i3 _ _ _ _ _ o₁ o₂
    · subst hc₂ hw₂
      rcases g3 a₁ (inv.lv ▸ votedFor_lt o₁) with rfl | h
      · simp [hnone w₁ (inv.tv _ _ _ o₁).2] at o₁
      · rcases h w₁ (inv.tv _ _ _ o₁).2 with h | h
        · simp [h] at o₁
        · exact h
    · subst hc₁ hw₁
      rcases g3 a₂ (inv.lv ▸ votedFor_lt o₂) with rfl | h
      · simp [hnone w₂ (inv.tv _ _ _ o₂).2] at o₂
      · rcases h w₂ (inv.tv _ _ _ o₂).2 with h | h
        · simp [h] at o₂
        · exact h.symm
    · rw [hw₁, hw₂]
  · intro a c w h
    rcases (hvf a c w).1 h with h | ⟨_, rfl, rfl⟩
    · exact SA_mono g w c (inv.i2 a c w h)
    · refine SA_mono g w c ?_
      rw [safeAt_eq] at g4
      exact g4

/-- The invariant in every reachable state of `voting k`, for any constants `k`. -/
theorem inv_reachable (k : VConsts) : ∀ s, (voting k).toSpec.Reachable s → Inv k s := by
  apply invariant
  · intro s hs
    simp only [voting, List.mem_singleton] at hs
    subst hs
    have none : ∀ a c w, votedFor ⟨List.replicate k.acceptors [], List.replicate k.acceptors (-1)⟩ a c w = false := by
      intro a c w
      simp only [votedFor, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro a c w h; simp [none] at h
    · intro x hx; simp [List.mem_replicate] at hx; omega
    · intro a c w h; simp [none] at h
    · intro _ _ _ _ _ h; simp [none] at h
    · intro a c w h; simp [none] at h
  · intro a ha s inv t ht
    simp only [voting, List.mem_map, List.mem_range] at ha
    obtain ⟨self, hself, rfl⟩ := ha
    simp [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨b, hb, ⟨hgt, rfl⟩ | ⟨v, hv, ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, rfl⟩⟩ := ht
    · exact inv_raise inv hb hgt
    · exact inv_vote inv hself hb hv g1 g2 g3 g4

/-- VoteProof.cfg's invariants (`TypeOK`, `VInv1` to `VInv4`) in every reachable state of `voting k`,
for every number of acceptors, values and ballots and any quorums. -/
theorem VoteProof_invariants (k : VConsts) :
    ∀ s, (voting k).toSpec.Reachable s → ∀ i ∈ votingInvariants k, i.2 s = true := by
  intro s hs i hi
  have inv := inv_reachable k s hs
  have hf : ∀ a c w, votedFor s a c w = false ↔ ¬ votedFor s a c w = true := by simp
  simp only [votingInvariants, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨inv.lv, inv.lm⟩, ?_⟩, fun x hx => ?_⟩
    · intro x hx p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have : votedFor s i p.1 p.2 = true := by
        rw [votedFor_iff, List.getElem?_eq_getElem hi]; exact hp
      have := inv.tv _ _ _ this
      simp [this]
    · exact inv.tm x hx
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq]
    intro a _ b _ v _ w _
    by_cases h₁ : votedFor s a b v = true
    · by_cases h₂ : votedFor s a b w = true
      · exact .inr (inv.i3 _ _ _ _ _ h₁ h₂)
      · exact .inl (.inr (by simpa using h₂))
    · exact .inl (.inl (by simpa using h₁))
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    intro a _ b _ v _
    by_cases h : votedFor s a b v = true
    · exact .inr (by rw [safeAt_eq]; exact inv.i2 a b v h)
    · exact .inl (by simpa using h)
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq]
    intro a _ a' _ b _ v _ w _
    by_cases h₁ : votedFor s a b v = true
    · by_cases h₂ : votedFor s a' b w = true
      · exact .inr (inv.i3 _ _ _ _ _ h₁ h₂)
      · exact .inl (.inr (by simpa using h₂))
    · exact .inl (.inl (by simpa using h₁))
  · simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.getD_eq_getElem?_getD]
    intro a _ b _
    by_cases hb : s.maxBal[a]?.getD (-1) < (b : Int)
    · refine .inr ?_
      simp only [didNotVoteIn, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
      intro w _
      by_cases h : votedFor s a b w = true
      · have := inv.i4 a b w h; omega
      · simpa using h
    · exact .inl hb

/-- A value is chosen when some quorum voted for it in one ballot. -/
def Chosen (k : VConsts) (s : VSt) (v : Nat) : Prop := ∃ b, ∃ q ∈ k.quorums, ∀ a ∈ q, votedFor s a b v = true

/-- Lamport's argument: when `v` is safe at `b` and every two quorums share an acceptor, a value chosen
in a lower ballot is `v`. -/
theorem safe_chosen {k : VConsts} {s : VSt} (inv : Inv k s)
    (hq : ∀ q₁ ∈ k.quorums, ∀ q₂ ∈ k.quorums, ∃ a, a ∈ q₁ ∧ a ∈ q₂) (v : Nat) :
    ∀ b, SA k s v b = true → ∀ c < b, ∀ w, ∀ q₁ ∈ k.quorums, (∀ a ∈ q₁, votedFor s a c w = true) → w = v := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro h c hc w q₁ hq₁ hv
    rw [SA_eq] at h
    simp [ok] at h
    rcases h with h | ⟨q, hqm, _, c1, hc1, hcok, hd⟩
    · omega
    obtain ⟨a, haq, haq₁⟩ := hq q hqm q₁ hq₁
    have hva := hv a haq₁
    by_cases hcc : c1 ≤ c
    · have hn := hd c hcc (by omega) a haq
      simp only [didNotVoteIn, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
      simp [hn w (inv.tv _ _ _ hva).2] at hva
    · rcases hcok with h0 | ⟨hs, hw⟩
      · omega
      rw [getD', arr_getD _ _ _ (by omega)] at hs
      by_cases hce : c = c1 - 1
      · subst hce
        rcases hw a haq w (inv.tv _ _ _ hva).2 with h | h
        · simp [h] at hva
        · exact h
      · exact ih (c1 - 1) (by omega) hs c (by omega) w q₁ hq₁ hv

/-- Consensus: when every two quorums share an acceptor, at most one value is ever chosen, for any
constants. -/
theorem chosen_unique (k : VConsts) (hq : ∀ q₁ ∈ k.quorums, ∀ q₂ ∈ k.quorums, ∃ a, a ∈ q₁ ∧ a ∈ q₂) :
    ∀ s, (voting k).toSpec.Reachable s → ∀ v₁ v₂, Chosen k s v₁ → Chosen k s v₂ → v₁ = v₂ := by
  intro s hs
  have inv := inv_reachable k s hs
  have early : ∀ b₁ b₂ v₁ v₂, ∀ q₁ ∈ k.quorums, ∀ q₂ ∈ k.quorums, (∀ a ∈ q₁, votedFor s a b₁ v₁ = true) →
      (∀ a ∈ q₂, votedFor s a b₂ v₂ = true) → b₁ < b₂ → v₁ = v₂ := by
    intro b₁ b₂ v₁ v₂ q₁ h₁ q₂ h₂ hv₁ hv₂ hlt
    obtain ⟨a, ha, -⟩ := hq q₂ h₂ q₂ h₂
    exact safe_chosen inv hq v₂ b₂ (inv.i2 a b₂ v₂ (hv₂ a ha)) b₁ hlt v₁ q₁ h₁ hv₁
  intro v₁ v₂ ⟨b₁, q₁, h₁, hv₁⟩ ⟨b₂, q₂, h₂, hv₂⟩
  rcases Nat.lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact early _ _ _ _ q₁ h₁ q₂ h₂ hv₁ hv₂ hlt
  · obtain ⟨a, ha₁, ha₂⟩ := hq q₁ h₁ q₂ h₂
    exact inv.i3 _ _ _ _ _ (hv₁ a ha₁) (hv₂ a ha₂)
  · exact (early _ _ _ _ q₂ h₂ q₁ h₁ hv₂ hv₁ hgt).symm

/-- VoteProof.cfg's quorums pairwise intersect, so at most one value is ever chosen there. -/
theorem VoteProof_consensus : ∀ s, (voting voteConsts).toSpec.Reachable s →
    ∀ v₁ v₂, Chosen voteConsts s v₁ → Chosen voteConsts s v₂ → v₁ = v₂ :=
  chosen_unique voteConsts (by decide)

/-- info: 'TlaExamples.Proofs.ByzpaxosVoteProof.chosen_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen_unique

/-- info: 'TlaExamples.Proofs.ByzpaxosVoteProof.VoteProof_consensus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VoteProof_consensus

/-- info: 'TlaExamples.Proofs.ByzpaxosVoteProof.VoteProof_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VoteProof_invariants

end TlaExamples.Proofs.ByzpaxosVoteProof
