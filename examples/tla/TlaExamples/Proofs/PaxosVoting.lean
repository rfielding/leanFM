import TlaExamples.PaxosHowToWinATuringAward

/-! # PaxosHowToWinATuringAward's Voting: its invariant and Consensus, for every instance

MCVoting.cfg checks `Inv` (`TypeOK`, `VotesSafe`, `OneValuePerBallot`) for three acceptors, two values,
the majority quorums and ballots 0..2 (6752 states). Here it holds in every reachable state of
`voting maxBallot` for every number of ballots (`MCVoting_invariants`), and the same invariant holds for
any number of acceptors, any quorums and any values (`inv_reachable`, over `votingOf`, of which `voting`
is an instance by `rfl`). From it, when every two quorums share an acceptor, at most one value is ever
chosen (`chosen_unique`, `MCVoting_consensus`): the Consensus that Voting refines.

No strengthening is needed: `Inv` is inductive as Voting.tla states it. The argument is Lamport's.
`SafeAt(b, v)` is stable: ballots only rise and votes are only added, and a new vote is never below its
acceptor's ballot, so an acceptor that had promised to skip ballot `c` never votes in it (`safe_mono`).
And what a quorum shows makes a vote safe (`shows_safe`, ShowsSafety): below the ballot `c` the quorum
names, `VotesSafe` of the vote it saw; at `c`, `OneValuePerBallot`; above it, the quorum's promises.
Quorum intersection is needed only for Consensus, not for the invariant. -/

namespace TlaExamples.Proofs.PaxosVoting
open LeanFM.Inductive TlaExamples.PaxosHowToWinATuringAward

/-- `Voting!ShowsSafeAt` over any set of values. -/
def showsSafeAtOf (vals : List Nat) (votedFor : Nat → Int → Nat → Bool) (maxBal : Nat → Int)
    (Q : List Nat) (b : Int) (v : Nat) : Bool :=
  Q.all (fun a => maxBal a ≥ b) &&
  ((List.range (b + 1).toNat).map fun (k : Nat) => Int.ofNat k - 1).any fun c =>
    (c = -1 || Q.any fun a => votedFor a c v) &&
    ((List.range (b - c - 1).toNat).map fun (k : Nat) => c + 1 + Int.ofNat k).all fun d =>
      Q.all fun a => vals.all fun w => !votedFor a d w

/-- `voting` over any acceptors, quorums and values. -/
def votingOf (accs : List Nat) (qs : List (List Nat)) (vals : List Nat) (maxBallot : Nat) : Search VSt where
  init := [⟨accs.map fun _ => [], accs.map fun _ => -1⟩]
  actions :=
    let ballots := List.range (maxBallot + 1)
    [("IncreaseMaxBal", fun s => accs.flatMap fun a => ballots.filterMap fun (b : Nat) =>
        if Int.ofNat b > s.maxBal[a]! then some { s with maxBal := s.maxBal.set a (Int.ofNat b) } else none),
     ("VoteFor", fun s => accs.flatMap fun a => ballots.flatMap fun (b : Nat) => vals.filterMap fun (v : Nat) =>
        if s.maxBal[a]! ≤ Int.ofNat b && s.votes[a]!.all (fun vt => vt.1 ≠ b) &&
           (accs.all fun c => c = a || s.votes[c]!.all fun vt => vt.1 ≠ b || vt.2 = v) &&
           qs.any (fun Q => showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (Int.ofNat b) v) then
          some ⟨s.votes.set a (insertSorted (b, v) s.votes[a]!), s.maxBal.set a (Int.ofNat b)⟩
        else none)]
  key := fun s => s!"{s.votes}{s.maxBal}"

theorem voting_eq (m : Nat) : voting m = votingOf (List.range 3) quorums values m := rfl

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (a : α) :
    (l.set i a)[j]! = if i = j ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · simp [h]

theorem mem_insertSorted (x y : Nat × Nat) (l : List (Nat × Nat)) :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split
    · subst_vars; simp
    · split
      · simp
      · simp only [List.mem_cons, ih]; exact or_left_comm


theorem shows_spec {vals : List Nat} {votedFor : Nat → Int → Nat → Bool} {maxBal : Nat → Int} {Q : List Nat}
    {b v : Nat} (h : showsSafeAtOf vals votedFor maxBal Q (b : Int) v = true) :
    (∀ a ∈ Q, (b : Int) ≤ maxBal a) ∧ ∃ k ≤ b, (k = 0 ∨ ∃ a ∈ Q, votedFor a ((k - 1 : Nat) : Int) v = true) ∧
      ∀ d, k ≤ d → d < b → ∀ a ∈ Q, ∀ w ∈ vals, votedFor a (d : Int) w = false := by
  simp [showsSafeAtOf] at h
  obtain ⟨hm, k, hk, hc, hd⟩ := h
  refine ⟨hm, k, by omega, ?_, ?_⟩
  · by_cases k0 : k = 0
    · exact .inl k0
    · rcases hc with hc | ⟨a, ha, hv⟩
      · omega
      · exact .inr ⟨a, ha, by rwa [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega]⟩
  · intro d h1 h2 a ha w hw
    have := hd (d - k) (by omega) a ha w hw
    rwa [show (k : Int) + ((d - k : Nat) : Int) = d by omega] at this


/-- Acceptor `a` voted for `v` in ballot `c`. -/
def VF (s : VSt) (a c v : Nat) : Prop := (c, v) ∈ s.votes[a]!

theorem votedFor_nat (s : VSt) (a c v : Nat) : s.votedFor a (c : Int) v = true ↔ VF s a c v := by
  simp [VSt.votedFor, VF]

/-- `SafeAt(b, v)`: in every ballot below `b` some quorum voted for `v` or will never vote. -/
def SafeP (qs : List (List Nat)) (vals : List Nat) (s : VSt) (b v : Nat) : Prop :=
  ∀ c < b, ∃ Q ∈ qs, ∀ a ∈ Q, VF s a c v ∨ ((c : Int) < s.maxBal[a]! ∧ ∀ w ∈ vals, ¬ VF s a c w)

/-- The inductive invariant: `TypeOK`, `VotesSafe` and `OneValuePerBallot`, as Voting.tla states them. -/
structure Inv (n m : Nat) (qs : List (List Nat)) (vals : List Nat) (s : VSt) : Prop where
  lv : s.votes.length = n
  lm : s.maxBal.length = n
  tv : ∀ a c v, VF s a c v → c ≤ m ∧ v ∈ vals
  tm : ∀ x ∈ s.maxBal, -1 ≤ x ∧ x ≤ m
  safe : ∀ a c v, VF s a c v → SafeP qs vals s c v
  one : ∀ a₁ a₂ c v₁ v₂, VF s a₁ c v₁ → VF s a₂ c v₂ → v₁ = v₂

theorem VF_lt {s : VSt} {n a c v : Nat} (hl : s.votes.length = n) (h : VF s a c v) : a < n := by
  refine Classical.byContradiction fun hn => ?_
  simp only [VF, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega : s.votes.length ≤ a)] at h
  exact List.not_mem_nil h

/-- Lamport's ShowsSafety: what a quorum shows makes `v` safe at `b`. -/
theorem shows_safe {n m : Nat} {qs : List (List Nat)} {vals : List Nat} {s : VSt} {Q : List Nat} {b v : Nat} (inv : Inv n m qs vals s) (hQ : Q ∈ qs)
    (h : showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b : Int) v = true) : SafeP qs vals s b v := by
  obtain ⟨hm, k, hk, hc, hd⟩ := shows_spec h
  intro c hcb
  by_cases hck : k ≤ c
  · refine ⟨Q, hQ, fun a ha => .inr ⟨by have := hm a ha; omega, fun w hw hv => ?_⟩⟩
    have := hd c hck hcb a ha w hw
    rw [← votedFor_nat] at hv
    simp_all
  · rcases hc with h0 | ⟨a0, ha0, hv0⟩
    · omega
    · rw [votedFor_nat] at hv0
      by_cases hc' : c = k - 1
      · subst hc'
        refine ⟨Q, hQ, fun a ha => ?_⟩
        by_cases hva : VF s a (k - 1) v
        · exact .inl hva
        · refine .inr ⟨by have := hm a ha; omega, fun w _ hvw => ?_⟩
          have := inv.one a a0 _ w v hvw hv0
          subst this
          exact hva hvw
      · exact inv.safe a0 (k - 1) v hv0 c (by omega)

/-- `SafeAt` is stable: ballots only rise, votes are only added, and a new vote is never below its
acceptor's ballot. -/
theorem safe_mono {qs : List (List Nat)} {vals : List Nat} {s t : VSt} (hm : ∀ a : Nat, s.maxBal[a]! ≤ t.maxBal[a]!)
    (hv : ∀ a c v : Nat, VF s a c v → VF t a c v)
    (hnew : ∀ a c w : Nat, VF t a c w → VF s a c w ∨ s.maxBal[a]! ≤ c) {b v : Nat} :
    SafeP qs vals s b v → SafeP qs vals t b v := by
  intro h c hc
  obtain ⟨Q, hQ, hall⟩ := h c hc
  refine ⟨Q, hQ, fun a ha => ?_⟩
  rcases hall a ha with h1 | ⟨h2, h3⟩
  · exact .inl (hv _ _ _ h1)
  · refine .inr ⟨Int.lt_of_lt_of_le h2 (hm a), fun w hw hvw => ?_⟩
    rcases hnew a c w hvw with h4 | h4
    · exact h3 w hw h4
    · omega


theorem mem_set_or {α : Type} {l : List α} {i : Nat} {x y : α} (h : y ∈ l.set i x) : y = x ∨ y ∈ l := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact .inr h
  · exact .inl h

/-- Raising an acceptor's ballot keeps the invariant. -/
theorem inv_raise {n m : Nat} {qs : List (List Nat)} {vals : List Nat} {s : VSt} (inv : Inv n m qs vals s)
    {a b : Nat} (hb : b < m + 1) (hgt : s.maxBal[a]! < (b : Int)) :
    Inv n m qs vals { votes := s.votes, maxBal := s.maxBal.set a (b : Int) } := by
  have hm : ∀ j : Nat, s.maxBal[j]! ≤ (s.maxBal.set a (b : Int))[j]! := by
    intro j
    rw [getElem!_set']
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; omega
    · omega
  refine ⟨inv.lv, by simp [inv.lm], inv.tv, ?_, ?_, inv.one⟩
  · intro x hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tm x hx
  · intro a' c v hv
    exact safe_mono (s := s) (t := { votes := s.votes, maxBal := s.maxBal.set a (b : Int) }) hm (fun _ _ _ h => h) (fun _ _ _ h => .inl h) (inv.safe a' c v hv)

/-- A vote that the algorithm allows keeps the invariant. -/
theorem inv_vote {n m : Nat} {qs : List (List Nat)} {vals : List Nat} {s : VSt} (inv : Inv n m qs vals s)
    {a b v : Nat} (ha : a < n) (hb : b < m + 1) (hv : v ∈ vals)
    (g1 : s.maxBal[a]! ≤ (b : Int)) (g2 : ∀ c w, (c, w) ∈ s.votes[a]! → c ≠ b)
    (g3 : ∀ x, x < n → x = a ∨ ∀ c w, (c, w) ∈ s.votes[x]! → c ≠ b ∨ w = v)
    (g4 : ∃ Q ∈ qs, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b : Int) v = true) :
    Inv n m qs vals ⟨s.votes.set a (insertSorted (b, v) s.votes[a]!), s.maxBal.set a (b : Int)⟩ := by
  let t : VSt := ⟨s.votes.set a (insertSorted (b, v) s.votes[a]!), s.maxBal.set a (b : Int)⟩
  have hvf : ∀ j c w, VF t j c w ↔ VF s j c w ∨ (j = a ∧ c = b ∧ w = v) := by
    intro j c w
    simp only [VF, t, getElem!_set', inv.lv]
    by_cases hj : a = j
    · subst hj; simp [ha, mem_insertSorted]; exact or_comm
    · simp [hj, Ne.symm hj]
  have hm : ∀ j : Nat, s.maxBal[j]! ≤ t.maxBal[j]! := by
    intro j
    simp only [t]
    rw [getElem!_set']
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; exact g1
    · omega
  have hnew : ∀ j c w, VF t j c w → VF s j c w ∨ s.maxBal[j]! ≤ c := by
    intro j c w h
    rcases (hvf j c w).1 h with h | ⟨rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr g1
  have hold : ∀ j c w, VF s j c w → VF t j c w := fun j c w h => (hvf j c w).2 (.inl h)
  have hsafe : SafeP qs vals t b v := by
    obtain ⟨Q, hQ, hs⟩ := g4
    exact safe_mono hm hold hnew (shows_safe inv hQ hs)
  refine ⟨by simp [inv.lv], by simp [inv.lm], ?_, ?_, ?_, ?_⟩
  · intro j c w h
    rcases (hvf j c w).1 h with h | ⟨_, rfl, rfl⟩
    · exact inv.tv j c w h
    · exact ⟨by omega, hv⟩
  · intro x hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tm x hx
  · intro j c w h
    rcases (hvf j c w).1 h with h | ⟨_, rfl, rfl⟩
    · exact safe_mono hm hold hnew (inv.safe j c w h)
    · exact hsafe
  · intro a₁ a₂ c v₁ v₂ h₁ h₂
    rcases (hvf _ _ _).1 h₁ with o₁ | ⟨ha₁, hc₁, hw₁⟩ <;> rcases (hvf _ _ _).1 h₂ with o₂ | ⟨ha₂, hc₂, hw₂⟩
    · exact inv.one _ _ _ _ _ o₁ o₂
    · subst hc₂ hw₂
      rcases g3 a₁ (VF_lt inv.lv o₁) with rfl | h
      · exact absurd rfl (g2 _ _ o₁)
      · rcases h _ _ o₁ with h | h
        · exact absurd rfl h
        · exact h
    · subst hc₁ hw₁
      rcases g3 a₂ (VF_lt inv.lv o₂) with rfl | h
      · exact absurd rfl (g2 _ _ o₂)
      · rcases h _ _ o₂ with h | h
        · exact absurd rfl h
        · exact h.symm
    · rw [hw₁, hw₂]

/-- `TypeOK`, `VotesSafe` and `OneValuePerBallot` in every reachable state, for any number of acceptors,
any quorums, any values and any number of ballots. -/
theorem inv_reachable (n m : Nat) (qs : List (List Nat)) (vals : List Nat) :
    ∀ s, (votingOf (List.range n) qs vals m).toSpec.Reachable s → Inv n m qs vals s := by
  apply invariant
  · intro s hs
    simp only [votingOf, List.mem_singleton] at hs
    subst hs
    have none : ∀ a c v, ¬ VF ⟨(List.range n).map fun _ => [], (List.range n).map fun _ => -1⟩ a c v := by
      intro a c v h
      simp only [VF, List.getElem!_eq_getElem?_getD, List.getElem?_map] at h
      revert h
      cases (List.range n)[a]? with
      | none => exact List.not_mem_nil
      | some _ => exact List.not_mem_nil
    refine ⟨by simp, by simp, fun a c v h => (none a c v h).elim, ?_, fun a c v h => (none a c v h).elim,
      fun _ _ _ _ _ h => (none _ _ _ h).elim⟩
    intro x hx
    simp at hx
    omega
  · intro a ha s inv t ht
    simp only [votingOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [List.mem_flatMap, List.mem_filterMap, -List.getElem!_eq_getElem?_getD] at ht
      obtain ⟨a, ha, b, hb, hgt, rfl⟩ := ht
      exact inv_raise inv hb hgt
    · simp [List.mem_flatMap, List.mem_filterMap, -List.getElem!_eq_getElem?_getD] at ht
      obtain ⟨a, ha, b, hb, v, hv, ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, rfl⟩ := ht
      exact inv_vote inv ha hb hv g1 g2 g3 g4

/-- A value is chosen when some quorum voted for it in one ballot. -/
def Chosen (qs : List (List Nat)) (s : VSt) (v : Nat) : Prop := ∃ b, ∃ Q ∈ qs, ∀ a ∈ Q, VF s a b v

/-- Consensus: when every two quorums share an acceptor, at most one value is ever chosen, for any
number of acceptors, values and ballots. -/
theorem chosen_unique (n m : Nat) (qs : List (List Nat)) (vals : List Nat)
    (hq : ∀ Q₁ ∈ qs, ∀ Q₂ ∈ qs, ∃ a, a ∈ Q₁ ∧ a ∈ Q₂) :
    ∀ s, (votingOf (List.range n) qs vals m).toSpec.Reachable s →
      ∀ v₁ v₂, Chosen qs s v₁ → Chosen qs s v₂ → v₁ = v₂ := by
  intro s hs
  have inv := inv_reachable n m qs vals s hs
  -- a value chosen in an earlier ballot is the one any later ballot's vote is safe for
  have early : ∀ b₁ b₂ v₁ v₂ (Q₁ Q₂ : List Nat), Q₁ ∈ qs → Q₂ ∈ qs → (∀ a ∈ Q₁, VF s a b₁ v₁) →
      (∀ a ∈ Q₂, VF s a b₂ v₂) → b₁ < b₂ → v₁ = v₂ := by
    intro b₁ b₂ v₁ v₂ Q₁ Q₂ h₁ h₂ hv₁ hv₂ hlt
    obtain ⟨a₂, ha₂, -⟩ := hq Q₂ h₂ Q₂ h₂
    obtain ⟨Q, hQ, hall⟩ := inv.safe a₂ b₂ v₂ (hv₂ a₂ ha₂) b₁ hlt
    obtain ⟨a, haQ, haQ₁⟩ := hq Q hQ Q₁ h₁
    have hva := hv₁ a haQ₁
    rcases hall a haQ with h | ⟨_, h⟩
    · exact inv.one _ _ _ _ _ hva h
    · exact absurd hva (h v₁ (inv.tv _ _ _ hva).2)
  intro v₁ v₂ ⟨b₁, Q₁, h₁, hv₁⟩ ⟨b₂, Q₂, h₂, hv₂⟩
  rcases Nat.lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact early _ _ _ _ _ _ h₁ h₂ hv₁ hv₂ hlt
  · obtain ⟨a, ha₁, ha₂⟩ := hq Q₁ h₁ Q₂ h₂
    exact inv.one _ _ _ _ _ (hv₁ a ha₁) (hv₂ a ha₂)
  · exact (early _ _ _ _ _ _ h₂ h₁ hv₂ hv₁ hgt).symm

/-- The invariant gives MCVoting.cfg's `Inv`, as `votingInv` computes it. -/
theorem votingInv_of (m : Nat) (s : VSt) (inv : Inv 3 m quorums values s) : votingInv m s = true := by
  have hf : ∀ a c v : Nat, s.votedFor a (c : Int) v = false ↔ ¬ VF s a c v := by
    intro a c v; rw [← votedFor_nat]; simp
  simp [votingInv, -List.getElem!_eq_getElem?_getD, votedFor_nat, hf]
  simp only [and_assoc]
  refine ⟨?_, inv.tm, ?_, ?_⟩
  · intro x hx c v hcv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have : VF s i c v := by
      simp only [VF, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hcv
    exact inv.tv _ _ _ this
  · intro a _ b _ v _
    by_cases h : VF s a b v
    · exact .inr fun c hc => inv.safe a b v h c hc
    · exact .inl h
  · intro a _ a' _ b _ v _ w _
    by_cases h₁ : VF s a b v
    · by_cases h₂ : VF s a' b w
      · exact .inr (inv.one _ _ _ _ _ h₁ h₂)
      · exact .inl (.inr h₂)
    · exact .inl (.inl h₁)

/-- MCVoting.cfg's `Inv` (`TypeOK`, `VotesSafe`, `OneValuePerBallot`) in every reachable state of
`voting maxBallot`, for every number of ballots. -/
theorem MCVoting_invariants (maxBallot : Nat) :
    ∀ s, (voting maxBallot).toSpec.Reachable s → votingInv maxBallot s = true := by
  intro s hs
  rw [voting_eq] at hs
  exact votingInv_of maxBallot s (inv_reachable 3 maxBallot quorums values s hs)

/-- MCVoting's majority quorums pairwise intersect, so at most one value is ever chosen. -/
theorem MCVoting_consensus (maxBallot : Nat) :
    ∀ s, (voting maxBallot).toSpec.Reachable s → ∀ v₁ v₂, Chosen quorums s v₁ → Chosen quorums s v₂ → v₁ = v₂ := by
  intro s hs
  rw [voting_eq] at hs
  exact chosen_unique 3 maxBallot quorums values (by decide) s hs

/-- info: 'TlaExamples.Proofs.PaxosVoting.inv_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reachable

/-- info: 'TlaExamples.Proofs.PaxosVoting.chosen_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen_unique

/-- info: 'TlaExamples.Proofs.PaxosVoting.MCVoting_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCVoting_invariants

/-- info: 'TlaExamples.Proofs.PaxosVoting.MCVoting_consensus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCVoting_consensus

end TlaExamples.Proofs.PaxosVoting
