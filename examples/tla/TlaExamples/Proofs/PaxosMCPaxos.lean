import TlaExamples.Proofs.PaxosVoting

/-! # PaxosHowToWinATuringAward's Paxos: its invariant and Consensus, for every instance

MCPaxosTiny.cfg and MCPaxosSmall.cfg check `Inv` (`TypeOK`, `AccInv`, `MsgInv`) for three acceptors, two
values and the majority quorums, with ballots 0..1 and 0..2 (3921 and 185369 states). Here it holds in every
reachable state of `paxos maxBallot` for every number of ballots (`MCPaxos_invariants`), and the invariant
it comes from holds for any number of acceptors, any quorums and any values (`inv_reachable`, over
`paxosOf`, of which `paxos` is an instance by `rfl`). From it, when every two quorums share an acceptor, at
most one value is ever chosen (`chosen_unique`, `MCPaxos_consensus`).

`Inv` as the config states it is not inductive: a 1b message says what its acceptor last voted for, but
not that it voted in no ballot between that one and the 1b's own, and without that a 2a message cannot be
shown safe. Paxos.tla's own `MsgInv` says it, and so does `PInv` here (its `m1b`), with the ballot a 1b
reports below the 1b's own. With it each action keeps `PInv` (`inv_1a`, `inv_1b`, `inv_2a`, `inv_2b`):
Phase2a's quorum of 1b messages shows its value safe (`shows_of`; with no vote reported, ballot -1),
and what a 2a message shows stays shown, as ballots only rise and a new vote is never below its
acceptor's ballot (`shows_mono`). Voting's `VotesSafe` then follows by induction over ballots
(`votes_safe`), as in `PaxosVoting.lean`, and Consensus from quorum intersection. -/

namespace TlaExamples.Proofs.PaxosMCPaxos
open LeanFM.Inductive TlaExamples.PaxosHowToWinATuringAward TlaExamples.Proofs.PaxosVoting

/-- `paxos` over any acceptors, quorums and values. -/
def paxosOf (accs : List Nat) (qs : List (List Nat)) (vals : List Nat) (maxBallot : Nat) : Search PSt where
  init := [⟨accs.map fun _ => -1, accs.map fun _ => -1, accs.map fun _ => none, []⟩]
  actions :=
    let ballots := List.range (maxBallot + 1)
    [("Phase1a", fun s => ballots.map fun b => s.send (.m1a b)),
     ("Phase2a", fun s => ballots.flatMap fun b => vals.filterMap fun v =>
        let no2a := s.msgs.all fun | .m2a b' _ => b' ≠ b | _ => true
        let ok := qs.any fun Q =>
          let q1b := s.msgs.filterMap fun
            | .m1b a b' mb mv => if a ∈ Q && b' = b then some (a, mb, mv) else none
            | _ => none
          let q1bv := q1b.filter fun (_, mb, _) => mb ≥ 0
          (Q.all fun a => q1b.any (·.1 = a)) &&
          (q1bv.isEmpty || q1bv.any fun (_, mb, mv) => mv = some v && q1bv.all fun (_, mb', _) => mb ≥ mb')
        if no2a && ok then some (s.send (.m2a b v)) else none),
     ("Phase1b", fun s => accs.flatMap fun a => s.msgs.filterMap fun
        | .m1a b => if (b : Int) > s.maxBal[a]! then
            some ({ s with maxBal := s.maxBal.set a b }.send (.m1b a b s.maxVBal[a]! s.maxVal[a]!))
          else none
        | _ => none),
     ("Phase2b", fun s => accs.flatMap fun a => s.msgs.filterMap fun
        | .m2a b v => if (b : Int) ≥ s.maxBal[a]! then
            some ({ s with maxBal := s.maxBal.set a b, maxVBal := s.maxVBal.set a b,
                           maxVal := s.maxVal.set a (some v) }.send (.m2b a b v))
          else none
        | _ => none)]
  key := fun s =>
    let ms := (s.msgs.map Msg.render).toArray.qsort (· < ·)
    s!"{s.maxBal}{s.maxVBal}{s.maxVal}{ms}"

theorem paxos_eq (m : Nat) : paxos m = paxosOf (List.range 3) quorums values m := rfl

theorem mem_send (s : PSt) (m x : Msg) : x ∈ (s.send m).msgs ↔ x = m ∨ x ∈ s.msgs := by
  unfold PSt.send
  split
  · constructor
    · exact .inr
    · rintro (rfl | h) <;> assumption
  · simp

@[simp] theorem send_maxBal (s : PSt) (m : Msg) : (s.send m).maxBal = s.maxBal := by
  unfold PSt.send; split <;> rfl
@[simp] theorem send_maxVBal (s : PSt) (m : Msg) : (s.send m).maxVBal = s.maxVBal := by
  unfold PSt.send; split <;> rfl
@[simp] theorem send_maxVal (s : PSt) (m : Msg) : (s.send m).maxVal = s.maxVal := by
  unfold PSt.send; split <;> rfl

/-- Acceptor `a` voted for `v` in ballot `c`: it sent the 2b message. -/
def VP (s : PSt) (a c v : Nat) : Prop := Msg.m2b a c v ∈ s.msgs

theorem votedFor_nat (s : PSt) (a c v : Nat) : s.votedFor a (c : Int) v = true ↔ VP s a c v := by
  simp only [PSt.votedFor, List.any_eq_true, VP]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp at h
    obtain ⟨⟨rfl, h2⟩, rfl⟩ := h
    rw [Int.ofNat_inj.mp h2] at hx; exact hx
  · intro h; exact ⟨_, h, by simp⟩

theorem votedFor_false (s : PSt) (a c v : Nat) : s.votedFor a (c : Int) v = false ↔ ¬ VP s a c v := by
  rw [← votedFor_nat]; simp

/-- `ShowsSafeAt` from its parts, the converse of `shows_spec`. -/
theorem shows_of {vals : List Nat} {votedFor : Nat → Int → Nat → Bool} {maxBal : Nat → Int} {Q : List Nat}
    {b v : Nat} (hm : ∀ a ∈ Q, (b : Int) ≤ maxBal a) (k : Nat) (hk : k ≤ b)
    (hc : k = 0 ∨ ∃ a ∈ Q, votedFor a ((k - 1 : Nat) : Int) v = true)
    (hd : ∀ d, k ≤ d → d < b → ∀ a ∈ Q, ∀ w ∈ vals, votedFor a (d : Int) w = false) :
    showsSafeAtOf vals votedFor maxBal Q (b : Int) v = true := by
  simp only [showsSafeAtOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_map, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Int.ofNat_eq_natCast]
  refine ⟨fun a ha => hm a ha, _, ⟨k, ?_, rfl⟩, ?_, ?_⟩
  · omega
  · by_cases k0 : k = 0
    · subst k0; exact .inl (by simp)
    · rcases hc with h0 | ⟨a, ha, hv⟩
      · exact absurd h0 k0
      · refine .inr ⟨a, ha, ?_⟩
        rwa [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega] at hv
  · intro d ⟨j, hj, hd'⟩ a ha w hw
    subst hd'
    have := hd (k + j) (by omega) (by omega) a ha w hw
    rwa [show ((k + j : Nat) : Int) = (k : Int) - 1 + 1 + (j : Int) by omega] at this

/-- `ShowsSafeAt` is stable when ballots only rise and a new vote is never below its acceptor's ballot. -/
theorem shows_mono {vals : List Nat} {s t : PSt} (hbal : ∀ a : Nat, s.maxBal[a]! ≤ t.maxBal[a]!)
    (hold : ∀ a c w, VP s a c w → VP t a c w)
    (hnew : ∀ a c w, VP t a c w → VP s a c w ∨ s.maxBal[a]! ≤ (c : Int)) {Q : List Nat} {b v : Nat}
    (h : showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b : Int) v = true) :
    showsSafeAtOf vals t.votedFor (t.maxBal[·]!) Q (b : Int) v = true := by
  obtain ⟨hm, k, hk, hc, hd⟩ := shows_spec h
  refine shows_of (fun a ha => Int.le_trans (hm a ha) (hbal a)) k hk ?_ ?_
  · rcases hc with h | ⟨a, ha, hv⟩
    · exact .inl h
    · exact .inr ⟨a, ha, (votedFor_nat _ _ _ _).2 (hold _ _ _ ((votedFor_nat _ _ _ _).1 hv))⟩
  · intro d h1 h2 a ha w hw
    rw [votedFor_false]
    intro hvt
    rcases hnew a d w hvt with ho | hlow
    · have := hd d h1 h2 a ha w hw
      rw [votedFor_false] at this
      exact this ho
    · have := hm a ha; omega

theorem getElem!_mem' {α : Type} [Inhabited α] {l : List α} {i : Nat} (h : i < l.length) : l[i]! ∈ l := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-- MCPaxos.cfg's `Inv` as Props (`TypeOK`, `AccInv`, `MsgInv`), strengthened as Paxos.tla's own `MsgInv`
is: a 1b message also promises that its acceptor voted in no ballot between the one it reports and its own. -/
structure PInv (n m : Nat) (qs : List (List Nat)) (vals : List Nat) (s : PSt) : Prop where
  l1 : s.maxBal.length = n
  l2 : s.maxVBal.length = n
  l3 : s.maxVal.length = n
  tB : ∀ x ∈ s.maxBal, -1 ≤ x ∧ x ≤ m
  tV : ∀ x ∈ s.maxVBal, -1 ≤ x ∧ x ≤ m
  tVal : ∀ v, some v ∈ s.maxVal → v ∈ vals
  t1a : ∀ b, Msg.m1a b ∈ s.msgs → b ≤ m
  t1b : ∀ a b mb mv, Msg.m1b a b mb mv ∈ s.msgs → a < n ∧ b ≤ m ∧ -1 ≤ mb ∧ mb ≤ m ∧ ∀ v, mv = some v → v ∈ vals
  t2a : ∀ b v, Msg.m2a b v ∈ s.msgs → b ≤ m ∧ v ∈ vals
  t2b : ∀ a b v, Msg.m2b a b v ∈ s.msgs → a < n ∧ b ≤ m ∧ v ∈ vals
  a1 : ∀ a : Nat, s.maxVBal[a]! ≤ s.maxBal[a]!
  a2 : ∀ a, a < n → (s.maxVBal[a]! = -1 → s.maxVal[a]! = none) ∧
    (0 ≤ s.maxVBal[a]! → ∃ v, s.maxVal[a]! = some v ∧ VP s a s.maxVBal[a]!.toNat v)
  m1b : ∀ a b mb mv, Msg.m1b a b mb mv ∈ s.msgs → (b : Int) ≤ s.maxBal[a]! ∧ mb < b ∧
    (0 ≤ mb → ∃ v, mv = some v ∧ VP s a mb.toNat v) ∧ ∀ c w : Nat, mb < (c : Int) → c < b → ¬ VP s a c w
  m2a : ∀ b v, Msg.m2a b v ∈ s.msgs →
    (∃ Q ∈ qs, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b : Int) v = true) ∧
    ∀ v', Msg.m2a b v' ∈ s.msgs → v' = v
  m2b : ∀ a b v, Msg.m2b a b v ∈ s.msgs → (b : Int) ≤ s.maxVBal[a]! ∧ Msg.m2a b v ∈ s.msgs

theorem PInv.vote_le {n m qs vals s} (inv : PInv n m qs vals s) {a c w : Nat} (h : VP s a c w) :
    (c : Int) ≤ s.maxVBal[a]! := (inv.m2b a c w h).1

theorem inv_1a {n m qs vals} {s : PSt} (inv : PInv n m qs vals s) {b : Nat} (hb : b < m + 1) :
    PInv n m qs vals (s.send (.m1a b)) := by
  have hvp : ∀ a c w, VP (s.send (.m1a b)) a c w ↔ VP s a c w := by
    intro a c w; simp [VP, mem_send]
  have sm : ∀ {Q : List Nat} {b' v : Nat}, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b' : Int) v = true →
      showsSafeAtOf vals (s.send (.m1a b)).votedFor ((s.send (.m1a b)).maxBal[·]!) Q (b' : Int) v = true :=
    shows_mono (by simp) (fun a c w h => (hvp a c w).2 h) (fun a c w h => .inl ((hvp a c w).1 h))
  refine ⟨by simp [inv.l1], by simp [inv.l2], by simp [inv.l3], by simpa using inv.tB, by simpa using inv.tV,
    by simpa using inv.tVal, ?_, ?_, ?_, ?_, by simpa using inv.a1, ?_, ?_, ?_, ?_⟩
  · intro b' h; rcases (mem_send _ _ _).1 h with h | h
    · cases h; omega
    · exact inv.t1a b' h
  · intro a b' mb mv h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · exact inv.t1b _ _ _ _ h
  · intro b' v h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · exact inv.t2a _ _ h
  · intro a b' v h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · exact inv.t2b _ _ _ h
  · intro a ha
    simp only [send_maxVBal, send_maxVal]
    obtain ⟨h1, h2⟩ := inv.a2 a ha
    exact ⟨h1, fun h => let ⟨v, hv, hp⟩ := h2 h; ⟨v, hv, (hvp _ _ _).2 hp⟩⟩
  · intro a b' mb mv h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2, h3, h4⟩ := inv.m1b _ _ _ _ h
      refine ⟨by simpa using h1, h2, fun h => let ⟨v, hv, hp⟩ := h3 h; ⟨v, hv, (hvp _ _ _).2 hp⟩,
        fun c w hc hc' hp => h4 c w hc hc' ((hvp _ _ _).1 hp)⟩
  · intro b' v h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · obtain ⟨⟨Q, hQ, hs⟩, hu⟩ := inv.m2a _ _ h
      refine ⟨⟨Q, hQ, sm hs⟩, fun v' h' => ?_⟩
      rcases (mem_send _ _ _).1 h' with h' | h'
      · cases h'
      · exact hu v' h'
  · intro a b' v h; rcases (mem_send _ _ _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2⟩ := inv.m2b _ _ _ h
      exact ⟨by simpa using h1, (mem_send _ _ _).2 (.inr h2)⟩

theorem inv_1b {n m qs vals} {s : PSt} (inv : PInv n m qs vals s) {a b : Nat} (ha : a < n)
    (h1a : Msg.m1a b ∈ s.msgs) (hgt : s.maxBal[a]! < (b : Int)) :
    PInv n m qs vals ({ s with maxBal := s.maxBal.set a (b : Int) }.send (.m1b a b s.maxVBal[a]! s.maxVal[a]!)) := by
  let t := { s with maxBal := s.maxBal.set a (b : Int) }.send (.m1b a b s.maxVBal[a]! s.maxVal[a]!)
  have hvp : ∀ a c w, VP t a c w ↔ VP s a c w := by
    intro a c w; simp [t, VP, mem_send]
  have hbal' : ∀ j : Nat, t.maxBal[j]! = if a = j then (b : Int) else s.maxBal[j]! := by
    intro j; simp only [t, send_maxBal]; rw [getElem!_set']; simp [inv.l1, ha]
  have hbal : ∀ j : Nat, s.maxBal[j]! ≤ t.maxBal[j]! := by
    intro j; rw [hbal']; split
    · subst_vars; omega
    · omega
  have sm : ∀ {Q : List Nat} {b' v : Nat}, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b' : Int) v = true →
      showsSafeAtOf vals t.votedFor (t.maxBal[·]!) Q (b' : Int) v = true :=
    shows_mono hbal (fun a c w h => (hvp a c w).2 h) (fun a c w h => .inl ((hvp a c w).1 h))
  have hb := inv.t1a b h1a
  have hvb : -1 ≤ s.maxVBal[a]! ∧ s.maxVBal[a]! ≤ m := inv.tV _ (getElem!_mem' (by rw [inv.l2]; exact ha))
  have hmax := inv.a1 a
  have htV : t.maxVBal = s.maxVBal := by simp [t]
  have htVal : t.maxVal = s.maxVal := by simp [t]
  have hmem : ∀ x, x ∈ t.msgs ↔ x = .m1b a b s.maxVBal[a]! s.maxVal[a]! ∨ x ∈ s.msgs := fun x => mem_send _ _ _
  refine ⟨by simp [inv.l1], by simp [inv.l2], by simp [inv.l3], ?_, by rw [htV]; exact inv.tV,
    by rw [htVal]; exact inv.tVal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [send_maxBal] at hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tB x hx
  · intro b' h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t1a b' h
  · intro a' b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
      refine ⟨ha, hb, hvb.1, hvb.2, fun v hv => inv.tVal v ?_⟩
      rw [← hv]; exact getElem!_mem' (by rw [inv.l3]; exact ha)
    · exact inv.t1b _ _ _ _ h
  · intro b' v h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t2a _ _ h
  · intro a' b' v h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t2b _ _ _ h
  · intro j; rw [htV]; exact Int.le_trans (inv.a1 j) (hbal j)
  · intro j hj
    rw [htV, htVal]
    obtain ⟨h1, h2⟩ := inv.a2 j hj
    exact ⟨h1, fun h => let ⟨v, hv, hp⟩ := h2 h; ⟨v, hv, (hvp _ _ _).2 hp⟩⟩
  · intro a' b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
      refine ⟨by rw [hbal']; simp, by omega, fun h0 => ?_, fun c w hc hc' hp => ?_⟩
      · obtain ⟨v, hv, hp⟩ := (inv.a2 a ha).2 h0
        exact ⟨v, hv, (hvp _ _ _).2 hp⟩
      · have := inv.vote_le ((hvp _ _ _).1 hp); omega
    · obtain ⟨h1, h2, h3, h4⟩ := inv.m1b _ _ _ _ h
      refine ⟨Int.le_trans h1 (hbal _), h2, fun h => let ⟨v, hv, hp⟩ := h3 h; ⟨v, hv, (hvp _ _ _).2 hp⟩,
        fun c w hc hc' hp => h4 c w hc hc' ((hvp _ _ _).1 hp)⟩
  · intro b' v h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨⟨Q, hQ, hs⟩, hu⟩ := inv.m2a _ _ h
      refine ⟨⟨Q, hQ, sm hs⟩, fun v' h' => ?_⟩
      rcases (hmem _).1 h' with h' | h'
      · cases h'
      · exact hu v' h'
  · intro a' b' v h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2⟩ := inv.m2b _ _ _ h
      exact ⟨by rw [htV]; exact h1, (hmem _).2 (.inr h2)⟩

theorem inv_2b {n m qs vals} {s : PSt} (inv : PInv n m qs vals s) {a b v : Nat} (ha : a < n)
    (h2a : Msg.m2a b v ∈ s.msgs) (hge : s.maxBal[a]! ≤ (b : Int)) :
    PInv n m qs vals (PSt.send ⟨s.maxBal.set a (b : Int), s.maxVBal.set a (b : Int), s.maxVal.set a (some v),
      s.msgs⟩ (.m2b a b v)) := by
  let t := PSt.send ⟨s.maxBal.set a (b : Int), s.maxVBal.set a (b : Int), s.maxVal.set a (some v), s.msgs⟩
    (.m2b a b v)
  have hmem : ∀ x, x ∈ t.msgs ↔ x = .m2b a b v ∨ x ∈ s.msgs := fun x => mem_send _ _ _
  have hvp : ∀ a' c w, VP t a' c w ↔ VP s a' c w ∨ (a' = a ∧ c = b ∧ w = v) := by
    intro a' c w; simp only [VP, hmem, Msg.m2b.injEq]; exact or_comm
  have hbal' : ∀ j : Nat, t.maxBal[j]! = if a = j then (b : Int) else s.maxBal[j]! := by
    intro j; simp only [t, send_maxBal]; rw [getElem!_set']; simp [inv.l1, ha]
  have hvbal' : ∀ j : Nat, t.maxVBal[j]! = if a = j then (b : Int) else s.maxVBal[j]! := by
    intro j; simp only [t, send_maxVBal]; rw [getElem!_set']; simp [inv.l2, ha]
  have hval' : ∀ j : Nat, t.maxVal[j]! = if a = j then some v else s.maxVal[j]! := by
    intro j; simp only [t, send_maxVal]; rw [getElem!_set']; simp [inv.l3, ha]
  have hbal : ∀ j : Nat, s.maxBal[j]! ≤ t.maxBal[j]! := by
    intro j; rw [hbal']; split
    · subst_vars; exact hge
    · omega
  have hold : ∀ a' c w, VP s a' c w → VP t a' c w := fun a' c w h => (hvp a' c w).2 (.inl h)
  have hnew : ∀ a' c w, VP t a' c w → VP s a' c w ∨ s.maxBal[a']! ≤ (c : Int) := by
    intro a' c w h
    rcases (hvp a' c w).1 h with h | ⟨rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr hge
  have sm : ∀ {Q : List Nat} {b' v : Nat}, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b' : Int) v = true →
      showsSafeAtOf vals t.votedFor (t.maxBal[·]!) Q (b' : Int) v = true := shows_mono hbal hold hnew
  obtain ⟨hb, hv⟩ := inv.t2a b v h2a
  refine ⟨by simp [inv.l1], by simp [inv.l2], by simp [inv.l3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [send_maxBal] at hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tB x hx
  · intro x hx
    simp only [send_maxVBal] at hx
    rcases mem_set_or hx with rfl | hx
    · omega
    · exact inv.tV x hx
  · intro w hw
    simp only [send_maxVal] at hw
    rcases mem_set_or hw with h | hw
    · cases h; exact hv
    · exact inv.tVal w hw
  · intro b' h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t1a b' h
  · intro a' b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t1b _ _ _ _ h
  · intro b' v' h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t2a _ _ h
  · intro a' b' v' h; rcases (hmem _).1 h with h | h
    · cases h; exact ⟨ha, hb, hv⟩
    · exact inv.t2b _ _ _ h
  · intro j; rw [hvbal', hbal']; split
    · omega
    · exact inv.a1 j
  · intro j hj
    rw [hvbal', hval']
    split
    · subst_vars
      exact ⟨by omega, fun _ => ⟨v, rfl, (hvp _ _ _).2 (.inr ⟨rfl, by simp, rfl⟩)⟩⟩
    · obtain ⟨h1, h2⟩ := inv.a2 j hj
      exact ⟨h1, fun h => let ⟨w, hw, hp⟩ := h2 h; ⟨w, hw, hold _ _ _ hp⟩⟩
  · intro a' b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2, h3, h4⟩ := inv.m1b _ _ _ _ h
      refine ⟨Int.le_trans h1 (hbal _), h2, fun h => let ⟨w, hw, hp⟩ := h3 h; ⟨w, hw, hold _ _ _ hp⟩,
        fun c w hc hc' hp => ?_⟩
      rcases (hvp _ _ _).1 hp with hp | ⟨rfl, rfl, rfl⟩
      · exact h4 c w hc hc' hp
      · omega
  · intro b' v' h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨⟨Q, hQ, hs⟩, hu⟩ := inv.m2a _ _ h
      refine ⟨⟨Q, hQ, sm hs⟩, fun v'' h' => ?_⟩
      rcases (hmem _).1 h' with h' | h'
      · cases h'
      · exact hu v'' h'
  · intro a' b' v' h; rcases (hmem _).1 h with h | h
    · cases h
      exact ⟨by rw [hvbal']; simp, (hmem _).2 (.inr h2a)⟩
    · obtain ⟨h1, h2⟩ := inv.m2b _ _ _ h
      refine ⟨?_, (hmem _).2 (.inr h2)⟩
      rw [hvbal']; split
      · subst_vars; have := inv.a1 a'; omega
      · exact h1

theorem inv_2a {n m qs vals} {s : PSt} (inv : PInv n m qs vals s) {b v : Nat} (hb : b < m + 1) (hv : v ∈ vals)
    (hno : ∀ v', Msg.m2a b v' ∉ s.msgs) {Q : List Nat} (hQ : Q ∈ qs)
    (h1b : ∀ a ∈ Q, ∃ mb mv, Msg.m1b a b mb mv ∈ s.msgs)
    (hcase : (∀ a mb mv, a ∈ Q → Msg.m1b a b mb mv ∈ s.msgs → mb < 0) ∨
      ∃ a₀ mb₀, a₀ ∈ Q ∧ Msg.m1b a₀ b mb₀ (some v) ∈ s.msgs ∧ 0 ≤ mb₀ ∧
        ∀ a mb mv, a ∈ Q → Msg.m1b a b mb mv ∈ s.msgs → 0 ≤ mb → mb ≤ mb₀) :
    PInv n m qs vals (s.send (.m2a b v)) := by
  let t := s.send (.m2a b v)
  have hmem : ∀ x, x ∈ t.msgs ↔ x = .m2a b v ∨ x ∈ s.msgs := fun x => mem_send _ _ _
  have hvp : ∀ a c w, VP t a c w ↔ VP s a c w := by
    intro a c w; simp [t, VP, mem_send]
  have sm : ∀ {Q : List Nat} {b' v : Nat}, showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b' : Int) v = true →
      showsSafeAtOf vals t.votedFor (t.maxBal[·]!) Q (b' : Int) v = true :=
    shows_mono (by simp [t]) (fun a c w h => (hvp a c w).2 h) (fun a c w h => .inl ((hvp a c w).1 h))
  -- the quorum's 1b messages show that v is safe at b
  have hshow : showsSafeAtOf vals s.votedFor (s.maxBal[·]!) Q (b : Int) v = true := by
    have hm : ∀ a ∈ Q, (b : Int) ≤ s.maxBal[a]! := by
      intro a ha
      obtain ⟨mb, mv, h⟩ := h1b a ha
      exact (inv.m1b _ _ _ _ h).1
    -- every acceptor of Q voted in no ballot from k to b - 1
    have none : ∀ k : Nat, (∀ a mb mv, a ∈ Q → Msg.m1b a b mb mv ∈ s.msgs → mb < k) →
        ∀ d, k ≤ d → d < b → ∀ a ∈ Q, ∀ w ∈ vals, s.votedFor a (d : Int) w = false := by
      intro k hk d h1 h2 a ha w _
      rw [votedFor_false]
      obtain ⟨mb, mv, h⟩ := h1b a ha
      have := hk a mb mv ha h
      exact (inv.m1b _ _ _ _ h).2.2.2 d w (by omega) (by omega)
    rcases hcase with hneg | ⟨a₀, mb₀, ha₀, h₀, hmb₀, hle⟩
    · exact shows_of hm 0 (Nat.zero_le _) (.inl rfl) (none 0 (fun a mb mv ha h => hneg a mb mv ha h))
    · obtain ⟨_, hlt, hvote, _⟩ := inv.m1b _ _ _ _ h₀
      obtain ⟨w, hw, hp⟩ := hvote hmb₀
      cases hw
      refine shows_of hm (mb₀.toNat + 1) (by omega) (.inr ⟨a₀, ha₀, ?_⟩) (none _ ?_)
      · rw [show mb₀.toNat + 1 - 1 = mb₀.toNat by omega, votedFor_nat]; exact hp
      · intro a mb mv ha h
        by_cases h0 : 0 ≤ mb
        · have := hle a mb mv ha h h0; omega
        · omega
  refine ⟨by simp [inv.l1], by simp [inv.l2], by simp [inv.l3], by simpa using inv.tB, by simpa using inv.tV,
    by simpa using inv.tVal, ?_, ?_, ?_, ?_, by simpa using inv.a1, ?_, ?_, ?_, ?_⟩
  · intro b' h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t1a b' h
  · intro a b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t1b _ _ _ _ h
  · intro b' v' h; rcases (hmem _).1 h with h | h
    · cases h; exact ⟨by omega, hv⟩
    · exact inv.t2a _ _ h
  · intro a b' v' h; rcases (hmem _).1 h with h | h
    · cases h
    · exact inv.t2b _ _ _ h
  · intro a ha
    simp only [send_maxVBal, send_maxVal]
    obtain ⟨h1, h2⟩ := inv.a2 a ha
    exact ⟨h1, fun h => let ⟨v, hv, hp⟩ := h2 h; ⟨v, hv, (hvp _ _ _).2 hp⟩⟩
  · intro a b' mb mv h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2, h3, h4⟩ := inv.m1b _ _ _ _ h
      refine ⟨by simpa [t] using h1, h2, fun h => let ⟨v, hv, hp⟩ := h3 h; ⟨v, hv, (hvp _ _ _).2 hp⟩,
        fun c w hc hc' hp => h4 c w hc hc' ((hvp _ _ _).1 hp)⟩
  · intro b' v' h; rcases (hmem _).1 h with h | h
    · cases h
      refine ⟨⟨Q, hQ, sm hshow⟩, fun v'' h' => ?_⟩
      rcases (hmem _).1 h' with h' | h'
      · cases h'; rfl
      · exact absurd h' (hno v'')
    · obtain ⟨⟨Q', hQ', hs⟩, hu⟩ := inv.m2a _ _ h
      refine ⟨⟨Q', hQ', sm hs⟩, fun v'' h' => ?_⟩
      rcases (hmem _).1 h' with h' | h'
      · cases h'; exact absurd h (hno v')
      · exact hu v'' h'
  · intro a b' v' h; rcases (hmem _).1 h with h | h
    · cases h
    · obtain ⟨h1, h2⟩ := inv.m2b _ _ _ h
      exact ⟨by simpa [t] using h1, (hmem _).2 (.inr h2)⟩

/-- `PInv` in every reachable state, for any number of acceptors, any quorums, any values and any number
of ballots. -/
theorem inv_reachable (n m : Nat) (qs : List (List Nat)) (vals : List Nat) :
    ∀ s, (paxosOf (List.range n) qs vals m).toSpec.Reachable s → PInv n m qs vals s := by
  apply invariant
  · intro s hs
    simp only [paxosOf, List.mem_singleton] at hs
    subst hs
    have gm : ∀ {α : Type} [Inhabited α] (x : α) (j : Nat),
        ((List.range n).map fun _ => x)[j]! = if j < n then x else default := by
      intro α _ x j
      by_cases h : j < n
      · simp [h]
      · simp [h]
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, by simp, by simp, by simp, by simp, ?_, ?_, by simp, by simp,
      by simp⟩
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · intro v hv; simp at hv
    · intro j; rw [gm]; exact Int.le_refl _
    · intro j hj; simp [hj]
  · intro act hact s inv t ht
    simp only [paxosOf, List.mem_cons, List.not_mem_nil, or_false] at hact
    rcases hact with rfl | rfl | rfl | rfl
    · simp only [List.mem_map, List.mem_range] at ht
      obtain ⟨b, hb, rfl⟩ := ht
      exact inv_1a inv hb
    · simp [List.mem_flatMap, List.mem_filterMap, -List.getElem!_eq_getElem?_getD] at ht
      obtain ⟨b, hb, v, hv, ⟨hno, Q, hQ, hall, hcase⟩, rfl⟩ := ht
      refine inv_2a inv hb hv ?_ hQ ?_ ?_
      · intro v' h
        have := hno _ h
        simp at this
      · intro a ha
        obtain ⟨x, hx, h⟩ := hall a ha
        cases x with
        | m1b a' b' mb mv =>
          by_cases hc : a' ∈ Q ∧ b' = b
          · simp [hc] at h
            obtain ⟨_, rfl⟩ := hc
            subst h
            exact ⟨mb, mv, hx⟩
          · simp [hc] at h
        | _ => simp at h
      · rcases hcase with hneg | ⟨x, hx, h⟩
        · refine .inl fun a mb mv ha h => ?_
          have := hneg a mb mv _ h
          simp [ha] at this
          exact this
        · refine .inr ?_
          cases x with
          | m1b a₀ b' mb₀ mv₀ =>
            by_cases hc : a₀ ∈ Q ∧ b' = b
            · simp [hc] at h
              obtain ⟨ha₀, rfl⟩ := hc
              obtain ⟨hmb₀, rfl, hle⟩ := h
              refine ⟨a₀, mb₀, ha₀, hx, hmb₀, fun a mb mv ha h h0 => ?_⟩
              have := hle _ h
              simp [ha] at this
              rcases this with h' | h'
              · omega
              · exact h'
            · simp [hc] at h
          | _ => simp at h
    · simp [List.mem_flatMap, List.mem_filterMap, -List.getElem!_eq_getElem?_getD] at ht
      obtain ⟨a, ha, x, hx, h⟩ := ht
      cases x <;> simp at h
      rename_i b
      obtain ⟨hgt, rfl⟩ := h
      have h' := inv_1b inv ha hx (by rw [List.getElem!_eq_getElem?_getD]; exact hgt)
      simp only [List.getElem!_eq_getElem?_getD] at h'
      exact h'
    · simp [List.mem_flatMap, List.mem_filterMap, -List.getElem!_eq_getElem?_getD] at ht
      obtain ⟨a, ha, x, hx, h⟩ := ht
      cases x <;> simp at h
      rename_i b v
      obtain ⟨hge, rfl⟩ := h
      exact inv_2b inv ha hx (by rw [List.getElem!_eq_getElem?_getD]; exact hge)

theorem acc3 {x : Nat} (h : x ∈ acceptors) : x < 3 := by
  simp [acceptors] at h; omega

theorem acc_of {x : Nat} (h : x < 3) : x ∈ acceptors := by
  simp [acceptors]; omega

/-- The invariant gives MCPaxos.cfg's `Inv`, as `paxosInv` computes it. -/
theorem paxosInv_of (m : Nat) (s : PSt) (inv : PInv 3 m quorums values s) : paxosInv m s = true := by
  simp only [paxosInv, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx; have := inv.tB x hx; simp [this.1, this.2]
  · intro x hx; have := inv.tV x hx; simp [this.1, this.2]
  · intro x hx
    cases x with
    | none => rfl
    | some v => simpa using inv.tVal v hx
  · intro x hx
    cases x with
    | m1a b => simpa using inv.t1a b hx
    | m1b a b mb mv =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := inv.t1b _ _ _ _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨acc_of h1, h2⟩, h3, h4⟩, ?_⟩
      cases mv with
      | none => rfl
      | some v => simpa using h5 v rfl
    | m2a b v => obtain ⟨h1, h2⟩ := inv.t2a _ _ hx; simp [h1, h2]
    | m2b a b v =>
      obtain ⟨h1, h2, h3⟩ := inv.t2b _ _ _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨acc_of h1, h2⟩, h3⟩
  · intro x _; simpa using inv.a1 x
  · intro x hx
    obtain ⟨h1, h2⟩ := inv.a2 x (acc3 hx)
    have ht := inv.tV _ (getElem!_mem' (by rw [inv.l2]; exact acc3 hx))
    split
    · simp [h1 ‹_›]
    · obtain ⟨v, hv, hp⟩ := h2 (by omega)
      rw [hv]
      show s.votedFor x _ v = true
      rw [show s.maxVBal[x]! = ((s.maxVBal[x]!.toNat : Nat) : Int) by omega, votedFor_nat]
      exact hp
  · intro x hx
    cases x with
    | m1b a b mb mv =>
      obtain ⟨h1, h2, h3, _⟩ := inv.m1b _ _ _ _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨h1, ?_⟩
      by_cases h0 : 0 ≤ mb
      · obtain ⟨v, rfl, hp⟩ := h3 h0
        refine .inr ?_
        show s.votedFor a mb v = true
        rw [show mb = ((mb.toNat : Nat) : Int) by omega, votedFor_nat]
        exact hp
      · exact .inl (by omega)
    | m2a b v =>
      obtain ⟨⟨Q, hQ, hs⟩, hu⟩ := inv.m2a _ _ hx
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
      refine ⟨⟨Q, hQ, hs⟩, fun y hy => ?_⟩
      cases y with
      | m2a b' v' =>
        by_cases hb : b' = b
        · subst hb; simp [hu v' hy]
        · simp [hb]
      | _ => rfl
    | m2b a b v =>
      obtain ⟨h1, h2⟩ := inv.m2b _ _ _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩
    | _ => rfl

/-- MCPaxos.cfg's `Inv` in every reachable state of `paxos maxBallot`, for every number of ballots
(MCPaxosTiny.cfg and MCPaxosSmall.cfg check one and two). -/
theorem MCPaxos_invariants (maxBallot : Nat) :
    ∀ s, (paxos maxBallot).toSpec.Reachable s → paxosInv maxBallot s = true := by
  intro s hs
  rw [paxos_eq] at hs
  exact paxosInv_of maxBallot s (inv_reachable 3 maxBallot quorums values s hs)

/-- Two votes in one ballot are for one value: each has its ballot's one 2a message. -/
theorem PInv.one {n m qs vals s} (inv : PInv n m qs vals s) {a₁ a₂ c w₁ w₂ : Nat} (h₁ : VP s a₁ c w₁)
    (h₂ : VP s a₂ c w₂) : w₁ = w₂ :=
  ((inv.m2a _ _ (inv.m2b _ _ _ h₂).2).2 w₁ (inv.m2b _ _ _ h₁).2)

/-- Voting's `VotesSafe`, through the refinement: every vote is safe, by induction over ballots. -/
theorem votes_safe {n m qs vals s} (inv : PInv n m qs vals s) :
    ∀ b a v, VP s a b v → ∀ c < b, ∃ Q ∈ qs, ∀ a' ∈ Q,
      VP s a' c v ∨ ((c : Int) < s.maxBal[a']! ∧ ∀ w ∈ vals, ¬ VP s a' c w) := by
  intro b
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro a v hv c hc
    obtain ⟨⟨Q, hQ, hs⟩, _⟩ := inv.m2a _ _ (inv.m2b _ _ _ hv).2
    obtain ⟨hm, k, hk, hk0, hd⟩ := shows_spec hs
    by_cases hck : k ≤ c
    · refine ⟨Q, hQ, fun a' ha' => .inr ⟨by have := hm a' ha'; omega, fun w hw hp => ?_⟩⟩
      have := hd c hck hc a' ha' w hw
      rw [votedFor_false] at this
      exact this hp
    · rcases hk0 with h0 | ⟨a₀, ha₀, hv₀⟩
      · omega
      rw [votedFor_nat] at hv₀
      by_cases hce : c = k - 1
      · subst hce
        refine ⟨Q, hQ, fun a' ha' => ?_⟩
        by_cases hva : VP s a' (k - 1) v
        · exact .inl hva
        · refine .inr ⟨by have := hm a' ha'; omega, fun w _ hp => ?_⟩
          have := inv.one hp hv₀
          subst this
          exact hva hp
      · exact ih (k - 1) (by omega) a₀ v hv₀ c (by omega)

/-- A value is chosen when some quorum's acceptors all voted for it in one ballot. -/
def Chosen (qs : List (List Nat)) (s : PSt) (v : Nat) : Prop := ∃ b, ∃ Q ∈ qs, ∀ a ∈ Q, VP s a b v

/-- Consensus: when every two quorums share an acceptor, at most one value is ever chosen, for any
number of acceptors, values and ballots. -/
theorem chosen_unique (n m : Nat) (qs : List (List Nat)) (vals : List Nat)
    (hq : ∀ Q₁ ∈ qs, ∀ Q₂ ∈ qs, ∃ a, a ∈ Q₁ ∧ a ∈ Q₂) :
    ∀ s, (paxosOf (List.range n) qs vals m).toSpec.Reachable s →
      ∀ v₁ v₂, Chosen qs s v₁ → Chosen qs s v₂ → v₁ = v₂ := by
  intro s hs
  have inv := inv_reachable n m qs vals s hs
  have early : ∀ b₁ b₂ v₁ v₂, ∀ Q₁ ∈ qs, ∀ Q₂ ∈ qs, (∀ a ∈ Q₁, VP s a b₁ v₁) →
      (∀ a ∈ Q₂, VP s a b₂ v₂) → b₁ < b₂ → v₁ = v₂ := by
    intro b₁ b₂ v₁ v₂ Q₁ h₁ Q₂ h₂ hv₁ hv₂ hlt
    obtain ⟨a₂, ha₂, -⟩ := hq Q₂ h₂ Q₂ h₂
    obtain ⟨Q, hQ, hall⟩ := votes_safe inv b₂ a₂ v₂ (hv₂ a₂ ha₂) b₁ hlt
    obtain ⟨a, haQ, haQ₁⟩ := hq Q hQ Q₁ h₁
    have hva := hv₁ a haQ₁
    rcases hall a haQ with h | ⟨_, h⟩
    · exact inv.one hva h
    · exact absurd hva (h v₁ (inv.t2b _ _ _ hva).2.2)
  intro v₁ v₂ ⟨b₁, Q₁, h₁, hv₁⟩ ⟨b₂, Q₂, h₂, hv₂⟩
  rcases Nat.lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact early _ _ _ _ Q₁ h₁ Q₂ h₂ hv₁ hv₂ hlt
  · obtain ⟨a, ha₁, ha₂⟩ := hq Q₁ h₁ Q₂ h₂
    exact inv.one (hv₁ a ha₁) (hv₂ a ha₂)
  · exact (early _ _ _ _ Q₂ h₂ Q₁ h₁ hv₂ hv₁ hgt).symm

/-- MCPaxos's majority quorums pairwise intersect, so at most one value is ever chosen. -/
theorem MCPaxos_consensus (maxBallot : Nat) :
    ∀ s, (paxos maxBallot).toSpec.Reachable s → ∀ v₁ v₂, Chosen quorums s v₁ → Chosen quorums s v₂ → v₁ = v₂ := by
  intro s hs
  rw [paxos_eq] at hs
  exact chosen_unique 3 maxBallot quorums values (by decide) s hs

/-- info: 'TlaExamples.Proofs.PaxosMCPaxos.inv_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_reachable

/-- info: 'TlaExamples.Proofs.PaxosMCPaxos.MCPaxos_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCPaxos_invariants

/-- info: 'TlaExamples.Proofs.PaxosMCPaxos.chosen_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen_unique

/-- info: 'TlaExamples.Proofs.PaxosMCPaxos.MCPaxos_consensus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCPaxos_consensus

end TlaExamples.Proofs.PaxosMCPaxos
