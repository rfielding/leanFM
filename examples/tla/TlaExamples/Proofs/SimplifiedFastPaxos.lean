import TlaExamples.SimplifiedFastPaxos

/-! # SimplifiedFastPaxos: type and nontriviality of Paxos and Fast Paxos

`Paxos.cfg` (TLC lists 1,207 states up to symmetry) checks `PaxosTypeOK` and
`PaxosNontriviality`; both are proved for every set of ballots that holds 0 (`paxos_invariants_general`,
with replicas, values and quorums as Paxos.cfg fixes them), and the config's {0, 1, 2} follows
(`paxos_invariants`). `FastPaxos.cfg` (25,617 states) checks `FastTypeOK` and `FastNontriviality`;
both are proved for its constants (`fastPaxos_invariants`). Symmetry reduction changes only which
states the search keeps, not which are reachable, so the theorems are about every reachable state.

Paxos's strengthening (`PInv`): every message carries a ballot of B, P1a and P1b messages never
ballot 0 (Prepare skips it), so neither do P2a messages (a P2a needs a quorum of P1b of its
ballot); a replica's `maxValue` is a value exactly when its `maxVBallot` is positive (which is what
the P1b clause of Nontriviality says of the messages built from them); every P2b repeats a P2a,
so the decision, read off P2b messages, is the value of a P2a.

Fast Paxos's strengthening (`FInv`): a P2a message is either a fast ballot's "any" or carries a
value some acceptor voted for in a fast ballot (ClassicAccept picks a value of a fast quorum's
votes, its majority value or any of them); so every P2b message's value, and the decision, was
voted for in a fast ballot, which is `FastNontriviality`. -/

namespace TlaExamples.Proofs.SimplifiedFastPaxos
open LeanFM.Inductive TlaExamples.SimplifiedFastPaxos

theorem mem_send {s : St} {m m' : Msg} : m' ∈ send s m ↔ m' = m ∨ m' ∈ s.messages := by
  unfold send; split <;> simp_all <;> constructor <;> (try intro h) <;> (try rcases h with rfl | h) <;> simp_all

theorem get_set {l : List Nat} {a i x : Nat} (h : a < l.length) :
    (l.set a x)[i]! = if i = a then x else l[i]! := by
  simp only [getElem!_def, List.getElem?_set]
  by_cases hi : i = a
  · subst hi; simp [h]
  · simp [Ne.symm hi, hi]

theorem all_set {P : Nat → Prop} {l : List Nat} {a y : Nat} (hl : ∀ x ∈ l, P x) (hy : P y) :
    ∀ x ∈ l.set a y, P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | rfl
  · exact hl x h
  · exact hy

theorem mem_p1b {s : St} {b a vb v : Nat} : (b, a, vb, v) ∈ p1b s ↔ Msg.p1b b a vb v ∈ s.messages := by
  simp only [p1b, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, he⟩; cases m <;> simp at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he; exact hm
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_p2a {s : St} {b v : Nat} : (b, v) ∈ p2a s ↔ Msg.p2a b v ∈ s.messages := by
  simp only [p2a, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, he⟩; cases m <;> simp at he; obtain ⟨rfl, rfl⟩ := he; exact hm
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_p2b {s : St} {b a v : Nat} : (b, a, v) ∈ p2b s ↔ Msg.p2b b a v ∈ s.messages := by
  simp only [p2b, List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, he⟩; cases m <;> simp at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact hm
  · intro h; exact ⟨_, h, rfl⟩

theorem p2bQuorum_mem {s : St} {b : Nat} {q : List Nat} {M : List (Nat × Nat × Nat)}
    (h : p2bQuorum s b q = some M) : ∀ x ∈ M, x.1 = b ∧ Msg.p2b x.1 x.2.1 x.2.2 ∈ s.messages := by
  unfold p2bQuorum at h
  simp only at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    rintro ⟨b', a, v⟩ hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2.1, mem_p2b.1 hx.1⟩
  · simp at h


/-- `paxos`, with the ballots a parameter. -/
def paxosOf (B : List Nat) : Search St where
  init := [init]
  actions :=
    [("PaxosPrepare", paxosPrepare B), ("PaxosPromise", paxosPromise),
     ("PaxosAccept", paxosAccept B), ("PaxosAccepted", paxosAccepted),
     ("PaxosDecide", paxosDecide B)]
  key := symmetric

theorem paxos_eq : paxos = paxosOf [0, 1, 2] := rfl

/-- The strengthening for Paxos.tla: the replicas' variables and every message carry ballots of
`B` and values of `values`, no ballot but the initial 0 is ever 0 in a message, a replica's
`maxValue` is a value exactly when its `maxVBallot` is positive, every P2b message repeats a P2a
message, and the decision is the value of a P2a message. -/
structure PInv (B : List Nat) (s : St) : Prop where
  lb : s.maxBallot.length = 4
  lvb : s.maxVBallot.length = 4
  lv : s.maxValue.length = 4
  mb : ∀ x ∈ s.maxBallot, x ∈ B
  mvb : ∀ x ∈ s.maxVBallot, x ∈ B
  rep : ∀ i < 4, (s.maxValue[i]! ∈ values ∨ s.maxVBallot[i]! = 0) ∧ (s.maxValue[i]! = noneV ∨ 0 < s.maxVBallot[i]!)
  m1a : ∀ b, Msg.p1a b ∈ s.messages → b ∈ B ∧ b ≠ 0
  m1b : ∀ b a vb v, Msg.p1b b a vb v ∈ s.messages →
    b ∈ B ∧ b ≠ 0 ∧ (v ∈ values ∨ vb = 0) ∧ (v = noneV ∨ 0 < vb)
  m2a : ∀ b v, Msg.p2a b v ∈ s.messages → b ∈ B ∧ b ≠ 0 ∧ v ∈ values
  m2b : ∀ b a v, Msg.p2b b a v ∈ s.messages → Msg.p2a b v ∈ s.messages
  dec : s.decision = noneV ∨ ∃ b, Msg.p2a b s.decision ∈ s.messages
  cv : s.cValue = noneV

theorem pinit (B : List Nat) (h0 : 0 ∈ B) : PInv B init := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl, rfl⟩
  · simp [init, replicas, h0]
  · simp [init, replicas, h0]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  all_goals simp [init]


theorem send_mono {s : St} {m m' : Msg} (h : m' ∈ s.messages) : m' ∈ send s m := mem_send.2 (Or.inr h)

theorem mem_replicas {a : Nat} (h : a ∈ replicas) : a < 4 := by
  simp only [replicas, List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem mem_values {v : Nat} (h : v ∈ values) : v ≤ 2 := by
  simp only [values, List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem pstep (B : List Nat) : ∀ a ∈ (paxosOf B).actions, ∀ s, PInv B s → ∀ t ∈ a.2 s, PInv B t := by
  intro act hact s hs t ht
  obtain ⟨lb, lvb, lv, mb, mvb, rep, m1a, m1b, m2a, m2b, dec, cv⟩ := hs
  have dec' : t.decision = s.decision → (∀ x, x ∈ s.messages → x ∈ t.messages) →
      t.decision = noneV ∨ ∃ b, Msg.p2a b t.decision ∈ t.messages := by
    intro hd hm; rw [hd]; rcases dec with h | ⟨b, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hm _ h⟩
  simp only [paxosOf, List.mem_cons, List.not_mem_nil, or_false] at hact
  rcases hact with rfl | rfl | rfl | rfl | rfl
  · -- PaxosPrepare
    simp only [paxosPrepare, List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨b, ⟨hb, hb0⟩, rfl⟩ := ht
    refine ⟨lb, lvb, lv, mb, mvb, rep, ?_, ?_, ?_, ?_, dec' rfl fun _ => send_mono, cv⟩
    · intro b' h; rcases mem_send.1 h with h | h
      · cases h; exact ⟨hb, hb0⟩
      · exact m1a _ h
    · intro b' a vb v h; rcases mem_send.1 h with h | h
      · cases h
      · exact m1b _ _ _ _ h
    · intro b' v h; rcases mem_send.1 h with h | h
      · cases h
      · exact m2a _ _ h
    · intro b' a v h; rcases mem_send.1 h with h | h
      · cases h
      · exact send_mono (m2b _ _ _ h)
  · -- PaxosPromise
    simp only [paxosPromise, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨a, ha, m, hm, he⟩ := ht
    have ha4 := mem_replicas ha
    cases m with
    | p1a b =>
      simp only at he
      split at he
      · simp only [Option.some.injEq] at he; subst he
        obtain ⟨hbB, hb0⟩ := m1a b hm
        refine ⟨by simp [lb], lvb, lv, all_set mb hbB, mvb, rep, ?_, ?_, ?_, ?_, dec' rfl fun _ => send_mono, cv⟩
        · intro b' h; rcases mem_send.1 h with h | h
          · cases h
          · exact m1a _ h
        · intro b' a' vb v h; rcases mem_send.1 h with h | h
          · cases h; exact ⟨hbB, hb0, rep a ha4⟩
          · exact m1b _ _ _ _ h
        · intro b' v h; rcases mem_send.1 h with h | h
          · cases h
          · exact m2a _ _ h
        · intro b' a' v h; rcases mem_send.1 h with h | h
          · cases h
          · exact send_mono (m2b _ _ _ h)
      · simp at he
    | _ => simp at he
  · -- PaxosAccept
    simp only [paxosAccept, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨b, hb, q, hq, v, hv, he⟩ := ht
    try simp only at he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, hq'⟩, _⟩ := hc
      -- the quorum is not empty, so some P1b message of ballot b exists
      have hb0 : b ≠ 0 := by
        obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ q := by
          simp only [quorums, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self⟩
        obtain ⟨⟨b', a', vb, v'⟩, hx, _⟩ := hq' a0 ha0
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        obtain ⟨hx, rfl, _⟩ := hx
        exact (m1b _ _ _ _ (mem_p1b.1 hx)).2.1
      refine ⟨lb, lvb, lv, mb, mvb, rep, ?_, ?_, ?_, ?_, dec' rfl fun _ => send_mono, cv⟩
      · intro b' h; rcases mem_send.1 h with h | h
        · cases h
        · exact m1a _ h
      · intro b' a vb v h; rcases mem_send.1 h with h | h
        · cases h
        · exact m1b _ _ _ _ h
      · intro b' v' h; rcases mem_send.1 h with h | h
        · cases h; exact ⟨hb, hb0, hv⟩
        · exact m2a _ _ h
      · intro b' a v' h; rcases mem_send.1 h with h | h
        · cases h
        · exact send_mono (m2b _ _ _ h)
    · simp at he
  · -- PaxosAccepted
    simp only [paxosAccepted, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨a, ha, ⟨b, v⟩, hbv, he⟩ := ht
    have ha4 := mem_replicas ha
    simp only at he
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      have h2a := mem_p2a.1 hbv
      obtain ⟨hbB, hb0, hvv⟩ := m2a _ _ h2a
      refine ⟨by simp [lb], by simp [lvb], by simp [lv], all_set mb hbB, all_set mvb hbB, ?_, ?_, ?_, ?_, ?_,
        dec' rfl fun _ => send_mono, cv⟩
      · intro i hi
        simp only [get_set (lv ▸ ha4), get_set (lvb ▸ ha4)]
        split
        · exact ⟨Or.inl hvv, Or.inr (by omega)⟩
        · exact rep i hi
      · intro b' h; rcases mem_send.1 h with h | h
        · cases h
        · exact m1a _ h
      · intro b' a vb v h; rcases mem_send.1 h with h | h
        · cases h
        · exact m1b _ _ _ _ h
      · intro b' v' h; rcases mem_send.1 h with h | h
        · cases h
        · exact m2a _ _ h
      · intro b' a' v' h; rcases mem_send.1 h with h | h
        · cases h; exact send_mono h2a
        · exact send_mono (m2b _ _ _ h)
    · simp at he
  · -- PaxosDecide
    simp only [paxosDecide, List.mem_flatMap] at ht
    obtain ⟨b, hb, q, hq, ht⟩ := ht
    split at ht
    · rename_i M hM
      simp only [List.mem_map] at ht
      obtain ⟨⟨b', a, v⟩, hx, rfl⟩ := ht
      have h2b := (p2bQuorum_mem hM _ hx).2
      exact ⟨lb, lvb, lv, mb, mvb, rep, m1a, m1b, m2a, m2b, Or.inr ⟨b', m2b _ _ _ h2b⟩, cv⟩
    · simp at ht

theorem pprops (B : List Nat) (s : St) (h : PInv B s) :
    typeOK B s = true ∧ paxosNontriviality s = true := by
  obtain ⟨lb, lvb, lv, mb, mvb, rep, m1a, m1b, m2a, m2b, dec, cv⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨?_, mb⟩, mvb⟩, ?_⟩, by rw [cv]; decide⟩
    · rcases dec with h | ⟨b, h⟩
      · rw [h]; decide
      · have := mem_values (m2a _ _ h).2.2; simp only [noneV]; omega
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have := rep i (lv ▸ hi)
      have e : s.maxValue[i]! = s.maxValue[i] := by simp [hi]
      rw [e] at this
      rcases this with ⟨h1 | h1, h2 | h2⟩
      · have := mem_values h1; simp only [noneV]; omega
      · have := mem_values h1; simp only [noneV]; omega
      · rw [h2]; decide
      · omega
  · simp only [paxosNontriviality, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true]
    refine ⟨?_, ?_⟩
    · rcases dec with h | ⟨b, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨(b, s.decision), mem_p2a.2 h, rfl⟩
    · rintro ⟨b, a, vb, v⟩ hx
      obtain ⟨_, _, h1, h2⟩ := m1b _ _ _ _ (mem_p1b.1 hx)
      exact ⟨h1, h2⟩

/-- Paxos.tla for every set of ballots holding 0 (`Paxos.cfg` has {0, 1, 2}). -/
theorem paxos_invariants_general (B : List Nat) (h0 : 0 ∈ B) :
    ∀ s, (paxosOf B).toSpec.Reachable s → typeOK B s = true ∧ paxosNontriviality s = true :=
  fun s hs => pprops B s (invariant _ _ (by simp [paxosOf]; exact pinit B h0) (pstep B) s hs)

/-- `Paxos.cfg`: PaxosTypeOK and PaxosNontriviality. -/
theorem paxos_invariants :
    ∀ s, paxos.toSpec.Reachable s → typeOK [0, 1, 2] s = true ∧ paxosNontriviality s = true := by
  rw [paxos_eq]; exact paxos_invariants_general _ (by decide)


/-- A P2b message of a fast ballot carries `v`. -/
def FastVoted (s : St) (v : Nat) : Prop := ∃ f a, f ∈ fastBallots ∧ Msg.p2b f a v ∈ s.messages

theorem fastVoted_send {s : St} {m : Msg} {v : Nat} (h : FastVoted s v) : FastVoted { s with messages := send s m } v := by
  obtain ⟨f, a, hf, h⟩ := h; exact ⟨f, a, hf, send_mono h⟩

/-- The strengthening for FastPaxos.tla: ballots stay within 0..4 and values within 0..2 (or none),
a P2a message is either a fast ballot's "any" or a value some acceptor voted for in a fast ballot,
and so is every P2b message's value and the decision. -/
structure FInv (s : St) : Prop where
  mb : ∀ x ∈ s.maxBallot, x ≤ 4
  mvb : ∀ x ∈ s.maxVBallot, x ≤ 4
  mv : ∀ x ∈ s.maxValue, x ≤ 3
  m2a : ∀ b v, Msg.p2a b v ∈ s.messages → b ≤ 4 ∧ ((v = anyV ∧ b ∈ fastBallots) ∨ (v ∈ values ∧ FastVoted s v))
  m2b : ∀ b a v, Msg.p2b b a v ∈ s.messages → v ∈ values ∧ FastVoted s v
  dec : s.decision = noneV ∨ FastVoted s s.decision
  cv : s.cValue ≤ 3

theorem finit : FInv init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl rfl, by decide⟩ <;> simp [init, replicas, noneV]

theorem anyV_not_value : anyV ∉ values := by decide

theorem fstep : ∀ a ∈ fastPaxos.actions, ∀ s, FInv s → ∀ t ∈ a.2 s, FInv t := by
  intro act hact s hs t ht
  obtain ⟨mb, mvb, mv, m2a, m2b, dec, cv⟩ := hs
  -- sending a message keeps every fact about the messages already sent
  have keep : ∀ m : Msg, (∀ b v, Msg.p2a b v = m → b ≤ 4 ∧ ((v = anyV ∧ b ∈ fastBallots) ∨ (v ∈ values ∧ FastVoted s v))) →
      (∀ b a v, Msg.p2b b a v = m → v ∈ values ∧ FastVoted { s with messages := send s m } v) →
      (∀ b v, Msg.p2a b v ∈ send s m → b ≤ 4 ∧ ((v = anyV ∧ b ∈ fastBallots) ∨
        (v ∈ values ∧ FastVoted { s with messages := send s m } v))) ∧
      (∀ b a v, Msg.p2b b a v ∈ send s m → v ∈ values ∧ FastVoted { s with messages := send s m } v) := by
    intro m h1 h2
    refine ⟨fun b v h => ?_, fun b a v h => ?_⟩
    · rcases mem_send.1 h with h | h
      · obtain ⟨hb, h | ⟨hv, hw⟩⟩ := h1 b v h
        · exact ⟨hb, Or.inl h⟩
        · exact ⟨hb, Or.inr ⟨hv, fastVoted_send hw⟩⟩
      · obtain ⟨hb, h | ⟨hv, hw⟩⟩ := m2a b v h
        · exact ⟨hb, Or.inl h⟩
        · exact ⟨hb, Or.inr ⟨hv, fastVoted_send hw⟩⟩
    · rcases mem_send.1 h with h | h
      · exact h2 b a v h
      · obtain ⟨hv, hw⟩ := m2b b a v h; exact ⟨hv, fastVoted_send hw⟩
  have decs : ∀ m : Msg, s.decision = noneV ∨ FastVoted { s with messages := send s m } s.decision := by
    intro m; rcases dec with h | h
    · exact Or.inl h
    · exact Or.inr (fastVoted_send h)
  simp only [fastPaxos, List.mem_cons, List.not_mem_nil, or_false] at hact
  rcases hact with rfl | rfl | rfl | rfl | rfl | rfl
  · -- FastAny
    simp only [fastAny, List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    obtain ⟨k1, k2⟩ := keep (.p2a f anyV)
      (fun b v h => by cases h; exact ⟨by simp [fastBallots] at hf; omega, Or.inl ⟨rfl, hf⟩⟩)
      (fun _ _ _ h => by cases h)
    exact ⟨mb, mvb, mv, k1, k2, decs _, cv⟩
  · -- FastPropose
    simp only [fastPropose, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨a, ha, ⟨b, w⟩, hbw, v, hv, he⟩ := ht
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      obtain ⟨rfl, _⟩ := hc
      obtain ⟨hb, h | ⟨h, _⟩⟩ := m2a _ _ (mem_p2a.1 hbw)
      · have hvl := mem_values hv
        obtain ⟨k1, k2⟩ := keep (.p2b b a v) (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h; exact ⟨hv, b, a, h.2, mem_send.2 (Or.inl rfl)⟩)
        exact ⟨all_set mb hb, all_set mvb hb, all_set mv (by omega), k1, k2, decs _, cv⟩
      · exact absurd h anyV_not_value
    · simp at he
  · -- FastDecide
    simp only [fastDecide, List.mem_flatMap] at ht
    obtain ⟨b, hb, q, hq, ht⟩ := ht
    split at ht
    · rename_i M hM
      split at ht
      · simp only [List.mem_map] at ht
        obtain ⟨⟨b', a, v⟩, hx, rfl⟩ := ht
        obtain ⟨rfl, h2b⟩ := p2bQuorum_mem hM _ hx
        exact ⟨mb, mvb, mv, m2a, m2b, Or.inr ⟨_, _, hb, h2b⟩, cv⟩
      · simp at ht
    · simp at ht
  · -- ClassicAccept
    simp only [classicAccept, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨b, hb, f, hf, q, hq, v, hv, he⟩ := ht
    split at he
    · split at he
      · rename_i M hM
        -- v is the value of a vote of M, a fast ballot's quorum
        have hx : (if (valuesOf M).any (isMajorityValue M) then isMajorityValue M v = true else v ∈ valuesOf M) →
            ∃ x ∈ M, x.2.2 = v := by
          intro hc
          split at hc
          · simp only [isMajorityValue, decide_eq_true_eq] at hc
            have hne : M.filter (fun x => decide (x.2.2 = v)) ≠ [] := by
              intro h; rw [h] at hc; simp at hc
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
            simp only [List.mem_filter, decide_eq_true_eq] at hx
            exact ⟨x, hx⟩
          · simp only [valuesOf, List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hc
            exact hc.2
        have hc : (if (valuesOf M).any (isMajorityValue M) then isMajorityValue M v = true else v ∈ valuesOf M) ∧
            { s with cValue := v, messages := send s (.p2a b v) } = t := by
          split <;> rename_i h <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] at he ⊢
          all_goals first
            | exact ⟨he.1.2, he.2⟩
            | (split at he
               · rename_i hh; simp only [Option.some.injEq] at he; exact ⟨by simpa using hh.2, he⟩
               · simp at he)
        obtain ⟨hc, rfl⟩ := hc
        have hw : FastVoted s v := by
          obtain ⟨x, hxM, hxv⟩ := hx hc
          obtain ⟨hxf, h2b⟩ := p2bQuorum_mem hM x hxM
          rw [hxf, hxv] at h2b
          exact ⟨_, _, hf, h2b⟩
        obtain ⟨k1, k2⟩ := keep (.p2a b v)
          (fun _ _ h => by cases h; exact ⟨by simp [classicBallots] at hb; omega, Or.inr ⟨hv, hw⟩⟩)
          (fun _ _ _ h => by cases h)
        exact ⟨mb, mvb, mv, k1, k2, decs _, by have := mem_values hv; simp only; omega⟩
      · simp at he
    · simp at he
  · -- ClassicAccepted
    simp only [paxosAccepted, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨a, ha, ⟨b, v⟩, hbv, he⟩ := ht
    split at he
    · rename_i hc
      simp only [Option.some.injEq] at he; subst he
      have h2a := mem_p2a.1 hbv
      obtain ⟨hb, h | ⟨_, hw⟩⟩ := m2a _ _ h2a
      · exact absurd (h.1 ▸ hc.1) anyV_not_value
      · have hvl := mem_values hc.1
        obtain ⟨k1, k2⟩ := keep (.p2b b a v) (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h; exact ⟨hc.1, fastVoted_send hw⟩)
        exact ⟨all_set mb hb, all_set mvb hb, all_set mv (by omega), k1, k2, decs _, cv⟩
    · simp at he
  · -- ClassicDecide
    simp only [paxosDecide, List.mem_flatMap] at ht
    obtain ⟨b, hb, q, hq, ht⟩ := ht
    split at ht
    · rename_i M hM
      simp only [List.mem_map] at ht
      obtain ⟨⟨b', a, v⟩, hx, rfl⟩ := ht
      have h2b := (p2bQuorum_mem hM _ hx).2
      exact ⟨mb, mvb, mv, m2a, m2b, Or.inr (m2b _ _ _ h2b).2, cv⟩
    · simp at ht

theorem fprops (s : St) (h : FInv s) :
    typeOK [0, 1, 2, 3, 4] s = true ∧ fastNontriviality s = true := by
  obtain ⟨mb, mvb, mv, m2a, m2b, dec, cv⟩ := h
  have b5 : ∀ x, x ≤ 4 → x ∈ [0, 1, 2, 3, 4] := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  refine ⟨?_, ?_⟩
  · simp only [typeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨?_, fun x hx => b5 x (mb x hx)⟩, fun x hx => b5 x (mvb x hx)⟩, mv⟩, cv⟩
    rcases dec with h | ⟨f, a, _, h⟩
    · rw [h]; decide
    · have := mem_values (m2b _ _ _ h).1; simp only [noneV]; omega
  · simp only [fastNontriviality, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rcases dec with h | ⟨f, a, hf, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(f, a, s.decision), mem_p2b.2 h, by simp [hf]⟩

/-- `FastPaxos.cfg`: FastTypeOK and FastNontriviality. -/
theorem fastPaxos_invariants :
    ∀ s, fastPaxos.toSpec.Reachable s → typeOK [0, 1, 2, 3, 4] s = true ∧ fastNontriviality s = true :=
  fun s hs => fprops s (invariant _ _ (by simp [fastPaxos]; exact finit) fstep s hs)

/--
info: 'TlaExamples.Proofs.SimplifiedFastPaxos.fastPaxos_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fastPaxos_invariants
/--
info: 'TlaExamples.Proofs.SimplifiedFastPaxos.paxos_invariants_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paxos_invariants_general

end TlaExamples.Proofs.SimplifiedFastPaxos
