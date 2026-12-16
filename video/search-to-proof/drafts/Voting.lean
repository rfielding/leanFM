import LeanFM.Inductive

/-!
# Paxos agrees, for every number of acceptors (selfhost.logic.search-to-proof)

`QuorumWrite` and `Takeover` in `spec/PaxosKV.leanfm` say which messages a write exchanges. What
keeps two leaders from committing different values is the acceptors' state, and that is stated
here as Lamport's Voting does: each acceptor has the highest ballot it has heard of (`maxBal`) and
the value it voted for at each ballot (`votes`). `Promise` raises `maxBal`; `DurableAccepted` is a
vote. A value is chosen at a ballot when a majority voted for it there.

The proof holds for any number of acceptors, ballots and values. The same definitions run through
`LeanFM.Inductive.explore` on three acceptors (spec/VotingSearch.lean), where the state count grows
with every ballot and value added, while this proof is checked once.
-/

namespace PaxosKV.Voting

/-! ## Majority quorums -/

/-- How many acceptors satisfy `p`. -/
def cnt (n : Nat) (p : Fin n → Bool) : Nat := (List.finRange n).countP p

/-- A majority: more than half the acceptors satisfy `p`. Majorities are upward closed, so "some
majority all satisfy p" is "the acceptors satisfying p are a majority". -/
def isQ (n : Nat) (p : Fin n → Bool) : Bool := decide (n < 2 * cnt n p)

theorem countP_add_le (l : List α) (p q : α → Bool) :
    l.countP p + l.countP q ≤ l.length + l.countP (fun a => p a && q a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

theorem countP_mono (l : List α) (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x
    · cases q x <;> simp <;> omega
    · simp [h x hp]; omega

/-- Two majorities share an acceptor. -/
theorem inter {n : Nat} {p q : Fin n → Bool} (hp : isQ n p = true) (hq : isQ n q = true) :
    ∃ a, p a = true ∧ q a = true := by
  simp only [isQ, decide_eq_true_eq, cnt] at hp hq
  have h := countP_add_le (List.finRange n) p q
  rw [List.length_finRange] at h
  have : 0 < (List.finRange n).countP (fun a => p a && q a) := by omega
  obtain ⟨a, _, ha⟩ := List.countP_pos_iff.mp this
  simp only [Bool.and_eq_true] at ha
  exact ⟨a, ha.1, ha.2⟩

/-- A superset of a majority is a majority. -/
theorem mono {n : Nat} {p q : Fin n → Bool} (h : ∀ a, p a = true → q a = true) (hp : isQ n p = true) :
    isQ n q = true := by
  simp only [isQ, decide_eq_true_eq, cnt] at hp ⊢
  have := countP_mono (List.finRange n) p q h
  omega

/-! ## The acceptors' state and its steps -/

structure St (n : Nat) where
  maxBal : Fin n → Nat
  votes : Fin n → Nat → Option Nat

def init (n : Nat) : St n := { maxBal := fun _ => 0, votes := fun _ _ => none }

/-- Acceptor `a` voted `v` at ballot `c`, or did not vote there and never will (its `maxBal` is
past `c`). -/
def good (s : St n) (c v : Nat) (a : Fin n) : Bool :=
  s.votes a c == some v || (s.votes a c == none && decide (c < s.maxBal a))

/-- `v` is safe at ballot `b`: at every earlier ballot a majority voted `v` or never will vote. -/
def safeAt (s : St n) (b v : Nat) : Bool := (List.range b).all fun c => isQ n (good s c v)

/-- No acceptor voted a value other than `v` at ballot `b`. -/
def oneValue (s : St n) (b v : Nat) : Bool :=
  (List.finRange n).all fun a => match s.votes a b with
    | none => true
    | some w => w == v

/-- `Promise`: acceptor `a` hears of ballot `b`, higher than any it knew. -/
def promise (s : St n) (a : Fin n) (b : Nat) : St n :=
  { s with maxBal := fun x => if x = a then b else s.maxBal x }

def canPromise (s : St n) (a : Fin n) (b : Nat) : Bool := decide (s.maxBal a < b)

/-- `DurableAccepted`: acceptor `a` votes `v` at ballot `b`. -/
def vote (s : St n) (a : Fin n) (b v : Nat) : St n :=
  { maxBal := fun x => if x = a then b else s.maxBal x
    votes := fun x c => if x = a ∧ c = b then some v else s.votes x c }

def canVote (s : St n) (a : Fin n) (b v : Nat) : Bool :=
  decide (s.maxBal a ≤ b) && s.votes a b == none && oneValue s b v && safeAt s b v

/-- The steps, for every ballot and value. -/
inductive Next : St n → St n → Prop
  | promise (s : St n) (a : Fin n) (b : Nat) : canPromise s a b = true → Next s (promise s a b)
  | vote (s : St n) (a : Fin n) (b v : Nat) : canVote s a b v = true → Next s (vote s a b v)

inductive Reachable (n : Nat) : St n → Prop
  | init : Reachable n (init n)
  | step {s t : St n} : Reachable n s → Next s t → Reachable n t

/-- `v` is chosen at ballot `b`: a majority voted it there. -/
def chosenAt (s : St n) (b v : Nat) : Bool := isQ n fun a => s.votes a b == some v

/-! ## The inductive invariant -/

/-- One value per ballot, and every vote safe at its ballot. -/
structure Inv (s : St n) : Prop where
  oneValuePerBallot : ∀ a1 a2 b v w, s.votes a1 b = some v → s.votes a2 b = some w → v = w
  votesSafe : ∀ a b v, s.votes a b = some v → safeAt s b v = true

theorem safeAt_iff (s : St n) (b v : Nat) :
    safeAt s b v = true ↔ ∀ c, c < b → isQ n (good s c v) = true := by
  simp [safeAt, List.all_eq_true, List.mem_range]

theorem oneValue_iff (s : St n) (b v : Nat) :
    oneValue s b v = true ↔ ∀ a w, s.votes a b = some w → w = v := by
  simp only [oneValue, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a w hw
    have := h a
    rw [hw] at this
    simpa using this
  · intro h a
    cases hv : s.votes a b with
    | none => rfl
    | some w => simpa using h a w hv

/-- Safety survives a promise: `maxBal` only grows. -/
theorem safeAt_promise (s : St n) (a : Fin n) (b : Nat) (hb : canPromise s a b = true) (c v : Nat)
    (h : safeAt s c v = true) : safeAt (promise s a b) c v = true := by
  rw [safeAt_iff] at h ⊢
  intro d hd
  apply mono _ (h d hd)
  intro x hx
  simp only [canPromise, decide_eq_true_eq] at hb
  simp only [good, promise, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  by_cases hxa : x = a
  · subst hxa; simp only [if_true]; omega
  · simp only [hxa, if_false]; exact hx

/-- Safety survives a vote: the voter could not vote at an earlier ballot it had passed, and its
`maxBal` only grows. -/
theorem safeAt_vote (s : St n) (a : Fin n) (b v : Nat) (hv : canVote s a b v = true) (c w : Nat)
    (h : safeAt s c w = true) : safeAt (vote s a b v) c w = true := by
  simp only [canVote, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨hle, hnone⟩, _⟩, _⟩ := hv
  rw [safeAt_iff] at h ⊢
  intro d hd
  apply mono _ (h d hd)
  intro x hx
  simp only [good, vote, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  by_cases hxa : x = a
  · subst hxa
    by_cases hdb : d = b
    · subst hdb
      rw [hnone] at hx
      simp at hx
      omega
    · simp only [hdb, and_false, if_false, if_true]
      rcases hx with hx | ⟨hx1, hx2⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx1, by omega⟩
  · simp only [hxa, false_and, if_false]
    exact hx

theorem inv_init : Inv (init n) where
  oneValuePerBallot := by intro _ _ _ _ _ h; simp [init] at h
  votesSafe := by intro _ _ _ h; simp [init] at h

theorem inv_step {s t : St n} (hi : Inv s) (hn : Next s t) : Inv t := by
  cases hn with
  | promise s a b hb =>
    exact { oneValuePerBallot := hi.oneValuePerBallot
            votesSafe := fun x c w h => safeAt_promise s a b hb c w (hi.votesSafe x c w h) }
  | vote s a b v hv =>
    have hv' := hv
    simp only [canVote, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv'
    obtain ⟨⟨⟨_, _⟩, hone⟩, hsafe⟩ := hv'
    rw [oneValue_iff] at hone
    refine { oneValuePerBallot := ?_, votesSafe := ?_ }
    · intro a1 a2 c x y h1 h2
      simp only [vote] at h1 h2
      by_cases e1 : a1 = a ∧ c = b <;> by_cases e2 : a2 = a ∧ c = b
      · simp only [e1, e2, and_self, if_true, Option.some.injEq] at h1 h2; omega
      · simp only [e1, and_self, if_true, Option.some.injEq, e2, if_false] at h1 h2
        obtain ⟨_, hc⟩ := e1; subst hc
        exact h1 ▸ (hone a2 y h2).symm
      · simp only [e1, if_false, e2, and_self, if_true, Option.some.injEq] at h1 h2
        obtain ⟨_, hc⟩ := e2; subst hc
        exact h2 ▸ hone a1 x h1
      · simp only [e1, e2, if_false] at h1 h2
        exact hi.oneValuePerBallot a1 a2 c x y h1 h2
    · intro x c w h
      simp only [vote] at h
      by_cases e : x = a ∧ c = b
      · simp only [e, and_self, if_true, Option.some.injEq] at h
        obtain ⟨_, hc⟩ := e; subst hc; subst h
        exact safeAt_vote s a c v hv c v hsafe
      · simp only [e, if_false] at h
        exact safeAt_vote s a b v hv c w (hi.votesSafe x c w h)

theorem inv_reachable {s : St n} (h : Reachable n s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ hn ih => exact inv_step ih hn

/-- From the invariant: values chosen at two ballots are equal. -/
theorem consistent {s : St n} (hi : Inv s) {b b' v w : Nat}
    (hv : chosenAt s b v = true) (hw : chosenAt s b' w = true) : v = w := by
  -- the case b < b': a voter at b' had w safe at b, and a majority chose v there
  have lt : ∀ {b b' v w}, b < b' → chosenAt s b v = true → chosenAt s b' w = true → v = w := by
    intro b b' v w hlt hv hw
    obtain ⟨a2, ha2, _⟩ := inter hw hw
    simp only [beq_iff_eq] at ha2
    have hs := (safeAt_iff s b' w).mp (hi.votesSafe a2 b' w ha2) b hlt
    obtain ⟨a, hav, hag⟩ := inter hv hs
    simp only [beq_iff_eq] at hav
    simp only [good, hav, Bool.or_eq_true, beq_iff_eq, Option.some.injEq, Bool.and_eq_true,
      reduceCtorEq, false_and, or_false] at hag
    exact hag
  rcases Nat.lt_trichotomy b b' with h | h | h
  · exact lt h hv hw
  · subst h
    obtain ⟨a, ha, hb⟩ := inter hv hw
    simp only [beq_iff_eq] at ha hb
    exact hi.oneValuePerBallot a a b v w ha hb
  · exact (lt h hw hv).symm

/-- Paxos agrees: in every reachable state, for any number of acceptors, two chosen values are
equal, whatever ballots chose them. -/
theorem agreement {s : St n} (h : Reachable n s) {b b' v w : Nat}
    (hv : chosenAt s b v = true) (hw : chosenAt s b' w = true) : v = w :=
  consistent (inv_reachable h) hv hw

end PaxosKV.Voting
