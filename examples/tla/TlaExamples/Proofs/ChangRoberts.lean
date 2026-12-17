import TlaExamples.ChangRoberts

/-! # Chang and Roberts' leader election: TypeOK and Correctness, proved

What is proved: in every reachable state of `ChangRoberts.spec` (N = 3, Id the identity, as
MCChangRoberts.cfg fixes them; the transliteration fixes N, so the theorem is for the config's
constants) TypeOK holds, and Correctness: a node that has won is an initiator, every other node has
lost, and every other initiator has a larger id.

Correctness is not inductive. What makes it true is where the messages have been:

* `msg`: a message `i` in flight to node `k` carries an initiator's id, and every node it has
  passed on its way from `i` to `k` (`onPath`) is lost. A node passes a message on only when it is
  lost or becomes lost, so the path behind a message is all lost nodes; when `i` comes back to `i`
  the path is the whole ring, so a winner finds every other node lost (`won`).
* `lost`: a lost node is no initiator, or some smaller initiator beat it.

"Every other initiator is larger" then follows without being an invariant of its own
(`winner_min`): an initiator smaller than the winner is lost, so a smaller one still beat it, and so
on down, which cannot go on for ever (strong induction on the id).

Only the ring arithmetic (`onPath_succ`, `onPath_self`, `not_onPath_next`, checked by `decide` over
the three nodes), the initial states and `mem_entries` use N = 3; the rest is written for any ring. -/

namespace TlaExamples.Proofs.ChangRoberts
open LeanFM.Inductive TlaExamples.ChangRoberts

theorem mem_nodes {p : Nat} : p ∈ nodes ↔ 1 ≤ p ∧ p ≤ N := by
  simp only [nodes, List.mem_range'_1]; omega

theorem get_set {α : Type} [Inhabited α] {l : List α} {k j : Nat} {v : α} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hl : k ≤ l.length) : ChangRoberts.get (l.set (k - 1) v) j = if j = k then v else ChangRoberts.get l j := by
  simp only [ChangRoberts.get, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = k
  · subst h; simp [show j - 1 < l.length by omega]
  · have : k - 1 ≠ j - 1 := by omega
    simp [this, h]

theorem get_upd {α : Type} [Inhabited α] {l : List α} {k j : Nat} {f : α → α} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hl : k ≤ l.length) : ChangRoberts.get (upd l k f) j = if j = k then f (ChangRoberts.get l k) else ChangRoberts.get l j := by
  simp only [upd]; rw [get_set hk hj hl]; rfl

theorem mem_ins {x y : Nat} {l : List Nat} : y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons z zs ih =>
    simp only [ins]
    split
    · simp
    · split
      · subst_vars; simp
      · simp only [List.mem_cons, ih]; grind

/-- How far round the ring `p` lies from `i`, 0 at `i` itself. -/
def ahead (i p : Nat) : Nat := (p + N - i) % N

/-- `p` lies on the way of a message from `i` to `k`: after `i`, strictly before `k` (round the whole
ring when the message is back at `i`). -/
def onPath (i k p : Nat) : Prop := 0 < ahead i p ∧ (ahead i p < ahead i k ∨ k = i)

instance : Decidable (onPath i k p) := by unfold onPath; infer_instance

theorem onPath_succ : ∀ i ∈ nodes, ∀ k ∈ nodes, ∀ p ∈ nodes, onPath i (succ k) p → p = k ∨ onPath i k p := by
  decide
theorem onPath_self : ∀ i ∈ nodes, ∀ p ∈ nodes, p ≠ i → onPath i i p := by decide
theorem not_onPath_next : ∀ i ∈ nodes, ∀ p ∈ nodes, ¬ onPath i (succ i) p := by decide
theorem succ_mem : ∀ i ∈ nodes, succ i ∈ nodes := by decide

local notation "at'" => TlaExamples.ChangRoberts.get

/-- The inductive invariant. -/
structure Inv (s : St) : Prop where
  len : s.msgs.length = N ∧ s.pc.length = N ∧ s.initiator.length = N ∧ s.state.length = N
  pc : ∀ p ∈ nodes, at' s.pc p ≤ 1
  stateLe : ∀ p ∈ nodes, at' s.state p ≤ 2
  /-- A message in flight to `k` is an initiator's id, and every node it has passed is lost. -/
  msg : ∀ k ∈ nodes, ∀ i ∈ at' s.msgs k,
    i ∈ nodes ∧ at' s.initiator i = true ∧ ∀ p ∈ nodes, onPath i k p → at' s.state p = 1
  /-- A lost node is no initiator, or a smaller initiator beat it. -/
  lost : ∀ p ∈ nodes, at' s.state p = 1 → at' s.initiator p = false ∨ ∃ j ∈ nodes, at' s.initiator j = true ∧ j < p
  /-- A winner is an initiator and every other node is lost. -/
  won : ∀ n ∈ nodes, at' s.state n = 2 → at' s.initiator n = true ∧ ∀ p ∈ nodes, p ≠ n → at' s.state p = 1

/-- A winner is the smallest initiator: any initiator smaller would be lost, beaten by one smaller still. -/
theorem winner_min {s : St} (h : Inv s) {n : Nat} (hn : n ∈ nodes) (hw : at' s.state n = 2) :
    ∀ j ∈ nodes, at' s.initiator j = true → n ≤ j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj hi
    by_cases hjn : j = n
    · omega
    · have hl := (h.won n hn hw).2 j hj hjn
      rcases h.lost j hj hl with h' | ⟨j', hj', hi', hlt⟩
      · simp [hi] at h'
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih j' hlt hj' hi') hlt)

theorem init_inv : ∀ s ∈ spec.init, Inv s := by
  intro s hs
  simp [spec, bools, N, nodes, List.range'] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem n0_inv {s : St} {self : Nat} (hself : self ∈ nodes) (h : Inv s) : ∀ t ∈ n0 self s, Inv t := by
  have ⟨⟨lm, lp, li, ls⟩, hpc, hst, hmsg, hlost, hwon⟩ := h
  have hs1 := (mem_nodes.mp hself)
  intro t ht
  simp only [n0] at ht
  split at ht
  · simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨⟨?_, by simp [lp], li, ls⟩, ?_, hst, ?_, hlost, hwon⟩
    · split <;> simp [upd, lm]
    · intro p hp
      rw [get_set hs1.1 (mem_nodes.mp hp).1 (by omega)]
      split
      · omega
      · exact hpc p hp
    · intro k hk i hi
      split at hi
      · have hsk := succ_mem self hself
        rw [get_upd (mem_nodes.mp hsk).1 (mem_nodes.mp hk).1 (by have := mem_nodes.mp hsk; omega)] at hi
        split at hi
        · subst_vars
          rcases mem_ins.mp hi with rfl | hi
          · refine ⟨hself, by assumption, fun p hp hpath => ?_⟩
            exact absurd hpath (not_onPath_next i hself p hp)
          · exact hmsg _ hk i hi
        · exact hmsg k hk i hi
      · exact hmsg k hk i hi
  · simp at ht

theorem len_upd {α : Type} [Inhabited α] {l : List α} {k : Nat} {f : α → α} : (upd l k f).length = l.length := by
  simp [upd]

/-- What a channel holds after node `self` takes `i` from its own channel. -/
theorem mem_erase_upd {l : List (List Nat)} {self k i j : Nat} (hl : l.length = N) (hself : self ∈ nodes)
    (hk : k ∈ nodes) (hj : j ∈ at' (upd l self (·.erase i)) k) : j ∈ at' l k := by
  have := mem_nodes.mp hself; have := mem_nodes.mp hk
  rw [get_upd (by omega) (by omega) (by omega)] at hj
  split at hj
  · subst_vars; exact List.mem_of_mem_erase hj
  · exact hj

/-- What a channel holds after node `self` takes `i` from its own channel and passes it on. -/
theorem mem_fwd {l : List (List Nat)} {self k i j : Nat} (hl : l.length = N) (hself : self ∈ nodes)
    (hk : k ∈ nodes) (hj : j ∈ at' (upd (upd l self (·.erase i)) (succ self) (ins i)) k) :
    (k = succ self ∧ j = i) ∨ j ∈ at' l k := by
  have := mem_nodes.mp (succ_mem self hself); have := mem_nodes.mp hk
  rw [get_upd (by omega) (by omega) (by rw [len_upd]; omega)] at hj
  split at hj
  · subst_vars
    rcases mem_ins.mp hj with rfl | hj
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (mem_erase_upd hl hself (succ_mem self hself) hj)
  · exact Or.inr (mem_erase_upd hl hself hk hj)

theorem n1_inv {s : St} {self : Nat} (hself : self ∈ nodes) (h : Inv s) : ∀ t ∈ n1 self s, Inv t := by
  have ⟨⟨lm, lp, li, ls⟩, hpc, hst, hmsg, hlost, hwon⟩ := h
  have hs1 := mem_nodes.mp hself
  have gs := fun {p : Nat} (v : Nat) (hp : p ∈ nodes) =>
    get_set (l := s.state) (v := v) hs1.1 (mem_nodes.mp hp).1 (by omega)
  intro t ht
  simp only [n1] at ht
  split at ht
  case isFalse => simp at ht
  simp only [List.mem_map] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  obtain ⟨hin, hii, hipath⟩ := hmsg self hself i hi
  split
  · -- self is lost: it passes i on
    rename_i hlost1
    refine ⟨⟨by simp [len_upd, lm], lp, li, ls⟩, hpc, hst, ?_, hlost, hwon⟩
    intro k hk j hj
    rcases mem_fwd lm hself hk hj with ⟨rfl, rfl⟩ | hj
    · refine ⟨hin, hii, fun p hp hpath => ?_⟩
      rcases onPath_succ j hin self hself p hp hpath with rfl | hpath
      · exact hlost1
      · exact hipath p hp hpath
    · exact hmsg k hk j hj
  split
  · -- a smaller id: self is beaten, and passes it on
    rename_i hnl hlt
    refine ⟨⟨by simp [len_upd, lm], lp, li, by simp [ls]⟩, hpc, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [gs 1 hp]; split
      · omega
      · exact hst p hp
    · intro k hk j hj
      rcases mem_fwd lm hself hk hj with ⟨rfl, rfl⟩ | hj
      · refine ⟨hin, hii, fun p hp hpath => ?_⟩
        rw [gs 1 hp]; split
        · rfl
        · rcases onPath_succ j hin self hself p hp hpath with rfl | hpath
          · contradiction
          · exact hipath p hp hpath
      · obtain ⟨a, b, c⟩ := hmsg k hk j hj
        refine ⟨a, b, fun p hp hpath => ?_⟩
        rw [gs 1 hp]; split
        · rfl
        · exact c p hp hpath
    · intro p hp hp1
      rw [gs 1 hp] at hp1
      split at hp1
      · subst_vars; exact Or.inr ⟨i, hin, hii, hlt⟩
      · exact hlost p hp hp1
    · intro n hn hn2
      rw [gs 1 hn] at hn2
      split at hn2
      · simp at hn2
      · refine ⟨(hwon n hn hn2).1, fun p hp hpn => ?_⟩
        rw [gs 1 hp]; split
        · rfl
        · exact (hwon n hn hn2).2 p hp hpn
  split
  · -- its own id came back round: self wins
    rename_i hnl _ heq
    simp only [ChangRoberts.id] at heq; subst heq
    refine ⟨⟨by simp [len_upd, lm], lp, li, by simp [ls]⟩, hpc, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [gs 2 hp]; split
      · omega
      · exact hst p hp
    · intro k hk j hj
      obtain ⟨a, b, c⟩ := hmsg k hk j (mem_erase_upd lm hself hk hj)
      refine ⟨a, b, fun p hp hpath => ?_⟩
      rw [gs 2 hp]; split
      · subst_vars; exact absurd (c _ hp hpath) hnl
      · exact c p hp hpath
    · intro p hp hp1
      rw [gs 2 hp] at hp1
      split at hp1
      · simp at hp1
      · exact hlost p hp hp1
    · intro n hn hn2
      rw [gs 2 hn] at hn2
      split at hn2
      · subst_vars
        refine ⟨hii, fun p hp hpn => ?_⟩
        rw [gs 2 hp, ite_eq_right hpn]
        exact hipath p hp (onPath_self _ hself p hp hpn)
      · rename_i hni
        exact absurd ((hwon n hn hn2).2 i hself (Ne.symm hni)) hnl
  · -- a larger id: dropped
    exact ⟨⟨by simp [len_upd, lm], lp, li, ls⟩, hpc, hst,
      fun k hk j hj => hmsg k hk j (mem_erase_upd lm hself hk hj), hlost, hwon⟩

theorem inv_reachable : ∀ s, spec.toSpec.Reachable s → Inv s := by
  apply invariant _ _ init_inv
  simp only [spec, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rintro a ⟨n, hn, rfl | rfl⟩ s h t ht
  · exact n0_inv hn h t ht
  · exact n1_inv hn h t ht

/-- Each entry of a per-node list is the entry of some node. -/
theorem mem_entries {α : Type} [Inhabited α] {l : List α} (hl : l.length = N) :
    ∀ x ∈ l, ∃ p ∈ nodes, x = at' l p := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [N] at hl
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩

/-- MCChangRoberts.cfg (N = 3, Id the identity): TypeOK and Correctness in every reachable state. -/
theorem MCChangRoberts_invariants : ∀ s, spec.toSpec.Reachable s → typeOK s = true ∧ correctness s = true := by
  intro s hs
  have h := inv_reachable s hs
  have ⟨⟨lm, lp, li, ls⟩, hpc, hst, hmsg, hlost, hwon⟩ := h
  constructor
  · simp only [typeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun x hx => ?_, fun l hl x hx => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_entries lp x hx; exact hpc p hp
    · obtain ⟨k, hk, rfl⟩ := mem_entries lm l hl
      simpa [ChangRoberts.id] using (hmsg k hk x hx).1
    · obtain ⟨p, hp, rfl⟩ := mem_entries ls x hx; exact hst p hp
  · simp only [correctness, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.mem_filter, ChangRoberts.id]
    intro n hn
    by_cases h2 : at' s.state n = 2
    · right
      obtain ⟨hi, hothers⟩ := hwon n hn h2
      refine ⟨hi, fun m ⟨hm, hmn⟩ => ⟨hothers m hm (by simpa using hmn), ?_⟩⟩
      cases him : at' s.initiator m
      · exact Or.inl rfl
      · have := winner_min h hn h2 m hm him
        have : m ≠ n := by simpa using hmn
        exact Or.inr (by simp; omega)
    · left; simpa using h2

/--
info: 'TlaExamples.Proofs.ChangRoberts.MCChangRoberts_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MCChangRoberts_invariants

end TlaExamples.Proofs.ChangRoberts
