import LeanFM.Refinement

/-!
# The leader's write handler refines a key-value store

`QuorumWrite` in `spec/PaxosKV.leanfm` says which messages a write exchanges. This file says what
the leader's state does with them, and proves it is a key-value store to the browser, as a TLA+
refinement mapping would: the store is a function of the leader's state, and each step of the
leader is a write to the store or leaves it as it is.

The leader's state is its log of proposed writes, the durable acceptances each slot has, and how
many slots it has answered. Its three steps are the protocol's messages:

* `propose k v` is `Assign`: the leader gives a write the next slot, with no acceptance yet.
* `accept i` is a durable acceptance of slot `i`: the leader's own `Fsync` or a follower's
  `DurableAccepted`. There are three replicas, so a slot has at most three.
* `answer` commits the next slot of the answered prefix once two replicas hold it durably;
  `PutResult` reports how far that prefix has come.

The store the browser sees is what the answered slots write, in slot order. Proposing and
accepting leave it as it is (stutters); answering writes one key. The invariant carries the
durability claim: every answered slot has two durable acceptances. A leader that answers without
waiting for them still writes the same store, which is why the invariant, not the store, is where
it fails, as `early_breaks_quorum` shows.

This is a model of the handler, proved by Lean's kernel. `spec/WriteTrace.lean` judges the Go
code against it: each logged step of a run must be a step of this model, and each answer's store
must be the store this model's mapping gives.
-/

namespace PaxosKV.WriteRefines
open LeanFM.Refinement

abbrev Key := String
abbrev Val := String

/-- The store the browser sees: the value written last for each key. -/
abbrev Store := Key → Option Val

/-- The store with `k` written to `v`. -/
def put (st : Store) (k : Key) (v : Val) : Store := fun k' => if k' = k then some v else st k'

/-- A key-value store: empty at first, each step one write. -/
def store : Spec Store where
  init st := st = fun _ => none
  next st st' := ∃ k v, st' = put st k v

/-- The leader's state. -/
structure Leader where
  log : List (Key × Val)
  acks : Nat → Nat
  answered : Nat

/-- The leader's steps, one per message of `QuorumWrite` it takes part in. -/
inductive Step : Leader → Leader → Prop
  | propose (l : Leader) (k : Key) (v : Val) :
      Step l { l with log := l.log ++ [(k, v)], acks := fun i => if i = l.log.length then 0 else l.acks i }
  | accept (l : Leader) (i : Nat) : i < l.log.length → l.acks i < 3 →
      Step l { l with acks := fun j => if j = i then l.acks i + 1 else l.acks j }
  | answer (l : Leader) : l.answered < l.log.length → 2 ≤ l.acks l.answered →
      Step l { l with answered := l.answered + 1 }

/-- The leader as a state machine: nothing logged, nothing accepted, nothing answered. -/
def leader : Spec Leader where
  init l := l.log = [] ∧ l.acks = (fun _ => 0) ∧ l.answered = 0
  next := Step

/-- The store a list of writes builds, in order. -/
def build (ws : List (Key × Val)) : Store := ws.foldl (fun st w => put st w.1 w.2) (fun _ => none)

/-- The store the browser sees: what the answered slots write. -/
def storeOf (l : Leader) : Store := build (l.log.take l.answered)

/-- The leader's invariant: the answered slots are slots of the log, and each has two durable
acceptances. -/
def Quorum (l : Leader) : Prop := l.answered ≤ l.log.length ∧ ∀ i < l.answered, 2 ≤ l.acks i

theorem build_snoc (ws : List (Key × Val)) (w : Key × Val) :
    build (ws ++ [w]) = put (build ws) w.1 w.2 := by
  simp [build, List.foldl_append]

/-- The refinement mapping: the leader's write handler is a key-value store. -/
def writeIsStore : Mapping leader store where
  abs := storeOf
  inv := Quorum
  initInv l h := by
    obtain ⟨hl, _, ha⟩ := h
    exact ⟨by simp [ha], fun i hi => by simp [ha] at hi⟩
  stepInv l l' hq h := by
    obtain ⟨hle, hacks⟩ := hq
    cases h with
    | propose k v =>
      refine ⟨by simp; omega, fun i hi => ?_⟩
      simp only at hi
      have : i ≠ l.log.length := by omega
      simp [this, hacks i hi]
    | accept i _ _ =>
      refine ⟨hle, fun j hj => ?_⟩
      simp only at hj
      by_cases e : j = i
      · subst e; simp; have := hacks j hj; omega
      · simp [e, hacks j hj]
    | answer hlt h2 =>
      refine ⟨by simp; omega, fun i hi => ?_⟩
      by_cases e : i = l.answered
      · subst e; exact h2
      · exact hacks i (by simp at hi; omega)
  initMaps l h := by
    obtain ⟨hl, _, ha⟩ := h
    simp [store, storeOf, hl, ha, build]
  stepMaps l l' hq h := by
    obtain ⟨hle, _⟩ := hq
    cases h with
    | propose k v =>
      right
      simp [storeOf, List.take_append_of_le_length hle]
    | accept i _ _ => right; rfl
    | answer hlt _ =>
      left
      refine ⟨(l.log[l.answered]'hlt).1, (l.log[l.answered]'hlt).2, ?_⟩
      simp only [storeOf]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      exact build_snoc _ _

/-- Every behavior of the leader, read as the store it answers, is a behavior of a key-value store. -/
theorem write_refines_store {b : Nat → Leader} (hb : leader.Behavior b) :
    store.Behavior (storeOf ∘ b) :=
  writeIsStore.refines hb

/-- In every state the leader reaches, every answered slot is held durably by two replicas. -/
theorem answered_is_durable {l : Leader} (h : leader.Reachable l) :
    ∀ i < l.answered, 2 ≤ l.acks i :=
  (writeIsStore.inv_of_reachable h).2

/-! ## A leader that answers early

The same steps, but answering does not wait for two acceptances. It still writes the same store,
so the store alone cannot tell; the quorum invariant can: proposing one write and answering it
reaches a state whose answered slot has no acceptance. -/

/-- The early leader's steps: `answer` without the quorum guard. -/
inductive EarlyStep : Leader → Leader → Prop
  | step (l l' : Leader) : Step l l' → EarlyStep l l'
  | answer (l : Leader) : l.answered < l.log.length → EarlyStep l { l with answered := l.answered + 1 }

/-- The early leader as a state machine. -/
def early : Spec Leader := { leader with next := EarlyStep }

theorem early_breaks_quorum : ∃ l, early.Reachable l ∧ ¬ Quorum l := by
  let l0 : Leader := { log := [], acks := fun _ => 0, answered := 0 }
  have r0 : early.Reachable l0 := .init ⟨rfl, rfl, rfl⟩
  have r1 := Spec.Reachable.step r0 (EarlyStep.step _ _ (Step.propose l0 "k" "v"))
  have r2 := Spec.Reachable.step r1 (EarlyStep.answer _ (by simp [l0]))
  refine ⟨_, r2, fun ⟨_, h⟩ => ?_⟩
  have := h 0 (by simp [l0])
  simp [l0] at this

end PaxosKV.WriteRefines
