import TlaExamples.FiniteMonotonic
import LeanFM.InductiveTactic

/-! # Finite monotonic: invariants with no bound on the counters or the logs

TLC can check these unbounded specifications only with a `CONSTRAINT` (`MCCRDT.cfg`: each count at
most 3; `MCReplicatedLog.cfg`: logs shorter than 5) or a `VIEW` (`MCDistributedReplicatedLog.cfg`).
The proofs need neither: each invariant holds in every reachable state with counts and logs of any
size (the nodes stay the three the models fix).

* CRDT `Safety` (each node's own count is the largest anyone has of it) is inductive as it stands:
  an increment raises only the node's own count, gossip takes a maximum, which cannot pass the
  owner's count since neither argument does, and the reduction subtracts the same amount from
  every count, which keeps every order (`cinv_sub`). The state is written out as nine numbers, so
  each action is one `simp` and one `omega`.
* ReplicatedLog `Safety` (no node has executed past the log) is inductive as it stands; the
  reduction drops the prefix all have executed and subtracts its length from each.
* DistributedReplicatedLog `BoundedLag` (no two logs more than `Lag = 3` apart) is inductive as it
  stands: a copy moves a log towards a longer one, and an extension is bounded by the lag left. -/

namespace TlaExamples.Proofs.FiniteMonotonic
open LeanFM.Inductive TlaExamples.FiniteMonotonic

/-! ### CRDT -/

/-- The counters as three rows of three, each node's own entry the largest in its column. -/
def CInv (c : Counter) : Prop :=
  ∃ a00 a01 a02 a10 a11 a12 a20 a21 a22 : Nat,
    c = [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]] ∧
    a10 ≤ a00 ∧ a20 ≤ a00 ∧ a01 ≤ a11 ∧ a21 ≤ a11 ∧ a02 ≤ a22 ∧ a12 ≤ a22

theorem cinv_increment (c : Counter) (h : CInv c) : ∀ n ∈ nodes, CInv (increment c n) := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, rfl, h⟩ := h
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl) <;> simp only [CInv] <;> simp [increment] <;>
    exact ⟨_, _, _, _, _, _, _, _, _, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, by omega⟩

theorem cinv_gossip (c : Counter) (h : CInv c) : ∀ n ∈ nodes, ∀ o ∈ nodes, CInv (gossip c n o) := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, rfl, h⟩ := h
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl) o (rfl | rfl | rfl) <;> simp only [CInv] <;> simp [gossip, nodes] <;>
    exact ⟨_, _, _, _, _, _, _, _, _, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, by omega⟩

/-- Subtracting the same amount from every counter keeps each column's order. -/
theorem cinv_sub (c : Counter) (h : CInv c) (m : Nat) : CInv (c.map (·.map (· - m))) := by
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, rfl, h⟩ := h
  simp only [CInv]; simp
  exact ⟨_, _, _, _, _, _, _, _, _, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, by omega⟩

theorem cinv_reduce (c : Counter) (h : CInv c) : CInv (reduceC c) := cinv_sub c h _

theorem cinv_step : ∀ a ∈ crdt.actions, ∀ c, CInv c → ∀ d ∈ a.2 c, CInv d := by
  simp only [crdt, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl) c h d hd <;>
    simp only [List.mem_map, List.mem_flatMap] at hd
  · obtain ⟨n, hn, rfl⟩ := hd; exact cinv_increment c h n hn
  · obtain ⟨n, hn, o, ho, rfl⟩ := hd; exact cinv_gossip c h n hn o ho
  · obtain ⟨n, hn, rfl⟩ := hd; exact cinv_reduce _ (cinv_increment c h n hn)
  · obtain ⟨n, hn, o, ho, rfl⟩ := hd; exact cinv_reduce _ (cinv_gossip c h n hn o ho)

/-- `TypeOK` and `Safety` of `MCCRDT.cfg` (three nodes, as the model fixes them) in every reachable
state of `crdt`, its `CONSTRAINT` (each count at most 3) left out, so for counts of any size. -/
theorem MCCRDT_invariants : ∀ c, crdt.toSpec.Reachable c →
    (c.length == 3 && c.all (·.length == 3)) = true ∧ crdtSafety c = true := by
  intro c hc
  obtain ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22, rfl, h⟩ := invariant crdt CInv
    (fun c hc => by
      simp only [crdt, nodes, List.mem_singleton] at hc; subst hc
      exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, by omega⟩) cinv_step c hc
  simp [crdtSafety, nodes]; omega

/-! ### ReplicatedLog -/

/-- `TypeOK` and `Safety`, inductive as they stand: every entry a transaction, no node past the log. -/
structure LInv (s : Log) : Prop where
  entries : ∀ x ∈ s.log, x ∈ txs
  executed : ∀ e ∈ s.executed, e ≤ s.log.length

theorem linv_reduce (s : Log) (h : LInv s) : LInv (reduceL s) := by
  obtain ⟨he, hx⟩ := h
  refine ⟨fun x hx' => he x (List.mem_of_mem_drop hx'), fun e he' => ?_⟩
  simp only [reduceL, List.mem_map] at he'
  obtain ⟨e', he'', rfl⟩ := he'
  have := hx e' he''
  simp [reduceL]; omega

theorem linv_write (s : Log) (h : LInv s) (n tx : Nat) (htx : tx ∈ txs) : ∀ t ∈ writeTx s n tx, LInv t := by
  obtain ⟨he, hx⟩ := h
  intro t ht
  simp only [writeTx] at ht
  split at ht
  · rename_i heq
    simp only [List.mem_singleton] at ht; subst ht
    refine ⟨fun x hx' => ?_, fun e he' => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with h' | rfl
      · exact he x h'
      · exact htx
    · rcases mem_or_eq_of_mem_set he' with h' | rfl
      · have := hx e h'; simp; omega
      · simp at heq ⊢; omega
  · simp at ht
where mem_or_eq_of_mem_set {l : List Nat} {i v x : Nat} (h : x ∈ l.set i v) : x ∈ l ∨ x = v :=
  List.mem_or_eq_of_mem_set h

theorem linv_execute (s : Log) (h : LInv s) (n : Nat) : ∀ t ∈ executeTx s n, LInv t := by
  obtain ⟨he, hx⟩ := h
  intro t ht
  simp only [executeTx] at ht
  split at ht
  · simp only [List.mem_singleton] at ht; subst ht
    refine ⟨he, fun e he' => ?_⟩
    rcases List.mem_or_eq_of_mem_set he' with h' | rfl
    · exact hx e h'
    · rename_i hlt; simp at hlt ⊢; omega
  · simp at ht

theorem linv_step : ∀ a ∈ replicatedLog.actions, ∀ s, LInv s → ∀ t ∈ a.2 s, LInv t := by
  simp only [replicatedLog, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl | rfl) s h t ht <;> simp only [List.mem_flatMap, List.mem_map] at ht
  · obtain ⟨n, -, ht⟩ := ht; exact linv_execute s h n t ht
  · obtain ⟨n, -, u, hu, rfl⟩ := ht; exact linv_reduce u (linv_execute s h n u hu)
  · obtain ⟨n, -, tx, htx, ht⟩ := ht; exact linv_write s h n tx htx t ht
  · obtain ⟨n, -, tx, htx, u, hu, rfl⟩ := ht; exact linv_reduce u (linv_write s h n tx htx u hu)

/-- `TypeOK` and `Safety` of `MCReplicatedLog.cfg` (three nodes, two transactions) in every reachable
state of `replicatedLog`, its `CONSTRAINT` (logs shorter than 5) left out, so for logs of any length. -/
theorem MCReplicatedLog_invariants : ∀ s, replicatedLog.toSpec.Reachable s →
    s.log.all txs.contains = true ∧ s.executed.all (· ≤ s.log.length) = true := by
  intro s hs
  obtain ⟨he, hx⟩ := invariant replicatedLog LInv
    (fun s hs => by
      simp only [replicatedLog, List.mem_singleton] at hs; subst hs
      exact ⟨by simp, by simp [nodes]⟩) linv_step s hs
  simp only [List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  exact ⟨fun x hx' => by simpa using he x hx', hx⟩

/-! ### DistributedReplicatedLog -/

/-- Three logs (of the one value, so lengths), no two more than `lag` apart. -/
def DInv (c : Logs) : Prop :=
  ∃ x y z : Nat, c = [x, y, z] ∧ x - y ≤ 3 ∧ y - x ≤ 3 ∧ x - z ≤ 3 ∧ z - x ≤ 3 ∧ y - z ≤ 3 ∧ z - y ≤ 3

theorem dinv_copy (c : Logs) (h : DInv c) : ∀ i ∈ nodes, ∀ d ∈ copy c i, DInv d := by
  obtain ⟨x, y, z, rfl, h⟩ := h
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl) d hd <;>
    simp [copy, nodes, List.mem_eraseDups, List.mem_filter, List.mem_map, List.mem_range] at hd <;>
    houdini_destruct <;> simp only [DInv] <;> simp <;>
    exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by omega⟩

theorem dinv_extend (c : Logs) (h : DInv c) : ∀ i ∈ nodes, ∀ d ∈ extend c i, DInv d := by
  obtain ⟨x, y, z, rfl, h⟩ := h
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl) d hd <;>
    simp [extend, nodes, lag, List.mem_map, List.mem_range] at hd <;>
    houdini_destruct <;> simp only [DInv] <;> simp <;>
    exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by omega⟩

/-- `TypeOK` and `BoundedLag` of `MCDistributedReplicatedLog.cfg` (three servers, `Lag = 3`) in every
reachable state of `distributedLog`. (TLC finds this config's temporal `InSync` broken; its
invariants hold.) -/
theorem MCDistributedReplicatedLog_invariants : ∀ c, distributedLog.toSpec.Reachable c →
    (c.length == 3) = true ∧ (nodes.all fun i => nodes.all fun j => c[i]! - c[j]! ≤ lag) = true := by
  intro c hc
  obtain ⟨x, y, z, rfl, h⟩ := invariant distributedLog DInv
    (fun c hc => by
      simp only [distributedLog, List.mem_singleton] at hc; subst hc
      exact ⟨0, 0, 0, rfl, by omega⟩)
    (fun a ha c h d hd => by
      simp only [distributedLog, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp only [List.mem_flatMap] at hd <;> obtain ⟨i, hi, hd⟩ := hd
      · exact dinv_copy c h i hi d hd
      · exact dinv_extend c h i hi d hd) c hc
  simp [nodes, lag]; omega

/-- info: 'TlaExamples.Proofs.FiniteMonotonic.MCCRDT_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCCRDT_invariants
/-- info: 'TlaExamples.Proofs.FiniteMonotonic.MCReplicatedLog_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MCReplicatedLog_invariants
/--
info: 'TlaExamples.Proofs.FiniteMonotonic.MCDistributedReplicatedLog_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms MCDistributedReplicatedLog_invariants

end TlaExamples.Proofs.FiniteMonotonic
