import TlaExamples.NanoBlockchain

/-! # NanoBlockchain: the type invariant proved for any number of hashes

MCNanoSmall.cfg and MCNanoMedium.cfg (3 and 4 hashes, 3003 and 530587 states) check
`TypeInvariant` and `SafetyInvariant`. `TypeInvariant` (the hash function and every node's ledger
have one entry per hash, and the last hash is a hash) is proved here for every reachable state of
`spec hashes`, for every number of hashes.

It needs no strengthening beyond its own parts, and one fact about `CalculateHash`: a step is
taken only while some hash is undefined, and then `hashOf` answers an index of the hash function
(the one already holding the block, or the first undefined one), so writing there keeps every
length and the last hash in range.

`SafetyInvariant` (every block in a ledger is signed by its account's key) is not proved: it reads
`publicKeyOf`, a bounded loop that follows a block's chain of predecessors back to its account, and
its inductive argument needs the chains to be well founded and unchanged by a new block (the
ledger's shape), which is the model's real content. -/

namespace TlaExamples.Proofs.NanoBlockchain
open LeanFM.Inductive TlaExamples.NanoBlockchain

theorem hashOf_lt (s : St) (b : Block) (h : s.hashFunction.any (·.isNone) = true) :
    hashOf s b < s.hashFunction.length := by
  unfold hashOf
  split
  · rename_i i hi
    exact (List.findIdx?_eq_some_iff_getElem.1 hi).1
  · have : (s.hashFunction.findIdx? (·.isNone)).isSome = true := by rw [List.findIdx?_isSome]; exact h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 this
    rw [hj]
    exact (List.findIdx?_eq_some_iff_getElem.1 hj).1

/-- The type invariant, as a proposition. -/
structure Inv (H : Nat) (s : St) : Prop where
  hf : s.hashFunction.length = H
  ledger : ∀ l ∈ s.ledger, l.length = H
  last : ∀ h, s.lastHash = some h → h < H

theorem create_inv (H : Nat) (s : St) (hs : Inv H s) (hany : s.hashFunction.any (·.isNone) = true)
    (prv : Nat) (b : Block) : Inv H (create s prv b) := by
  have := hashOf_lt s b hany
  refine ⟨by simp [create, hs.hf], hs.ledger, ?_⟩
  simp only [create, Option.some.injEq]
  rintro _ rfl; rw [← hs.hf]; exact this

theorem createBlock_inv (H : Nat) (s : St) (hs : Inv H s) (hany : s.hashFunction.any (·.isNone) = true)
    (node : Nat) : ∀ t ∈ createBlock s node, Inv H t := by
  intro t ht
  simp only [createBlock, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq] at ht
  rcases ht with ((h | h) | h) | h
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact create_inv H s hs hany _ _
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; exact create_inv H s hs hany _ _
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact create_inv H s hs hany _ _
  · obtain ⟨_, _, _, _, _, rfl⟩ := h; exact create_inv H s hs hany _ _

theorem processBlock_inv (H : Nat) (s : St) (hs : Inv H s) (hany : s.hashFunction.any (·.isNone) = true)
    (node : Nat) : ∀ t ∈ processBlock s node, Inv H t := by
  intro t ht
  simp only [processBlock, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at ht
  obtain ⟨sb, _, _, rfl⟩ := ht
  have hlt := hashOf_lt s sb.block hany
  refine ⟨by simp [hs.hf], ?_, ?_⟩
  · intro l hl
    by_cases hn : node < s.ledger.length
    · rcases List.mem_or_eq_of_mem_set hl with hl | rfl
      · exact hs.ledger l hl
      · simp only [List.length_set]
        exact hs.ledger _ (by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn])
    · have hle : s.ledger.length ≤ node := by omega
      rw [List.set_eq_of_length_le hle] at hl
      exact hs.ledger l hl
  · simp only [Option.some.injEq]
    rintro _ rfl; rw [← hs.hf]; exact hlt

theorem inv_reachable (H : Nat) : ∀ s, (spec H).toSpec.Reachable s → Inv H s := by
  apply invariant
  · intro s hs
    simp only [spec, List.mem_singleton] at hs; subst hs
    refine ⟨by simp, ?_, by simp⟩
    intro l hl
    simp only [nodeList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp
  · intro a ha s hs t ht
    simp only [spec, List.mem_singleton] at ha; subst ha
    simp only at ht
    split at ht
    · rename_i hany
      simp only [List.mem_append, List.mem_flatMap] at ht
      rcases ht with ((⟨prv, _, h⟩ | ⟨node, _, h⟩) | ⟨node, _, h⟩)
      · simp only [createGenesis] at h
        split at h
        · simp at h
        · simp only [List.mem_singleton] at h; subst h
          have hlt := hashOf_lt s (Block.genesis (keyPair prv) genesisBalance) hany
          refine ⟨by simp [hs.hf], ?_, ?_⟩
          · intro l hl
            simp only [List.mem_map] at hl
            obtain ⟨l', hl', rfl⟩ := hl
            simp [hs.ledger l' hl']
          · simp only [Option.some.injEq]; rintro _ rfl; rw [← hs.hf]; exact hlt
      · exact createBlock_inv H s hs hany node t h
      · exact processBlock_inv H s hs hany node t h
    · simp only [List.mem_singleton] at ht; subst ht; exact hs

/-- MCNanoSmall.cfg and MCNanoMedium.cfg, one of their two invariants, for every number of hashes:
`TypeInvariant` in every reachable state. -/
theorem MCNano_TypeInvariant (H : Nat) : ∀ s, (spec H).toSpec.Reachable s → typeInvariant H s = true := by
  intro s h
  have hs := inv_reachable H s h
  simp only [typeInvariant, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hs.hf, hs.ledger⟩, ?_⟩
  cases hl : s.lastHash with
  | none => rfl
  | some x => simpa using hs.last x hl

/-- info: 'TlaExamples.Proofs.NanoBlockchain.MCNano_TypeInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MCNano_TypeInvariant

end TlaExamples.Proofs.NanoBlockchain
