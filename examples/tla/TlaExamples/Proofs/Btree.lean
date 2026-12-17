import TlaExamples.Btree

/-! # btree: the key-value store's TypeOK, proved

What is proved: kvstore.cfg's TypeOK in every reachable state of `Btree.Kv.spec` (three keys, three
values, the config's constants): the arguments are NIL, a key, or a key and a value; every dictionary
entry is a value or MISSING; the return code is in range (`kvstore_invariants`).

The strengthening (`KvInv`): an insert or update request carries a value, so the value the response
writes into the dictionary is one of the three. TypeOK alone does not say what `args[1]` is.

Not proved here: MCbtree.cfg (TypeOk, InnersMustHaveLast, LeavesCantHaveLast, KeyOrderPreserved,
KeysInLeavesAreUnique, FreeNodesRemain over the B-tree's split protocol, 374727 states): the
invariants need the tree's shape (every key in exactly one leaf, the ordering of each inner node's
children) carried through splits, which was not attempted. -/

namespace TlaExamples.Proofs.Btree
open LeanFM.Inductive TlaExamples.Btree

/-! ## kvstore -/

/-- The strengthening: an insert or update request carries a value. -/
def KvInv (s : Kv.St) : Prop :=
  (∀ x ∈ s.dict, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = Kv.missing) ∧ s.ret ≤ Kv.missing ∧
  (s.args = [] ∨ (∃ k, s.args = [k]) ∨ ∃ k v, s.args = [k, v] ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∧
  (s.op = "insert" ∨ s.op = "update" → ∃ k v, s.args = [k, v] ∧ (v = 1 ∨ v = 2 ∨ v = 3))

theorem mem_set_of {α : Type} {P : α → Prop} {l : List α} {i : Nat} {a : α} (hl : ∀ x ∈ l, P x) (ha : P a) :
    ∀ x ∈ l.set i a, P x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hl x hx
  · exact ha

/-- An entry read by index is an entry of the list, or the default when the index is past the end. -/
theorem getElem!_mem_or {α : Type} [Inhabited α] (l : List α) (i : Nat) : l[i]! ∈ l ∨ l[i]! = default := by
  by_cases h : i < l.length
  · left; simp [h]
  · right; simp [h]

theorem kvInv_reachable : ∀ s, Kv.spec.toSpec.Reachable s → KvInv s := by
  apply invariant
  · simp [Kv.spec, KvInv, Kv.missing, Kv.nil]
  · simp only [Kv.spec, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Req
      rintro s ⟨hd, hr, ha, hop⟩ t ht
      by_cases hw : s.working = true
      · simp [Kv.req, hw] at ht
      · simp only [Kv.keys, Kv.vals, Kv.req, hw, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        obtain ⟨k, -, (rfl | rfl) | ⟨v, hv, rfl | rfl⟩⟩ := ht <;>
          refine ⟨hd, by simp [Kv.nil, Kv.missing], ?_, ?_⟩ <;> simp <;>
          exact ⟨k, v, ⟨rfl, rfl⟩, by omega⟩
    · -- GetResp
      rintro s ⟨hd, hr, ha, hop⟩ t ht
      split at ht
      · simp only [List.mem_singleton] at ht; subst ht
        refine ⟨hd, ?_, ha, hop⟩
        rcases getElem!_mem_or s.dict s.args[0]! with h | h
        · rcases hd _ h with h' | h' | h' | h' <;> simp only [Kv.missing] at h' ⊢ <;> omega
        · rw [h]; simp [Kv.missing]
      · simp at ht
    all_goals
      rintro s ⟨hd, hr, ha, hop⟩ t ht
      split at ht
      case isFalse => simp at ht
      simp only [List.mem_singleton] at ht; subst ht
    · -- InsertResp
      rename_i hg
      obtain ⟨k, v, hkv, hv⟩ := hop (Or.inl hg.1)
      refine ⟨?_, by split <;> simp [Kv.ok, Kv.err, Kv.missing], ha, hop⟩
      split
      · exact mem_set_of hd (by simp [hkv]; omega)
      · exact hd
    · -- UpdateResp
      rename_i hg
      obtain ⟨k, v, hkv, hv⟩ := hop (Or.inr hg)
      refine ⟨?_, by split <;> simp [Kv.ok, Kv.err, Kv.missing], ha, hop⟩
      split
      · exact mem_set_of hd (by simp [hkv]; omega)
      · exact hd
    · -- DeleteResp
      exact ⟨mem_set_of hd (by simp), by simp [Kv.ok, Kv.missing], ha, hop⟩

/-- kvstore.cfg: TypeOK in every reachable state. -/
theorem kvstore_invariants : ∀ s, Kv.spec.toSpec.Reachable s → Kv.typeOK s = true := by
  intro s hs
  obtain ⟨hd, hr, ha, -⟩ := kvInv_reachable s hs
  simp only [Kv.typeOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, fun x hx => ?_⟩, hr⟩
  · rcases ha with h | ⟨k, h⟩ | ⟨k, v, h, -⟩ <;> simp [h]
  · rcases hd x hx with rfl | rfl | rfl | rfl <;> simp [Kv.missing]

/-- info: 'TlaExamples.Proofs.Btree.kvstore_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kvstore_invariants

end TlaExamples.Proofs.Btree
