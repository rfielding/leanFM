import TlaExamples.SlushProtocol
import LeanFM.InductiveTactic

/-! # Slush: every pick is a colour and every message well formed, for any iterations, sample and threshold

SlushSmall.cfg (1 iteration, sample size 2, threshold 2; 274,678 states) checks `TypeInvariant`:
each node's pick is Red, Blue or none, and each message is a query, a reply or a termination. It is
proved here for every number of iterations, sample size and threshold, so it covers SlushMedium.cfg
(4 iterations, sample 1, threshold 1; over 5.8 million states, too many for the search) as well.
SlushLarge.cfg has four hosts, which the transliteration (three hosts, fixed) does not express.

`TypeInvariant` is inductive with one small strengthening: a message number below 54 (the coding
`query`, `reply`, `term` uses puts each kind below it), which is linear arithmetic where `m / 18 ≤ 2`
is not. The pick a reply carries is the node's own or the query's colour, both colours; a query
carries the loop's pick, also bounded; a sample is drawn among the hosts, so a query's addressee is a
host (`mem_subsetsOfSize`). Messages are otherwise only removed (`erase`, `filter`). The proof is by
hand with `LeanFM.Inductive.invariant`: one `simp` turns each action's lists into a disjunction over
the three hosts, and one tactic block closes every case. -/

namespace TlaExamples.Proofs.SlushProtocol
open LeanFM.Inductive TlaExamples.SlushProtocol

/-- What `add` puts in the message set. -/
theorem mem_add {x : Nat} {ms l : List Nat} : x ∈ add ms l ↔ x ∈ l ∨ (x ∈ ms ∧ x ∉ l) := by
  simp [add, List.mem_mergeSort]

/-- A sample set is drawn from the hosts it is chosen among. -/
theorem mem_subsetsOfSize : ∀ (l : List Nat) (k : Nat) (ss : List Nat), ss ∈ subsetsOfSize l k → ∀ x ∈ ss, x ∈ l := by
  intro l
  induction l with
  | nil => intro k ss h; cases k <;> simp_all [subsetsOfSize]
  | cons y ys ih =>
    intro k ss h x hx
    cases k with
    | zero => simp [subsetsOfSize] at h; subst h; simp at hx
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
      rcases h with ⟨ss', h', rfl⟩ | h
      · simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ih k ss' h' x hx)
      · exact List.mem_cons_of_mem _ (ih (k + 1) ss h x hx)

/-- Reading a colour of a list of colours (0 past its end). -/
theorem get_le (l : List Nat) (h : ∀ x ∈ l, x ≤ 2) (i : Nat) : l[i]! ≤ 2 := by
  rw [List.getElem!_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

/-- Setting a colour keeps every entry a colour. -/
theorem all_set {l : List Nat} (h : ∀ x ∈ l, x ≤ 2) (i v : Nat) (hv : v ≤ 2) : ∀ x ∈ l.set i v, x ≤ 2 := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

/-- The invariant: every pick is a colour or `noColor`, and every message is below 54 (each of
the three kinds is coded below it, so its type, `m / 18`, is at most 2). -/
def SInv (s : St) : Prop := (∀ x ∈ s.pick, x ≤ 2) ∧ (∀ m ∈ s.message, m < 54)

/-- Membership of a guarded list, the four shapes the actions use. -/
theorem mem_ite {α} {c : Prop} [Decidable c] {x : α} {l : List α} : x ∈ (if c then l else []) ↔ c ∧ x ∈ l := by
  split <;> simp_all
theorem mem_ite' {α} {c : Prop} [Decidable c] {x : α} {l : List α} : x ∈ (if c then [] else l) ↔ ¬c ∧ x ∈ l := by
  split <;> simp_all
theorem ite_some {α} {c : Prop} [Decidable c] {x y : α} : (if c then some x else none) = some y ↔ c ∧ x = y := by
  split <;> simp_all
theorem ite_none {α} {c : Prop} [Decidable c] {x y : α} : (if c then none else some x) = some y ↔ ¬c ∧ x = y := by
  split <;> simp_all

/-- Each action keeps `SInv`: after the actions' lists are flattened into one disjunction per host,
one tactic block closes all eleven actions. -/
theorem step (p : Params) : ∀ a ∈ (spec p).actions, ∀ s, SInv s → ∀ t ∈ a.2 s, SInv t := by
  intro a ha s ⟨hp, hm⟩ t ht
  simp only [spec, actions, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [hosts, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, mem_ite, mem_ite', ite_some, ite_none, exists_eq_or_imp, exists_eq_left] at ht
  all_goals
    houdini_destruct
    all_goals subst_vars
  all_goals (try simp only [SInv]); refine ⟨fun x hx => ?_, fun m hm' => ?_⟩
  -- pick: unchanged, or one entry set to a colour
  all_goals try (first | exact hp x hx | (
      have hc : ∀ m, mColor m ≤ 2 := fun m => by unfold mColor; omega
      repeat' (split at hx)
      all_goals first
        | exact hp x hx
        | (rcases List.mem_or_eq_of_mem_set hx with hx | rfl
           · exact hp x hx
           · first | omega | exact hc _ | exact get_le _ hp _ | (split <;> first | exact hc _ | exact get_le _ hp _))))
  -- message: unchanged, a removal, or one message added
  all_goals try (first | exact hm m hm' | (
      simp only [mem_add, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm'
      first
        | exact hm m (List.mem_of_mem_erase hm'.1)
        | exact hm m hm'.1
        | (rcases hm' with hm' | ⟨hm', _⟩
           · first | exact hm m hm' | exact hm m (List.mem_of_mem_erase hm')
           · first
             | (subst hm'; unfold reply mA; split <;> (try have := get_le _ hp 0) <;> (try have := get_le _ hp 1) <;>
                 (try have := get_le _ hp 2) <;> unfold mColor at * <;> omega)
             | (subst hm'; unfold term; omega)
             | (obtain ⟨q, hq, rfl⟩ := hm'
                have hq' := mem_subsetsOfSize _ _ _ ‹_› q hq
                simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hq'
                unfold query; have := get_le _ hp 0; have := get_le _ hp 1; have := get_le _ hp 2; omega))))

/-- `TypeInvariant`, for every number of iterations, sample size and threshold
(SlushSmall.cfg has 1, 2 and 2; the three hosts are fixed by the transliteration). -/
theorem invariants_hold (p : Params) : ∀ s, (spec p).toSpec.Reachable s → typeInvariant s = true := by
  intro s hs
  have ⟨hp, hm⟩ := LeanFM.Inductive.invariant (spec p) SInv (by
    intro s hs; simp only [spec, List.mem_singleton] at hs; subst hs
    refine ⟨?_, by simp⟩; simp [noColor]) (step p) s hs
  simp only [typeInvariant, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun x h => hp x h, fun m h => by have := hm m h; unfold mType; omega⟩

/-- SlushMedium.cfg (no search covers it): `TypeInvariant`. -/
theorem SlushMedium_invariants : ∀ s, (spec ⟨4, 1, 1⟩).toSpec.Reachable s → typeInvariant s = true :=
  invariants_hold _

/-- SlushSmall.cfg: `TypeInvariant`. -/
theorem SlushSmall_invariants : ∀ s, (spec ⟨1, 2, 2⟩).toSpec.Reachable s → typeInvariant s = true :=
  invariants_hold _

/-- info: 'TlaExamples.Proofs.SlushProtocol.invariants_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms invariants_hold

end TlaExamples.Proofs.SlushProtocol
