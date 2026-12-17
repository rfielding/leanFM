import TlaExamples.SpanningTree

/-! # Spanning tree: `TypeOK` for every graph and every number of nodes

`SpanTree.cfg` checks `TypeOK` on one graph of 5 nodes; `SpanTreeTest4Nodes.cfg` on every graph of 4
nodes at once (the edges a variable whose initial value is any graph). Here `TypeOK` holds for every
number of nodes `k`, every distance bound, and every graph whose edges are pairs `a < b < k`
(`spec`), and for every `k` with every graph as an initial state (`testSpec`).

`TypeOK` is inductive as it stands: `Next` sets one node's mother to one of its neighbours `m`,
drawn from `0 .. k-1`, and its distance, and leaves the lengths and the edges alone. The one lemma
needed is that every graph `allGraphs` lists is made of the pairs it starts from (a subset of a list
built by `foldr` contains only its elements). Both specs share the step, so one step lemma serves
both theorems. Liveness and Safety are temporal PROPERTIES and not stated here. -/

namespace TlaExamples.Proofs.SpanningTree
open LeanFM.Inductive TlaExamples.SpanningTree

/-- `TypeOK`. -/
structure Inv (k : Nat) (s : St) : Prop where
  mom : s.mom.length = k
  dist : s.dist.length = k
  moms : ∀ m ∈ s.mom, m < k
  edges : ∀ e ∈ s.edges, e.1 < e.2 ∧ e.2 < k

theorem inv_initial (k maxCard : Nat) (es : List (Nat × Nat)) (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < k) :
    Inv k (initial k maxCard es) :=
  ⟨by simp [initial], by simp [initial], fun m hm => by simpa [initial] using hm, h⟩

/-- `Next` keeps `TypeOK`. -/
theorem inv_next (k : Nat) (s : St) (h : Inv k s) : ∀ t ∈ next k s, Inv k t := by
  intro t ht
  simp only [next, List.mem_flatMap, List.mem_range] at ht
  obtain ⟨n, -, m, hm, ht⟩ := ht
  split at ht
  · split at ht
    · simp only [List.mem_map] at ht
      obtain ⟨d, -, rfl⟩ := ht
      refine ⟨by simp [h.mom], by simp [h.dist], fun x hx => ?_, h.edges⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact h.moms x hx
      · exact hm
    · simp at ht
  · simp at ht

/-- Every graph `foldr` builds from a list of edges is made of those edges. -/
theorem mem_foldr_subsets : ∀ (L : List (Nat × Nat)), ∀ g ∈ L.foldr (fun e acc => acc.flatMap fun g => [g, e :: g]) [[]],
    ∀ e ∈ g, e ∈ L
  | [], g, hg, e, he => by simp at hg; subst hg; simp at he
  | x :: L, g, hg, e, he => by
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨g', hg', h | h⟩ := hg <;> subst g
    · exact List.mem_cons_of_mem _ (mem_foldr_subsets L g' hg' e he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_foldr_subsets L g' hg' e he)

theorem allGraphs_edges (k : Nat) : ∀ g ∈ allGraphs k, ∀ e ∈ g, e.1 < e.2 ∧ e.2 < k := by
  intro g hg e he
  have := mem_foldr_subsets _ g hg e he
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'] at this
  obtain ⟨a, ha, b, ⟨i, hi, rfl⟩, rfl⟩ := this
  simp; omega

/-- `TypeOK` of `SpanTree.cfg` (there 5 nodes, `MaxCardinality = 6` and one graph) in every reachable
state of `spec k maxCard es`, for every `k`, every `maxCard` and every graph `es` on `0 .. k-1`. -/
theorem SpanTree_invariants (k maxCard : Nat) (es : List (Nat × Nat)) (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < k) :
    ∀ s, (spec k maxCard es).toSpec.Reachable s → ∀ p ∈ invariants k, p.2 s = true := by
  intro s hs
  have h := invariant (spec k maxCard es) (Inv k)
    (fun s hs => by simp only [spec, List.mem_singleton] at hs; subst hs; exact inv_initial k maxCard es hes)
    (fun a ha s h t ht => by
      simp only [spec, List.mem_singleton] at ha; subst ha; exact inv_next k s h t ht) s hs
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.mom, h.dist⟩, h.moms⟩, fun e he => by simpa using h.edges e he⟩

/-- `TypeOK` of `SpanTreeTest4Nodes.cfg` (there `k = 4`, `MaxCardinality = 5`) in every reachable
state of `testSpec k maxCard`, every graph on the nodes an initial state, for every `k` and `maxCard`. -/
theorem SpanTreeTest_invariants (k maxCard : Nat) :
    ∀ s, (testSpec k maxCard).toSpec.Reachable s → ∀ p ∈ invariants k, p.2 s = true := by
  intro s hs
  have h := invariant (testSpec k maxCard) (Inv k)
    (fun s hs => by
      simp only [testSpec, List.mem_map] at hs
      obtain ⟨g, hg, rfl⟩ := hs
      exact inv_initial k maxCard g (allGraphs_edges k g hg))
    (fun a ha s h t ht => by
      simp only [testSpec, List.mem_singleton] at ha; subst ha; exact inv_next k s h t ht) s hs
  simp only [invariants, List.mem_cons, List.not_mem_nil, or_false, forall_eq, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.mom, h.dist⟩, h.moms⟩, fun e he => by simpa using h.edges e he⟩

/-- info: 'TlaExamples.Proofs.SpanningTree.SpanTree_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpanTree_invariants
/-- info: 'TlaExamples.Proofs.SpanningTree.SpanTreeTest_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SpanTreeTest_invariants

end TlaExamples.Proofs.SpanningTree
