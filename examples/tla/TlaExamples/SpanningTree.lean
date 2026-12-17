import TlaExamples.Model

/-! Transliterated from specifications/SpanningTree of github.com/tlaplus/Examples (MIT licence):
SpanTree.tla (the edges a constant) and SpanTreeTest.tla (the edges a variable, every graph on
the nodes as an initial state). Nodes n1 … nk are 0 … k-1, n1 the root; an edge is a pair (a, b)
with a < b, and a set of edges a sorted list. -/

namespace TlaExamples.SpanningTree
open LeanFM.Inductive

structure St where
  mom : List Nat
  dist : List Nat
  edges : List (Nat × Nat)

def isEdge (es : List (Nat × Nat)) (a b : Nat) : Bool := es.contains (min a b, max a b)

/-- Next: some node n with a neighbour m closer to the root takes m as its mother at any distance
between `dist[m] + 1` and `dist[n] - 1`. -/
def next (k : Nat) (s : St) : List St :=
  (List.range k).flatMap fun n => (List.range k).flatMap fun m =>
    if isEdge s.edges m n then
      let dm := s.dist.getD m 0
      let dn := s.dist.getD n 0
      if dm < 1 + dn then
        (List.range' (dm + 1) (dn - 1 - dm)).map fun d => { s with dist := s.dist.set n d, mom := s.mom.set n m }
      else []
    else []

def initial (k maxCard : Nat) (edges : List (Nat × Nat)) : St :=
  ⟨List.range k, (List.range k).map (fun n => if n = 0 then 0 else maxCard), edges⟩

def spec (k maxCard : Nat) (edges : List (Nat × Nat)) : Search St where
  init := [initial k maxCard edges]
  actions := [("Next", next k)]
  key := fun s => s!"{s.mom}|{s.dist}"

/-- Every set of edges on k nodes, in a fixed order. -/
def allGraphs (k : Nat) : List (List (Nat × Nat)) :=
  let pairs := (List.range k).flatMap fun a => (List.range' (a + 1) (k - a - 1)).map fun b => (a, b)
  pairs.foldr (fun e acc => acc.flatMap fun g => [g, e :: g]) [[]]

def testSpec (k maxCard : Nat) : Search St where
  init := (allGraphs k).map (initial k maxCard)
  actions := [("Next", next k)]
  key := fun s => s!"{s.mom}|{s.dist}|{s.edges}"

def invariants (k : Nat) : List (String × (St → Bool)) :=
  [("TypeOK", fun s => s.mom.length = k && s.dist.length = k && s.mom.all (· < k) &&
      s.edges.all fun (a, b) => a < b && b < k)]

def models : List Model :=
  [Model.ofSearch "SpanningTree" "SpanTree.tla" "SpanTree.cfg"
    (spec 5 6 [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]) (invariants 5) (deadlock := false)
    (manifest := some 1236) (note := "PROPERTIES Liveness Safety (temporal) are not checked by explore"),
   Model.ofSearch "SpanningTree" "SpanTreeTest.tla" "SpanTreeTest4Nodes.cfg" (testSpec 4 5) (invariants 4)
    (deadlock := false) (manifest := some 3984)
    (note := "PROPERTIES Liveness Safety (temporal) are not checked by explore")]

end TlaExamples.SpanningTree

-- not included: SpanTreeTest5Nodes.cfg: TLC enumerates SUBSET (SUBSET Nodes), 2^32 sets, for its initial states and does not finish; no count to compare
-- not included: SpanTreeRandom.cfg: its edges are a RandomElement chosen when TLC runs, so its state count is not fixed
