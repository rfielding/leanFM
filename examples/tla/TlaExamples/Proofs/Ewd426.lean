import TlaExamples.Ewd426
import LeanFM.InductiveTactic

/-! # Ewd426: Dijkstra's token ring keeps its type, for every ring and counter size

`TokenRing.cfg` fixes N = 6 nodes and M = 6 counter values; TLC lists all 46,656 states. Here the
search is written once more with N and M as parameters (`specOf`, the same definition, which is
`spec` at 6 and 6 by `rfl`), and `TypeOK` (N counters, each below M) is proved for every N and
every M > 0.

`TypeOK` is inductive by itself, with no strengthening: `List.set` keeps the length, and each value
written is either `(c[N-1] + 1) % M`, below M because M > 0, or a copy of a neighbour's counter,
below M because the neighbour's is. The one thing to say by hand is what the initial states are: a
lemma (`mem_counters`) shows every list `counters k` yields has length k and values below M. -/

namespace TlaExamples.Proofs.Ewd426
open LeanFM.Inductive

/-- `counters`, with M a parameter. -/
def countersOf (M : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (countersOf M k).flatMap fun l => (List.range M).map (· :: l)

/-- `TlaExamples.Ewd426.spec`, with N and M parameters. -/
def specOf (N M : Nat) : Search (List Nat) where
  init := countersOf M N
  actions :=
    [("CreateToken", fun c => if c[0]! = c[N - 1]! then [c.set 0 ((c[N - 1]! + 1) % M)] else [])] ++
    (List.range' 1 (N - 1)).map fun i => (s!"PassToken({i})", fun (c : List Nat) =>
      if c[i]! ≠ c[i - 1]! then [c.set i c[i - 1]!] else [])
  key := fun c => s!"{c}"

theorem counters_eq (k : Nat) : TlaExamples.Ewd426.counters k = countersOf TlaExamples.Ewd426.M k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [TlaExamples.Ewd426.counters, countersOf, ih]

theorem spec_eq : TlaExamples.Ewd426.spec = specOf 6 6 := by
  simp only [TlaExamples.Ewd426.spec, specOf, counters_eq]; rfl

theorem mem_counters (M : Nat) : ∀ k c, c ∈ countersOf M k → c.length = k ∧ ∀ x ∈ c, x < M := by
  intro k
  induction k with
  | zero => simp [countersOf]
  | succ k ih =>
    intro c h
    simp only [countersOf, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨l, hl, x, hx, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih l hl
    refine ⟨by simp [h1], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact h2 y hy

/-- The value at any index of a list whose values are below M is below M (0 past its end). -/
theorem getElem!_lt {c : List Nat} {M : Nat} (hM : 0 < M) (h : ∀ x ∈ c, x < M) (i : Nat) : c[i]! < M := by
  rw [getElem!_def]
  split
  · next x hx => exact h x (List.mem_of_getElem? hx)
  · exact hM

theorem set_lt {c : List Nat} {M : Nat} (h : ∀ x ∈ c, x < M) (i v : Nat) (hv : v < M) :
    ∀ x ∈ c.set i v, x < M := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hv

/-- TokenRing.cfg's `TypeOK`, for every N and every M > 0 (the config has N = M = 6). -/
theorem TokenRing_invariants_general (N M : Nat) (hM : 0 < M) :
    ∀ c, (specOf N M).toSpec.Reachable c → (c.length = N && c.all (· < M)) = true := by
  have key := LeanFM.Inductive.invariant (specOf N M) (fun c => c.length = N ∧ ∀ x ∈ c, x < M)
    (fun c hc => mem_counters M N c hc) (by
      intro a ha c ⟨hl, hv⟩ t ht
      simp only [specOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_range',
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | ⟨i, _, rfl⟩
      · simp only at ht
        split at ht
        · simp only [List.mem_singleton] at ht; subst ht
          exact ⟨by simp [hl], set_lt hv _ _ (Nat.mod_lt _ hM)⟩
        · simp at ht
      · simp only at ht
        split at ht
        · simp only [List.mem_singleton] at ht; subst ht
          exact ⟨by simp [hl], set_lt hv _ _ (getElem!_lt hM hv _)⟩
        · simp at ht)
  intro c hc
  obtain ⟨h1, h2⟩ := key c hc
  simpa [h1] using h2

/-- TokenRing.cfg: `TypeOK` in every reachable state of the model's own search. -/
theorem TokenRing_invariants : ∀ c, TlaExamples.Ewd426.spec.toSpec.Reachable c →
    (c.length = TlaExamples.Ewd426.N && c.all (· < TlaExamples.Ewd426.M)) = true := by
  rw [spec_eq]; exact TokenRing_invariants_general 6 6 (by decide)

/-- info: 'TlaExamples.Proofs.Ewd426.TokenRing_invariants_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenRing_invariants_general
/-- info: 'TlaExamples.Proofs.Ewd426.TokenRing_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TokenRing_invariants

end TlaExamples.Proofs.Ewd426
