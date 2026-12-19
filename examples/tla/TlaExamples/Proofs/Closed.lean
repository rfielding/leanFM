import LeanFM.Inductive

/-! # A reachable set the kernel checks

For a model small enough to list, the reachable states themselves are an inductive invariant: a set holding
the initial states and closed under every action contains every reachable state. Here the set is a list of
numbers, each state's code: `enc` numbers a state and `dec` gives the state back. The check (`closed`) is a
Boolean the kernel evaluates (`decide +kernel`): every initial state and every successor of a listed state
has its code in the list and is the state its code decodes to. Looking a code up in a search tree keeps the
kernel's work near one comparison of numbers per level, rather than one comparison of states per listed
state. The list comes from a search, which only proposes it; nothing about the search is trusted, and an
`enc` that confused two states would fail the check. Any property of every listed state then holds in every
reachable state: a property of one instance, as TLC checks it, but as a theorem. -/

namespace TlaExamples.Proofs.Closed
open LeanFM.Inductive

/-- A search tree of codes. -/
inductive Tree where
  | leaf
  | node (l : Tree) (k : Nat) (r : Tree)

/-- Look a code up, comparing as a search tree; true only when a node holds it. -/
def Tree.mem : Tree → Nat → Bool
  | .leaf, _ => false
  | .node l k r, x => if x = k then true else if x < k then l.mem x else r.mem x

/-- The tree of a sorted list, split at its middle `fuel` times deep. -/
def Tree.build : Nat → List Nat → Tree
  | 0, _ => .leaf
  | f + 1, l => match l with
    | [] => .leaf
    | _ :: _ => .node (build f (l.take (l.length / 2))) l[l.length / 2]! (build f (l.drop (l.length / 2 + 1)))

theorem Tree.mem_build : ∀ (f : Nat) (l : List Nat) (x : Nat), (Tree.build f l).mem x = true → x ∈ l
  | 0, _, _, h => by simp [build, mem] at h
  | f + 1, [], _, h => by simp [build, mem] at h
  | f + 1, a :: t, x, h => by
    simp only [build, mem] at h
    split at h
    · rename_i e; subst e
      exact List.getElem!_mem (by simp; omega)
    · split at h
      · exact List.mem_of_mem_take (mem_build f _ x h)
      · exact List.mem_of_mem_drop (mem_build f _ x h)
where
  List.getElem!_mem {l : List Nat} {i : Nat} (h : i < l.length) : l[i]! ∈ l := by
    rw [getElem!_pos l i h]; exact List.getElem_mem h

/-- Every initial state and every successor of a listed code's state is listed and decodes to itself. -/
def closed [DecidableEq σ] (S : Search σ) (enc : σ → Nat) (dec : Nat → σ) (codes : List Nat) (T : Tree) : Bool :=
  (S.init.all fun s => T.mem (enc s) && decide (dec (enc s) = s)) &&
    codes.all fun k => S.actions.all fun a => (a.2 (dec k)).all fun t => T.mem (enc t) && decide (dec (enc t) = t)

theorem reachable_dec [DecidableEq σ] (S : Search σ) (enc : σ → Nat) (dec : Nat → σ) (codes : List Nat)
    (f : Nat) (h : closed S enc dec codes (Tree.build f codes) = true) :
    ∀ s, S.toSpec.Reachable s → ∃ k ∈ codes, dec k = s := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine invariant S (fun s => ∃ k ∈ codes, dec k = s) (fun s hs => ?_) (fun a ha s hs t ht => ?_)
  · obtain ⟨h1, h2⟩ := h.1 s hs
    exact ⟨enc s, Tree.mem_build f codes _ h1, h2⟩
  · obtain ⟨k, hk, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := h.2 k hk a ha t ht
    exact ⟨enc t, Tree.mem_build f codes _ h1, h2⟩

/-- A property of every listed code's state holds in every reachable state. -/
theorem of_closed [DecidableEq σ] (S : Search σ) (enc : σ → Nat) (dec : Nat → σ) (codes : List Nat) (f : Nat)
    (p : σ → Bool) (h : closed S enc dec codes (Tree.build f codes) = true) (hp : codes.all (fun k => p (dec k)) = true) :
    ∀ s, S.toSpec.Reachable s → p s = true := fun s hs => by
  obtain ⟨k, hk, rfl⟩ := reachable_dec S enc dec codes f h s hs
  exact List.all_eq_true.mp hp k hk

end TlaExamples.Proofs.Closed
