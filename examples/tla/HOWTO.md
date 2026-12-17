# How to write TLA+ in Lean

This corpus is a how-to: the examples of [github.com/tlaplus/Examples](https://github.com/tlaplus/Examples)
written as `LeanFM.Inductive.Search`, each checked to have TLC's state graph (the same distinct-state count,
or the same invariant broken). Start with the smallest files, then look up a construct below.

## The shape: DieHard

```lean
structure St where              -- VARIABLES big, small
  big : Nat
  small : Nat

def spec : Search St where
  init := [⟨0, 0⟩]              -- Init: every initial state, listed
  actions :=                    -- Next: one named action per disjunct, returning all its successors
    [("FillSmallJug", fun s => [{ s with small := 3 }]),       -- UNCHANGED big: `{ s with … }`
     ("SmallToBig", fun s => let b := min (s.big + s.small) 5; [⟨b, s.small - (b - s.big)⟩]), …]
  key := fun s => s!"{s.big},{s.small}"                         -- a state's identity, as TLC hashes it

def models : List Model :=      -- one per .cfg: its INVARIANTs, and what TLC finds
  [Model.ofSearch "DieHard" "DieHard.tla" "DieHard.cfg" spec
    [("TypeOK", fun s => decide (s.small ≤ 3 ∧ s.big ≤ 5)), ("NotSolved", fun s => decide (s.big ≠ 4))]
    (result := "NotSolved")]
```

A guard is an `if`: an action that is not enabled returns `[]`. A nondeterministic choice (`\E x \in S`)
is a list of successors, one per choice (`S.filterMap`, `List.range n |>.flatMap`).

Smallest files to read first: `TwoPhase`, `DieHard`, `CigaretteSmokers`, `Ewd426`, `TowerOfHanoi`,
`MovingCatPuzzle`, `LearnProofs`, `GameOfLife`.

## Constructs

| TLA+ | Lean | See |
|---|---|---|
| `CONSTANTS` | parameters of `spec` (`def spec (n : Nat) : Search St`), values from the `.cfg` or its `MC*.tla` wrapper | `StaleViewShrink`, `MultiCarElevator` |
| model values | a small `inductive … deriving DecidableEq` | `Acp`, `Btree`, `Byzpaxos` |
| sets | sorted, deduplicated `List`s, so `key` is canonical | most files |
| functions `[p \in P \|-> …]` | `List` indexed by process, or `Nat → …` rendered over the domain in `key` | `Barriers`, `SlushProtocol`, `Tcp` |
| records | a `structure` | `BakeryBoulangerie`, `Ewd998` |
| sequences, channels | `List`, `Append` as `++ [x]`, `Head`/`Tail` by pattern | `Disruptor`, `CheckpointCoordination` |
| `CHOOSE` | TLC's choice: the least number, or the first model value in declaration order | `Btree`, `Echo`, `MisraReachability` |
| PlusCal | `pc` as a field (per process: a list); one action per label | `Barriers`, `BcastFolklore`, `BakeryBoulangerie` |
| `INVARIANT` | a `Bool` predicate in the model's list, named as in the `.cfg` | every file |
| `CONSTRAINT` | `(constraint := …)`: TLC neither counts nor explores a state outside it | `Disruptor`, `Ewd998` |
| `ACTION_CONSTRAINT` | mark the successors of the constrained actions and drop them by `constraint`, so the action still counts as enabled for deadlock | `Tcp` |
| `CHECK_DEADLOCK FALSE` | `(deadlock := false)`; otherwise a reached state with no enabled action breaks "deadlock" | `Acp`, `Chameneos` |
| `SYMMETRY` | `key` renders the least of a state's images under the **group generated** by the listed permutations (not just the listed ones: TLC's counts match only that) | `GermanProtocol`, `SimplifiedFastPaxos`, `Paxos` |
| `VIEW` | `key` renders only the view | `NanoBlockchain`, `Ewd998` |
| `INIT` from a type invariant (`ISpec`) | `init` enumerates the type-correct states that satisfy the invariant | `BakeryBoulangerie` |
| `INSTANCE … WITH` (refinement) | the instantiated spec's variables computed from the concrete state, its invariants checked on that | `Allocator`, `SpecifyingSystems` |
| `PROPERTY` (temporal) | not checked by `explore` (the model's `note` says so); its count still compares | `FiniteMonotonic`, `GlowingRaccoon` |

## What TLC finds, recorded

Each model records TLC's result: `(manifest := some N)` from the example's manifest, or `(tlc := some N)` from
a TLC run made when it was transliterated; `(result := "Inv")` when TLC breaks invariant `Inv`, `"deadlock"`,
or `"liveness"` when TLC breaks only a temporal property (the count alone compares). `make check` runs every
model of at most 100,000 states with `explore` and compares; `make check-slow` runs the larger ones.

## Proving instead of searching

A search checks one instance, state by state. A proof covers every reachable state, and when the spec is a
function of its constants, every instance at once. `TlaExamples/Proofs/` holds the proofs: each theorem says that
every reachable state of a model's search satisfies its invariants, by the `houdini` tactic
(`LeanFM/InductiveTactic.lean`): give it the invariants and the strengthening candidates they need, and it keeps
those Lean proves inductive and reports what is missing.
