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
function of its constants, every instance at once, including instances too large for any search.
`TlaExamples/Proofs/` holds 48 proof files. Each opens with what it proves, the strengthening invariants it
needed and why, and the TLC configs it covers, and ends with `#print axioms` showing only Lean's own axioms.

**For every value of the constants** (TLC checks one instance): CoffeeCan (any number of beans), GameOfLife,
Chameneos, Majority, NbacgGuer01, Cf1sFolklore (whose 2-million-state model is too large for the check),
MovingCatPuzzle, NbaccRay97, Byihive, Ewd426, ReadersWriters, PrisonersSingleSwitch, Prisoners, SlushProtocol,
DiningPhilosophers (exclusive access), LoopInvariance (binary search over any list), TeachingConcurrency,
BcastFolklore, BcastByz (up to 16 processes), SpanningTree, DijkstraMutex (any number of processes, covering
the 33-million-state config), Ewd840, Ewd998, TransactionCommit (any number of resource managers),
PaxosHowToWinATuringAward's Consensus, Byzpaxos's Consensus, NanoBlockchain's type invariant.

**For the config's constants**: TwoPhase, DieHard (TypeOK), Barriers, GlowingRaccoon, Allocator, Ewd687a
(two of four invariants), CigaretteSmokers, ChangRoberts, SingleLaneBridge, MisraReachability, Paxos's
Consensus, Btree's kvstore, SpecifyingSystems (seven configs, the constrained ones without their CONSTRAINT),
LearnProofs, FiniteMonotonic, LocksAuxiliaryVars, GermanProtocol (control and mutex), Tcp (TypeOK),
SimplifiedFastPaxos, SDPVerification (no attacker packet reaches the server), SpecificationRefinement (a
refinement mapping, and bad.cfg's lost update proved reachable).

**Techniques that recur**:

- Constants as parameters: copy the search as `specOf n` and prove `spec = specOf 4` by `rfl`, then prove
  the theorem for every `n` (`Ewd426`, `Chameneos`).
- `houdini [candidates] unfolding [defs]` first; its report of each dropped candidate's open goals shows
  which strengthening is missing (`CoffeeCan`'s `black + white ≤ maxBeans`).
- A conservation law is usually the strengthening a count needs (`Chameneos`: the meeting counts sum to
  `2 * numMeetings`; `Cf1sFolklore`: processes past their vote equal the messages sent).
- An action written as `Id.run do … for …` becomes one obligation per pass with `forIn_inv` (`NbaccRay97`).
- Per-process facts over lists use `getElem!_set'` and a per-index invariant kept packed while the step
  is split (`Byihive`; `GermanProtocol` keeps its per-node invariant packed).

**What a proof found**: in byihive, VTPConsistent holds only vacuously; no party ever reaches the committed
outcome, because the receive guard needs a state the coordinator's decision has already ruled out
(`Proofs/Byihive.lean`). TLC, finding no violation, reports success.

**Not yet proved**, each needing a real argument rather than a few strengthening invariants: the Paxos safety
invariants (Voting's VotesSafe, VoteProof, MultiPaxos), Booth's algorithm (LeastCircularSubstring), EWD687a's
tree, Safra's token invariant (EWD998ChanID), the German data invariants, FLASH, Bakery, Quicksort
(permutations), Huang (reduced dyadic fractions), MultiCarElevator, Disruptor, Braf, Echo, YoYo, DagConsensus,
Bosco, C1cs, StaleViewShrink and Tcp's Inv.
