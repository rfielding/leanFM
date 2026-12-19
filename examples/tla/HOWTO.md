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
`TlaExamples/Proofs/` holds 58 proof files. Each opens with what it proves, the strengthening invariants it
needed and why, and the TLC configs it covers, and ends with `#print axioms` showing only Lean's own axioms.

**For every value of the constants** (TLC checks one instance): CoffeeCan (any number of beans), GameOfLife,
Chameneos, Majority, NbacgGuer01, Cf1sFolklore (whose 2-million-state model is too large for the check),
MovingCatPuzzle, NbaccRay97, Byihive, Ewd426, ReadersWriters, PrisonersSingleSwitch, Prisoners, SlushProtocol,
DiningPhilosophers (exclusive access), LoopInvariance (binary search over any list), TeachingConcurrency,
BcastFolklore, BcastByz (up to 16 processes), SpanningTree, DijkstraMutex (any number of processes, covering
the 33-million-state config), Ewd840, Ewd998, TransactionCommit (any number of resource managers),
PaxosHowToWinATuringAward's Consensus, Voting (VotesSafe and OneValuePerBallot, any acceptors, quorums,
values and ballots) and Paxos (its invariant, through which Voting's VotesSafe), Byzpaxos's Consensus and
VoteProof (VInv1 to VInv4, any constants), NanoBlockchain's type invariant, Bakery (mutual exclusion, any
number of processes), EWD998ChanID (Safra's invariant, any N), Quicksort (sorted and a permutation, any
input), Disruptor with one producer (no data race, any number of readers).

**For the config's constants**: TwoPhase, DieHard (TypeOK), Barriers, GlowingRaccoon, Allocator, Ewd687a
(two of four invariants), CigaretteSmokers, ChangRoberts, SingleLaneBridge, MisraReachability, Paxos's
Consensus, Btree's kvstore, SpecifyingSystems (seven configs, the constrained ones without their CONSTRAINT),
LearnProofs, FiniteMonotonic, LocksAuxiliaryVars, GermanProtocol (control and mutex), Tcp (TypeOK),
SimplifiedFastPaxos, SDPVerification (no attacker packet reaches the server), SpecificationRefinement (a
refinement mapping, and bad.cfg's lost update proved reachable), Ewd687a (all four invariants, counters of
any size), GermanProtocol's data invariants, Huang (reduced dyadic weights summing to one, halvings of any
depth), Bosco (bosco.cfg's 1,072,452 states), Tcp's Inv (the constrained search's 1,182 states, numbered
and checked closed by the kernel: `Proofs/Closed.lean`).

**Techniques that recur**:

- Constants as parameters: copy the search as `specOf n` and prove `spec = specOf 4` by `rfl`, then prove
  the theorem for every `n` (`Ewd426`, `Chameneos`).
- `houdini? unfolding [defs]` first: it splits the goal at each `∧`, proposes candidates from the
  state's fields (bounds, sums against a parameter, counts, conditional bounds `0 < a → k ≤ b`,
  implications between field values, per-index facts and exclusions over lists), keeps those a search
  of small instances and Houdini over unreached states built from reached ones do not refute, proves
  the rest, and suggests the `houdini [...]` call it found. With no candidate given it finds CoffeeCan's
  `black + white ≤ maxBeans`, GlowingRaccoon product's chain from each molecule back to the cycle that
  makes it, ReadersWriters' type and exclusion for any number of actors, the first part of TeachingConcurrency's `Inv`
  for any N (both register kinds), and TransactionCommit's consistency for any number of resource
  managers; `LeanFM/InductiveSynthTests.lean` pins what it finds on small specs. Give a goal as a
  conjunction of its facts, with no other hypothesis reverted into it, so each part is a candidate.
  Its search counts against the theorem's heartbeats, so a theorem that goes on after it needs
  `set_option maxHeartbeats 0 in` while searching; the suggested `houdini [...]` call does not. When
  Houdini over unreached states drops a part of the goal, `houdini?` stops and names it: a fact it
  needs is missing from the candidates.
- `houdini [candidates] unfolding [defs]` next; its report of each dropped candidate's open goals shows
  which strengthening is missing (`CoffeeCan`'s `black + white ≤ maxBeans`).
- A conservation law is usually the strengthening a count needs (`Chameneos`: the meeting counts sum to
  `2 * numMeetings`; `Cf1sFolklore`: processes past their vote equal the messages sent).
- An action written as `Id.run do … for …` becomes one obligation per pass with `forIn_inv` (`NbaccRay97`).
- Per-process facts over lists use `getElem!_set'` and a per-index invariant kept packed while the step
  is split (`Byihive`; `GermanProtocol` keeps its per-node invariant packed).

**What a proof found**: in byihive, VTPConsistent holds only vacuously; no party ever reaches the committed
outcome, because the receive guard needs a state the coordinator's decision has already ruled out
(`Proofs/Byihive.lean`). TLC, finding no violation, reports success.

**Not yet proved**, each needing a real argument rather than a few strengthening invariants: MultiPaxos
(whose specification lives in another repository), Booth's algorithm (LeastCircularSubstring), FLASH,
Bakery's Boulanger variant, EWD998's Max3TokenRounds, MultiCarElevator, Disruptor with several producers,
Braf, Echo and C1cs (whose sorted insertion the kernel cannot evaluate, so no numbered check either), YoYo,
DagConsensus, StaleViewShrink, and Tcp's Inv for every value. `houdini?` finds none of these: each needs a fact
beyond its templates (Bakery's ordering of pairs, Booth's bounds as multiples of a field, bit-mask
cardinalities, per-pair queue contents, graph reachability, the elevator's rider tied to its car by an
index held in a field), or a lemma its proof step lacks (Braf's element bounds through take and drop).
