# How to write PRISM models in Lean

This corpus is a how-to: the models of the PRISM benchmark suite written as `LeanFM.Probabilistic.Chain`, each
checked to have PRISM's state graph (the same state and transition counts, and an MDP's choices) and the reference
values of its properties. Start with `Herman` (one synchronised step) and `Crowds` (one module), then look up a
construct below.

## The shape: a chain and its properties

```lean
def chain (n : Nat) : Chain St where       -- dtmc / mdp / ctmc: kind := .mdp, .ctmc
  init := …                                -- every initial state (init … endinit: list them all)
  choices := fun x =>                      -- each enabled choice: a name and its distribution (rates for a CTMC)
    [("step", product (moves x))]
  key := fun x => …                        -- the state's identity: every variable, nothing derived

def models : List Model :=                 -- one per line of the family's `models` file
  [Model.ofChain "dtmcs/herman" "herman5.pm" (chain 5)
     [{ name := "steps", prism := "filter(max, R=? [ F \"stable\" ], \"init\")",
        eval := R (fun x => tokens x == 1) (fun _ => 1), filter := .max,
        reference := some 3.2, source := "QVBS herman, Storm (exact)" }]
     (some 32) (some 244)]                 -- PRISM's states and transitions, from its log
```

A guard is an `if` or a `filter`: a command that is not enabled contributes no choice. A command's probabilistic
update `p1 : u1 + p2 : u2` is the list `[(p1, u1 x), (p2, u2 x)]`; `build` merges successors equal by key and
drops probability 0.

## Constructs

| PRISM | Lean | See |
|---|---|---|
| `dtmc`, `mdp`, `ctmc` | `kind := .dtmc` (the default), `.mdp`, `.ctmc` | every file |
| several commands enabled in a DTMC | separate choices: `build` takes each with probability 1/k, as PRISM does | `Crowds`, `Nand` |
| an MDP's nondeterminism | each enabled command (or synchronised combination) is one choice | `Consensus`, `Wlan`, `Zeroconf` |
| a CTMC's commands | separate choices: `build` adds their rates | `Kanban`, `Polling`, `Tandem` |
| `const` | parameters of `chain`, values from the family's `models` lines | every file |
| variables, `init` | a `structure` (or a `List` over processes); `init` lists the initial states | `Brp`, `Herman` |
| `init … endinit` | `init` enumerates the states satisfying it | `Herman`, `Bluetooth` |
| modules and `[a]` synchronisation | each module a list of guarded commands; a shared action is one transition per combination of the modules' enabled commands, probabilities (rates) multiplied with `product`; a module with the action but no enabled command blocks it | `Brp`, `LeaderSync` (DTMC), `Consensus`, `Csma` (MDP), `Cluster`, `Fms` (CTMC) |
| module renaming (`module P2 = P1 [x1=x2]`) | one function over the module's fields, given getters and setters for each copy | `Firewire`, `Wlan`, `Consensus` |
| `formula`, `label` | Lean `def`s over the state | `Csma`, `Embedded`, `Wlan` |
| `rewards … endrewards` | a state reward `σ → Float` and an action reward `σ → String → Float` | `Wlan`, `Firewire`, `Embedded` |
| a deadlock | nothing to write: `build` adds the self-loop PRISM adds, and counts it | `ZeroconfDl` (PRISM fixes 107 to 147 deadlocked states; the counts match) |

## Properties

| PRISM | Model.lean | See |
|---|---|---|
| `P=? [F b]`, `Pmax`, `Pmin` | `P b (opt := .max)` | `Brp`, `Consensus` |
| `P=? [a U b]` | `U a b` | `Csma`, `Polling`, `Embedded` |
| `R=? [F b]`, `Rmax`, `Rmin` | `R b stateRew actRew (opt := …)`: infinite where `b` is missed with positive probability | `Herman`, `Consensus`, `Wlan` |
| `P=? [F<=k b]`, `R=? [C<=k]` | `Psteps b k`, `Rsteps r a k` | |
| `P=? [F<=T b]` (CTMC) | `Ptime b T` | `Cluster` |
| `R=? [C<=T]`, `R=? [I=T]` (CTMC) | `Rtime r a T`, `Rinstant r T` | `MapkCascade` |
| `S=? [b]`, `R=? [S]` | `S b`, `Rsteady r a` | `Cluster`, `Fms`, `Kanban`, `Tandem` |
| `filter(max, …, "init")` | `filter := .max` | `Herman` |
| `P>=1 [F b]` (qualitative) | its probability, reference 1 | `Consensus`, `LeaderSync` |

Not yet answered: reward-bounded reachability (`F^{rew<=b}`, firewire's `deadline`), bounded and interval until
(`U<=t`, `U>=t`, `F[t,t]`, cluster's qos2 to qos4); each model's note says which of its properties are left out.

## What is checked

Each model records PRISM's counts and, per property, the Quantitative Verification Benchmark Set's reference value
and the tool that computed it. `make check` builds every model of at most 100,000 states and 1,000,000 transitions
(except those listed in `All.lean` as taking over 10 s) and compares: counts exactly, values within a relative
error of 1e-6. `make check-slow` does the rest. A model PRISM counts over 5,000,000 states is listed with its
counts and references but not built here.

## Proofs

`PrismExamples/Proofs/` proves values exactly, over `Rat`, about the same chains the check runs over floats:
a family's chain is written once over its weight type (`chainOf (W : Type) [Weight W] …`, with
`abbrev chain … := chainOf Float …`), as `Herman.lean` shows. `make proofs` builds the proof files one at a
time (each kernel check takes up to about 3 GB), and every theorem pins `#print axioms` to Lean's own.

| What | How | Where |
|---|---|---|
| `P=? [F t]`, `R=? [F t]` of a DTMC | a certificate: each state's value, a ranking towards `t`; `check`/`checkReward`, soundness proved once (`Cert.reachProb`, `RewardCert.expReward`) | `LeanFM/ProbabilisticExact.lean`, `Proofs/Herman.lean` |
| `filter(max, …, "init")` | `checkRewardMax`, `rewardMax_of_check` (`FilterMax`) | `Proofs/Herman.lean` |
| an action reward | a state reward agreeing with it, checked (`rounds_agree`) | `Proofs/LeaderSync.lean` |
| a value in closed form | each state's value a formula of its fields, checked over the numbered reachable states in parts | `Proofs/Table.lean`, `Proofs/Brp.lean`, `Proofs/Crowds.lean` |
| `Pmax`, `Pmin`, `Rmax`, `Rmin` of an MDP | a policy attaining the value, the value bounding every choice; progress under every scheduler for `Pmin` | `LeanFM/ProbabilisticExactMdp.lean`, `Proofs/Zeroconf.lean`, `Proofs/Consensus.lean` |
| a CTMC's untimed `P`, `R` | the embedded chain (rate / exit rate; reward / exit rate) | `LeanFM/ProbabilisticExactCtmc.lean`, `Proofs/Polling.lean`, `Proofs/MapkCascade.lean` |
| `S=?` of a CTMC | a stationary distribution of an irreducible reachable set, proved unique | `Proofs/Tandem.lean`, `Proofs/Fms.lean` |
| probability 1 for every parameter | an invariant and a ranking proved by hand (`Cert.ofRanks`, `MinCert.one`) | `Proofs/Herman.lean` (every odd N), `Proofs/Consensus.lean` (every N, K ≥ 1), `Proofs/FirewireAbst.lean` (every delay ≤ 168) |
| the reachable states for every parameter | an inductive invariant and its converse | `Proofs/Tandem.lean` (every capacity) |
| a value in closed form for every parameter | the value a formula of the state's fields, over an inductive invariant listing the reachable states by kind, with a ranking (`Cert.ofRanks`, `MinCert`, `MaxCert`) | `Proofs/Egl.lean` (unfairA and unfairB, 1/2 ± 2^-(N+1), every N from 2 to 20 and every L), `Proofs/Csma.lean` (two stations, every backoff limit K) |
| probability 1 through an abstraction | a finite abstraction whose ranking the kernel checks, and a hand proof that every concrete choice matches an abstract one | `Proofs/Wlan.lean` (`sent` for every MAX_BACKOFF; `WlanAbstract`, `WlanLift`, `WlanTable`, `WlanCheck1`–`4`) |

The kernel's cost is what limits a concrete certificate: comparing whole states in list lookups runs it out
of memory past a few hundred states, so larger families number their states (`Proofs/Table.lean`, the MDP
library's `Tab`) and check in parts. A value for every parameter is the way past an instance's size:
egl at N=20 has some 10^14 states, and its unfairness is proved for it. firewire is proved for delay 3 by a
numbered table (`Proofs/Firewire.lean`), not for every delay: its two clocks per wire and one per node need an
invariant relating them. The rest (nand, embedded, erlangen, cluster, kanban, zeroconf_dl, csma with three or
four stations, the expected times of csma and wlan, egl's message counts) have no exact proof here. That PRISM's long-run average is the stationary distribution is the
textbook ergodic theorem, named in `ProbabilisticExactCtmc.lean` and not proved; time-bounded values are not
rational and have no exact proof.
