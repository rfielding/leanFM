# The PRISM benchmark models in LeanFM

The models of the PRISM benchmark suite, [github.com/prismmodelchecker/prism-benchmarks](https://github.com/prismmodelchecker/prism-benchmarks)
at commit `3bed1de3da774152c95f495d0b56a96064e06b04`, transliterated into `LeanFM.Probabilistic.Chain`
(clauses `selfhost.logic.probabilistic` and `selfhost.logic.prism-examples`): a corpus of how to write PRISM models
in Lean, indexed by construct in [HOWTO.md](HOWTO.md). It sits beside the TLA+ examples (`examples/tla`): one Lean
library checks both, with no PRISM, Storm or Java.

The benchmark suite is distributed under the CC-BY 4.0 licence by the PRISM project; each Lean file names the
model it comes from and the case study behind it. The reference values come from the Quantitative Verification
Benchmark Set ([qcomp.org](https://qcomp.org), CC-BY 4.0, read at commit `a96cf379885c0a160a552a8fe0de417e2b55b161`
of github.com/ahartmanns/qcomp), each naming the tool that computed it.

## What is checked

Each model records PRISM's state and transition counts (and an MDP's choices) from the suite's logs, and, for each
property, QVBS's reference value. `make check` here (or `make prism-examples` at the root, part of `make check`)
builds every model of at most 100,000 states and 1,000,000 transitions and compares: counts exactly, values within
a relative error of 1e-6. `make check-slow` (`make prism-examples-slow`) does the larger ones. `All.lean` lists
every family at the pinned commit; those with no model compared are listed with the reason (probabilistic timed
automata and stochastic games, for now).

The check is the compiled program `prism-check`, built by the same Lean toolchain from the same library: value
iteration is numeric work Lean's interpreter runs some 60 times slower.

## Fetching the sources (only to transliterate more)

The check needs neither repository. To read the originals, clone them into the gitignored `.cache/`:

```sh
git clone https://github.com/prismmodelchecker/prism-benchmarks.git .cache/prism-benchmarks
git -C .cache/prism-benchmarks checkout 3bed1de3da774152c95f495d0b56a96064e06b04
git clone https://github.com/ahartmanns/qcomp.git .cache/qcomp
git -C .cache/qcomp checkout a96cf379885c0a160a552a8fe0de417e2b55b161
```
