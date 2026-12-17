# The TLA+ examples in LeanFM

The specifications of [github.com/tlaplus/Examples](https://github.com/tlaplus/Examples), at commit
`59fd4c8af32d7e4d6787a5547a8955a0e0aa893e`, transliterated into `LeanFM.Inductive.Search`
(clause `selfhost.logic.tla-examples`): a corpus of how to write TLA+ in Lean, indexed by construct in
[HOWTO.md](HOWTO.md). The originals are MIT-licensed, copyright 2016 the TLA+ project
and its contributors; each Lean file names the specification it comes from.

Each TLC model (a `.cfg` beside a module) is a `Model` in `TlaExamples/<Name>.lean`: the config's
constants as Lean values, its `INVARIANT`s as the properties `explore` checks, a `CONSTRAINT` as
successors not kept, and what TLC finds on it (distinct states and outcome, from the directory's
manifest or from a TLC run made when the model was transliterated). `TlaExamples/All.lean` lists every
model, every directory of the examples at that commit, and each directory left out with its reason.

`make check` (or `make tla-examples` at the root) runs every model with LeanFM's `explore` and compares:
a model TLC checks to success matches when `explore` reaches exactly TLC's distinct states; one TLC finds
a violation in matches when `explore` breaks the same property. No TLC, Java or TLA+ source is needed.

A match is evidence that the transliteration has TLC's state graph on that model, not a proof that it
is the same specification. `TlaExamples/Proofs/` goes further: Lean proofs of properties for every
value of a constant that TLC checks only at the values a config fixes.
