# The TLA+ examples in LeanFM

The specifications of [github.com/tlaplus/Examples](https://github.com/tlaplus/Examples), at commit
`59fd4c8af32d7e4d6787a5547a8955a0e0aa893e`, transliterated into `LeanFM.Inductive.Search`
(clause `selfhost.logic.tla-examples`). The originals are MIT-licensed, copyright 2016 the TLA+ project
and its contributors; each Lean file names the specification it comes from.

Each TLC model (a `.cfg` beside a module) is a `Model` in `TlaExamples/<Name>.lean`: the config's
constants as Lean values, its `INVARIANT`s as the properties `explore` checks, a `CONSTRAINT` as
successors not kept. `TlaExamples/All.lean` lists every model, and every directory left out with its
reason.

- `make counts` fetches the examples at the commit above into `.cache/`, runs TLC on every model and
  writes `tlc-counts.json`. TLC is the oracle only, used here and never by LeanFM at run time.
- `make check` runs every model with LeanFM's `explore` (a Lean script, no Java) and compares with
  `tlc-counts.json`: a model TLC checks to success matches when `explore` reaches exactly TLC's
  distinct states; one TLC finds a violation in matches when `explore` breaks the same property.

A match is evidence that the transliteration has TLC's state graph on that model, not a proof that it
is the same specification.
