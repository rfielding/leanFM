# The TLA+ project's examples transliterated into LeanFM.Inductive Search (selfhost.logic.tla-examples).
# Each model's file records what TLC finds on it; make check runs every model with LeanFM's explore and
# compares, with no TLC, no Java and no TLA+ sources.

.PHONY: check check-slow

# the models of at most 100,000 recorded states (part of the root make check)
check:
	lake build -q TlaExamples
	lake env lean --run Check.lean

# the larger ones, minutes each (no test tier runs these)
check-slow:
	lake build -q TlaExamples
	lake env lean --run Check.lean slow
