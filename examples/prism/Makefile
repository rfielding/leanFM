# PRISM's benchmark models transliterated into LeanFM.Probabilistic (selfhost.logic.prism-examples).
# Each model's file records PRISM's counts and reference values; make check builds every model with
# LeanFM and compares, with no PRISM, Storm or Java.

.PHONY: check check-slow

# the models of at most 100,000 states and 1,000,000 transitions (part of the root make check)
check:
	lake build -q PrismExamples prism-check
	.lake/build/bin/prism-check

# the larger ones (no test tier runs these)
check-slow:
	lake build -q PrismExamples prism-check
	.lake/build/bin/prism-check slow
