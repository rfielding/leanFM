# PRISM's benchmark models transliterated into LeanFM.Probabilistic (selfhost.logic.prism-examples).
# Each model's file records PRISM's counts and reference values; make check builds every model with
# LeanFM and compares, with no PRISM, Storm or Java.

.PHONY: check check-slow proofs

# the proofs, one file at a time: each kernel check takes up to about 3 GB, so building them in parallel
# would add up
proofs:
	@for f in PrismExamples/Proofs/*.lean; do \
	  m=$$(echo $$f | sed 's|/|.|g; s|\.lean$$||'); \
	  lake build -q $$m || exit 1; \
	done

# the models of at most 100,000 states and 1,000,000 transitions, and the proofs (part of the root make check)
check: proofs
	lake build -q PrismExamples prism-check
	.lake/build/bin/prism-check

# the larger ones (no test tier runs these)
check-slow:
	lake build -q PrismExamples prism-check
	.lake/build/bin/prism-check slow
