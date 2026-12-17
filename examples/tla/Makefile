# The TLA+ project's examples transliterated into LeanFM.Inductive Search (selfhost.logic.tla-examples).
# TLC is the oracle only: make counts runs it and records its counts in tlc-counts.json; make check runs
# every model with LeanFM's explore and compares, with no Java.

COMMIT   := 59fd4c8af32d7e4d6787a5547a8955a0e0aa893e
EXAMPLES := $(CURDIR)/.cache/tlaplus-examples
JAR      := $(abspath ../../.toolchains/tla/tla2tools-1.7.4.jar)
SECONDS  ?= 120

.PHONY: check counts fetch

check:
	lake build -q TlaExamples
	lake env lean --run Check.lean check tlc-counts.json

# the examples at the pinned commit, below this directory
fetch:
	@if [ ! -d $(EXAMPLES)/.git ]; then git clone -q https://github.com/tlaplus/Examples.git $(EXAMPLES); fi
	git -C $(EXAMPLES) fetch -q --depth 1 origin $(COMMIT) 2>/dev/null || true
	git -C $(EXAMPLES) checkout -q $(COMMIT)

counts: fetch
	@test -f $(JAR) || { echo "TLC's jar is missing: $(JAR)"; exit 1; }
	lake build -q TlaExamples
	lake env lean --run Check.lean counts $(EXAMPLES) $(JAR) tlc-counts.json $(SECONDS)
