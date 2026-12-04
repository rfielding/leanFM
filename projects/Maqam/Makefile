# Maqam project: specification checks, each implementation's build and tests, and the book.
# The implementations are listed in manifest.json (impl/<name>/); zig is the default.
# Requires the LeanFM installation two directories up (`make build` there).
LEANFM := $(abspath ../..)
# the targets every LeanFM project answers, each checking its programs first (make help)
include $(LEANFM)/mk/project.mk
ARTIFACTS := check book
DEPS_check += cargo zig
DEP_cargo_test := command -v cargo
DEP_cargo_for := the Rust implementation check
DEP_cargo_run := curl --proto =https --tlsv1.2 -sSf https://sh.rustup.rs -o /tmp/rustup-init.sh && sh /tmp/rustup-init.sh -y
DEP_zig_test := command -v zig
DEP_zig_for := the Zig implementation check (zig 0.17)
DEP_zig_brew := zig

.PHONY: all check spec-check app-check zig-check run book compare clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and every
# impl/<name>/Implementation.lean in the sandbox, validates each against the
# same requirements and the proto, and derives spec/tasks.json. Only the
# default implementation (zig) can fail it; the others are reported.
spec-check:
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation

# cargo build and test of the reverse-engineered snapshot (offline: the
# dependency set is pinned by impl/rust/source/Cargo.lock).
app-check:
	$(MAKE) -C impl/rust/source check

# zig build and test of the Zig port; needs only zig 0.17 and libasound2-dev (Linux) or the
# Command Line Tools (macOS), never the Rust tree.
zig-check:
	@if command -v zig >/dev/null 2>&1; then $(MAKE) -C impl/zig/source check; \
	else echo "zig-check: zig not on PATH; skipped the Zig port's tests"; fi

# the live app, logged (DEBUG=1) unless DEBUG=0 is given (LeanFM's selfhost.project.logs)
run:
	$(MAKE) -C impl/zig/source run

book: need-book
	$(MAKE) -C book

# Measure every implementation against the same specification (spec status, check,
# deterministic offline render, null test against the default, event-log conformance
# with LeanFM's session_conform, real-time bench) into reports/compare/. Needs make
# spec-check first and, for conformance, make serve in the LeanFM root.
# COMPARE_ARGS passes options, e.g. COMPARE_ARGS="--nam capture.nam --only rust,zig".
compare:
	python3 scripts/compare.py $(COMPARE_ARGS)

check: need-check ears-check spec-check app-check zig-check

clean:
	$(MAKE) -C book clean
	$(MAKE) -C impl/rust/source clean
	$(MAKE) -C impl/zig/source clean
