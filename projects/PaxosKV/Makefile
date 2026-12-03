# PaxosKV project: specification checks, derived views, book and app.
# Requires the LeanFM installation two directories up (`make build` there).
LEANFM := $(abspath ../..)
# the targets every LeanFM project answers, each checking its programs first (make help)
include $(LEANFM)/mk/project.mk
ARTIFACTS := check views book
DEPS_check += go
DEP_go_test := command -v go || test -x $(LEANFM)/.toolchains/go/bin/go
DEP_go_for := the Go app checks
DEP_go_run := make -C $(LEANFM) go-toolchain
DEPS_views += dot
DEP_dot_test := command -v dot
DEP_dot_for := the derived views
DEP_dot_apt := graphviz
DEP_dot_brew := graphviz
LEAN_OUT := .cache/lean
# Run Lean with the LeanFM library plus this project's compiled spec modules.
LEAN := lake -d $(LEANFM) env sh -c 'LEAN_PATH="$$LEAN_PATH:$(CURDIR)/$(LEAN_OUT)" exec lean "$$@"' lean

.PHONY: all check spec-check views book app-check run stop browser-check clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and
# spec/Implementation.lean in the sandbox, validates both and the proto,
# and derives spec/tasks.json.
spec-check:
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation

# Diagrams and SVGs derived from the requirements, written to renders/.
views: need-views
	@mkdir -p $(LEAN_OUT)/spec renders
	$(LEAN) -R . spec/Requirements.lean -o $(LEAN_OUT)/spec/Requirements.olean
	$(LEAN) --run spec/Views.lean
	for f in renders/*.dot; do dot -Tpdf "$$f" -o "$${f%.dot}.pdf"; dot -Tpng "$$f" -o "$${f%.dot}.png"; done

book: need-book views
	$(MAKE) -C book

app-check:
	$(MAKE) -C source check

# Needs a running app (`make run` in another terminal).
browser-check:
	cd source && python3 browser_check.py

run:
	$(MAKE) -C source run

stop:
	$(MAKE) -C source stop

check: need-check ears-check spec-check app-check

clean:
	rm -rf .cache/lean renders
	$(MAKE) -C book clean
