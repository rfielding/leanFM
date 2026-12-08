# GoServer project: specification checks, derived views, book and app.
# Requires the LeanFM installation two directories up (`make build` there).
LEANFM := $(abspath ../..)
# the targets every LeanFM project answers, each checking its programs first (make help)
include $(LEANFM)/mk/project.mk
ARTIFACTS := check views book
DEPS_check += go
DEP_go_test := command -v go || test -x $(LEANFM)/.toolchains/go/bin/go
DEP_go_for := the Go app checks
DEP_go_run := make -C $(LEANFM) go-toolchain

.PHONY: all check spec-check views book app-check run stop browser-check tour clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and
# spec/Implementation.lean in the sandbox, validates both and the proto,
# and derives spec/tasks.json.
spec-check:
	@# the board, specified in Lean: laws proved, bounded checks run (clause selfhost.book.bottom-layer)
	cd $(LEANFM) && lake env lean $(CURDIR)/spec/Board.lean
	@# each handled-by binding resolves and fits its message and replies (selfhost.session.handler-binding)
	cd $(LEANFM) && python3 scripts/handler_check.py $(CURDIR) spec/Session.lean spec/Board.lean
	@# the board rules in openspec/ are decided by running onPlayMove (selfhost.requirements.openspec.handler-scenarios)
	cd $(LEANFM) && python3 scripts/scenario_check.py $(CURDIR) spec/Session.lean spec/Board.lean
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation
	@# the generated session module compiles: each indexed form declared once (selfhost.session.dependent)
	cd $(LEANFM) && lake env lean $(CURDIR)/spec/generated/Payload.lean

# State-machine figures for every task, derived from spec/tasks.json into renders/.
views: need-views
	python3 book/views.py

book: need-book views
	$(MAKE) -C book

app-check:
	$(MAKE) -C source check

# Two users in headless Chrome (CHROME=/path/to/chrome to override); starts its own app.
browser-check:
	cd source && python3 browser_check.py

# Replays the usage scenarios and refreshes book/assets/tour and book/tour.tex.
tour:
	$(MAKE) -C source book-tour

run:
	$(MAKE) -C source run

stop:
	$(MAKE) -C source stop

check: need-check ears-check spec-check app-check

clean:
	rm -rf renders
	$(MAKE) -C book clean
	$(MAKE) -C source clean
