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
# make tlc: TLC on spec/Board.tla against Lean's explore2 (requirement "TLC agrees with the board's exploration")
ARTIFACTS += tlc
TLA2TOOLS ?= $(firstword $(wildcard $(LEANFM)/.toolchains/tla2tools.jar) $(lastword $(sort $(wildcard $(HOME)/.vscode/extensions/tlaplus.vscode-ide-*/tools/tla2tools.jar))) $(LEANFM)/.toolchains/tla2tools.jar)
DEPS_tlc += leanfm python3 java tla2tools
DEP_java_test := command -v java
DEP_java_for := TLC, the TLA+ model checker
DEP_java_apt := default-jre-headless
DEP_java_brew := openjdk
DEP_tla2tools_test := test -f "$(TLA2TOOLS)"
DEP_tla2tools_for := TLC (set TLA2TOOLS to the jar)
DEP_tla2tools_run := mkdir -p $(LEANFM)/.toolchains && curl -fL -o $(LEANFM)/.toolchains/tla2tools.jar https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar

.PHONY: all check spec-check panel tlc views book app-check log-check run stop browser-check tour clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and
# spec/Implementation.lean in the sandbox, validates both and the proto,
# and derives spec/tasks.json.
spec-check:
	@# the board, specified in Lean: what a move does (spec/Board.lean), then each file as an editor
	@# elaborates it, through the project's lakefile.toml: the rules' laws proved for every board
	@# (spec/BoardProofs.lean), the engine and its checks (spec/BoardChecks.lean), the engine proved
	@# to be the rules (spec/EngineProofs.lean), the CTL properties decided (clause selfhost.book.bottom-layer)
	lake build spec.Board spec.BoardProofs spec.BoardChecks spec.EngineProofs
	@# each handled-by binding resolves and fits its message and replies (selfhost.session.handler-binding)
	cd $(LEANFM) && python3 scripts/handler_check.py $(CURDIR) spec/Session.lean spec/Board.lean spec/BoardChecks.lean
	@# the board rules in openspec/ are decided by running onPlayMove (selfhost.requirements.openspec.handler-scenarios)
	@# spec/BoardChecks.lean, joined after spec/Board.lean: the engine held to the rules, the laws, the examples
	cd $(LEANFM) && python3 scripts/scenario_check.py $(CURDIR) spec/Session.lean spec/Board.lean spec/BoardChecks.lean
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation
	@# the generated session module compiles: each indexed form declared once (selfhost.session.dependent)
	cd $(LEANFM) && lake env lean $(CURDIR)/spec/generated/Payload.lean

# the game tab's session-type panel, regenerated from spec/Session.lean and spec/Implementation.lean
# after either changes; source/cmd/demo's TestSessionPanelMatchesTheSpec fails until it is
panel:
	cd $(LEANFM) && lake env lean --run $(CURDIR)/spec/SessionPanel.lean

tlc: need-tlc
	python3 -I scripts/tlc_check.py --self-test
	python3 -I scripts/tlc_check.py $(CURDIR) $(LEANFM) "$(TLA2TOOLS)"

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

# A bot game's event log and a log of the requests answered on their own, written to .cache/log-check,
# held by LeanFM to Turn and to each request's protocol (clause selfhost.project.logs).
REQUEST_PROTOCOLS := CreateRoomP ListGamesP RoomChatP TakeSeatP SetAutopilotP ProposeMergeP RespondMergeP GameStateP PlayMoveP WatchGameP
log-check:
	$(MAKE) --no-print-directory -s -C source turn-log OUT=$(CURDIR)/.cache/log-check/events.log
	python3 -I $(LEANFM)/scripts/log_conform.py --spec $(CURDIR)/spec/GoServer.leanfm --log $(CURDIR)/.cache/log-check/events.log --protocol Turn
	$(MAKE) --no-print-directory -s -C source request-log OUT=$(CURDIR)/.cache/log-check/requests.log
	python3 -I $(LEANFM)/scripts/log_conform.py --spec $(CURDIR)/spec/GoServer.leanfm --log $(CURDIR)/.cache/log-check/requests.log $(addprefix --protocol ,$(REQUEST_PROTOCOLS))

check: need-check ears-check spec-check app-check log-check

clean:
	rm -rf renders
	$(MAKE) -C book clean
	$(MAKE) -C source clean
