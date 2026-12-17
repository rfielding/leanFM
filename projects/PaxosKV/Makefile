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

.PHONY: search-proof all check spec-check views book app-check log-check run stop browser-check clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and
# spec/Implementation.lean in the sandbox, validates both and the proto,
# derives spec/tasks.json, and builds spec/WriteRefines.lean, the refinement proof.
spec-check:
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation
# the leader's write handler refines a key-value store: the proof is checked by building it
	lake build -q spec.WriteRefines
# Paxos's voting agrees for every number of acceptors (selfhost.logic.search-to-proof)
	lake build -q spec.Voting spec.VotingAxioms
# the houdini tactic proves one value per ballot and stops at agreement (selfhost.logic.houdini-tactic)
	lake build -q spec.VotingHoudini

# Diagrams and SVGs derived from the requirements, written to renders/.
views: need-views
	@mkdir -p renders
	lake build -q spec.Requirements && lake env lean --run spec/Views.lean
	for f in renders/*.dot; do dot -Tpdf "$$f" -o "$${f%.dot}.pdf"; dot -Tpng "$$f" -o "$${f%.dot}.png"; done

book: need-book views
	$(MAKE) -C book

app-check:
	$(MAKE) -C source check

# A run's log follows QuorumWrite and Recovery in spec/PaxosKV.leanfm: the code is held to the protocols themselves.
log-check:
	$(MAKE) -C source events
	cd $(LEANFM) && python3 scripts/log_conform.py --spec $(CURDIR)/spec/PaxosKV.leanfm \
	  --log $(CURDIR)/.cache/events.log --protocol QuorumWrite --protocol Recovery --protocol Takeover
# each logged step of the Go leader is a step of spec/WriteRefines.lean's model, each answer its store
	lake build -q spec.WriteTrace
	lake env lean --run spec/WriteTrace.lean .cache/events.log

# Needs a running app (`make run` in another terminal).
browser-check:
	cd source && python3 browser_check.py

run:
	$(MAKE) -C source run

stop:
	$(MAKE) -C source stop

check: need-check ears-check spec-check app-check log-check

clean:
	rm -rf .cache/lean renders
	$(MAKE) -C book clean

# Paxos's voting two ways (selfhost.logic.search-to-proof): search on growing instances, then the
# proof for every instance, timed; SEARCH_LIMIT bounds the states one search lists
SEARCH_LIMIT ?= 300000
search-proof:
	lake build -q voting-search spec.Voting
	.lake/build/bin/voting-search $(SEARCH_LIMIT)
	@start=$$(date +%s%N); lake env lean spec/Voting.lean; end=$$(date +%s%N); \
	  echo; echo "Proof: spec/Voting.lean (theorem agreement, every number of acceptors, ballots and values) checked in $$(( (end - start) / 1000000 )) ms"
