SHELL := /usr/bin/env bash
# elan's Lean and Lake, so make build works in the same terminal right after ./setup.sh (selfhost.setup).
export PATH := $(HOME)/.elan/bin:$(PATH)

# One make at a time in this checkout (clause selfhost.build.lock): every run takes an exclusive lock
# on .cache/make.lock (LEANFM_MAKE_LOCK names another path) and waits for a run already holding it.
# Make's own recursive calls run with LEANFM_MAKE_LOCKED=1 and do not wait on their caller's lock.
# serve, serve-dev, run, stop and claude start or stop long-lived processes and do not hold it (serve takes it
# only while building the server binary).
LEANFM_MAKE_LOCK ?= .cache/make.lock
UNLOCKED_GOALS := serve serve-dev run stop claude
LOCK_GOALS := $(if $(LEANFM_MAKE_LOCKED),,$(if $(MAKECMDGOALS),$(filter-out $(UNLOCKED_GOALS),$(MAKECMDGOALS)),default))
ifneq ($(LOCK_GOALS),)
.NOTPARALLEL:
.PHONY: leanfm-make-lock leanfm-default $(MAKECMDGOALS)
$(if $(MAKECMDGOALS),$(MAKECMDGOALS),leanfm-default): leanfm-make-lock ; @:
leanfm-make-lock:
	@command -v flock >/dev/null || { echo "make: flock is missing (one make at a time in a checkout); run ./setup.sh"; exit 1; }
	@mkdir -p $(dir $(LEANFM_MAKE_LOCK))
	@flock -n $(LEANFM_MAKE_LOCK) true || echo "make: another make is running in this checkout; waiting for it ($(LEANFM_MAKE_LOCK))"
	@LEANFM_MAKE_LOCKED=1 flock $(LEANFM_MAKE_LOCK) $(MAKE) --no-print-directory $(MAKECMDGOALS)
else

GO_VERSION ?= 1.23.12
GO_SHA256 ?= d3847fef834e9db11bf64e3fb34db9c04db14e068eeb064f49af747010454f90
GO_ARCHIVE := /tmp/leanfm-go$(GO_VERSION).linux-amd64.tar.gz
LOCAL_GO := $(CURDIR)/.toolchains/go/bin/go
# Zig for Maqam's Zig port (its check skips without zig); pinned and checksum-verified like Go
ZIG_VERSION ?= 0.17.1
ZIG_SHA256 ?= 3581863e3cbcfd0fce0efc682ce7e9e93da96668a977791d356a26d2a7e9b17a
ZIG_ARCHIVE := /tmp/leanfm-zig-x86_64-linux-$(ZIG_VERSION).tar.xz
LOCAL_ZIG := $(CURDIR)/.toolchains/zig/zig
export PATH := $(CURDIR)/.toolchains/go/bin:$(PATH)
export GOCACHE := $(CURDIR)/.cache/go-build
export GOMODCACHE := $(CURDIR)/.cache/go-mod

HOST ?= 127.0.0.1
PORT ?= 8080
VIDEO_PYTHON ?= video/.conda/bin/python
BASE_URL := http://$(HOST):$(PORT)

.DEFAULT_GOAL := all

.PHONY: all lean build run serve claude stop check test go-toolchain zig-toolchain paxos-check tla-examples tla-examples-slow prism-examples prism-examples-slow goserver-check projects-spec-check http-check validate diagrams mdp-example-check scripts bakery-data bakery-stats book book-clean video-check video video-narrated clean

# `make` rebuilds everything: every Lean target, and the book. The book is an
# artifact make all may skip: when its programs are missing it is named with them, not failed
# (STRICT=1 fails instead), so a machine without TeX still builds LeanFM (selfhost.project.interface).
all: build lean
	@if ./setup.sh book --check --quiet >/dev/null 2>&1; then $(MAKE) --no-print-directory book; \
	else echo "skipped book, since these programs are missing:"; ./setup.sh book --check 2>&1 | grep -v '^ok'; \
	  echo "make all: built: build lean; skipped: book (install with make deps-install TARGET=book)"; \
	  [ "$(STRICT)" != "1" ]; fi

# The targets every LeanFM project answers (selfhost.project.interface; projects include
# mk/project.mk), here from LeanFM's own list, LeanFM/Deps.lean, through ./setup.sh.
.PHONY: help deps deps-install deps-help
help:
	@echo "LeanFM project targets (the same in every LeanFM project):"
	@echo "  help          this list"
	@echo "  deps          every target's missing programs, with install commands (exit 1 when any is missing)"
	@echo "  deps-install  install TARGET's missing programs (TARGET=build by default; ./setup.sh TARGET)"
	@echo "  deps-help     write .cache/setup/prompt.md for an assistant (AGENT=claude runs it)"
	@echo "  check         every check of LeanFM"
	@echo "  book          the book's PDFs"
	@echo "  all           build, lean and book, skipping the book when its programs are missing (STRICT=1 fails instead)"
	@echo "  clean         remove the Lean build"
	@echo "LeanFM's own targets as well: serve, ctl-ratio, ci-clean, videos and more (see the Makefile)."

deps:
	@bad=0; for t in build book check videos tla; do \
	  if ./setup.sh $$t --check --quiet >/dev/null 2>&1; then echo "$$t: ok"; \
	  else echo "$$t: missing"; ./setup.sh $$t --check 2>&1 | grep -v '^ok'; bad=1; fi; \
	done; exit $$bad

deps-install:
	./setup.sh $(or $(TARGET),build)

deps-help:
	@bash scripts/setup_help.sh "$(or $(TARGET),build)" "$(AGENT)"

# A target's outside programs are checked before its first step (selfhost.setup): it stops naming
# what is missing, instead of failing deep inside a build.
needs-%:
	@./setup.sh $* --check --quiet

# What is missing, as a prompt for whatever assistant you use; AGENT=claude (or codex, ...) runs one.
.PHONY: setup-help
setup-help:
	@bash scripts/setup_help.sh "$(or $(TARGET),build)" "$(AGENT)"

build: needs-build
	@python3 scripts/invalidate_include_str.py
	lake build leanfm-server leanfm-mcp LeanFM

# Every Lean library module and executable, not just the server's imports.
lean: build
	lake build LeanFM leanfm leanfm-server leanfm-diagrams leanfm-validate

run:
	lake exe leanfm

serve:
	@mkdir -p $(dir $(LEANFM_MAKE_LOCK))
	@python3 scripts/invalidate_include_str.py
	$(if $(LEANFM_MAKE_LOCKED),,flock $(LEANFM_MAKE_LOCK)) lake build leanfm-server
	LEANFM_LAUNCHED_NS=$$(date +%s%N) .lake/build/bin/leanfm-server $(foreach p,$(PROJECTS),--project $(p))

# make serve reading the views' HTML from LeanFM/ on each request, so editing a view needs no rebuild
# (clause selfhost.mcp.session.standalone)
.PHONY: serve-dev
serve-dev:
	LEANFM_VIEW_DIR=LeanFM $(MAKE) serve

# a Lean file's proofs tactic by tactic for the proof view (clause selfhost.mcp.proof-view): elaborated
# with the file's own Lake project and toolchain, memory capped, written below that project's root
# (OUT=dir writes there instead; LAKE_ROOT=dir elaborates a file in no project with that one's packages);
# never run inside the server
PROOF_MEMORY ?= 8G
.PHONY: proof-steps
proof-steps:
	@test -n "$(FILE)" || { echo "make proof-steps FILE=path/to/File.lean [OUT=dir] [LAKE_ROOT=dir] [PROOF_MEMORY=8G]"; exit 1; }
	python3 -I scripts/proof_steps.py "$(FILE)" "$(OUT)" --memory=$(PROOF_MEMORY) --lake="$(LAKE_ROOT)"

claude:
	bash scripts/claude.sh

stop:
	@pid="$$(ss -ltnp 2>/dev/null | rg ':$(PORT)' | sed -n 's/.*pid=\([0-9][0-9]*\).*/\1/p' | head -n 1)"; \
	if [[ -n "$$pid" ]]; then \
	  kill "$$pid"; \
	  echo "stopped leanfm-server pid=$$pid"; \
	else \
	  echo "no leanfm-server listening on :$(PORT)"; \
	fi

# The long tier (clause selfhost.build.changed-tests): CI runs its steps on every push with
# make check-steps, which skips only the tool check, since CI installs just what the steps use.
CHECK_STEPS := make-lock-check env-registry-check sandbox-check build validate diagrams skeleton-check mdp-example-check paxos-check tla-examples prism-examples goserver-check projects-spec-check video-check selfhost-check spec-check-test constructors-check deps-check book-structure-check book-listings-check keepalive-check through-check ctl-tiny-check actor-shop-check ctl-oracle-check python-session-check video-channel-check log-range-check external-project-check run-log-check ctl-ratio-check project-interface-check shape-check namespace-check philosophy-check book-lean-check pipeline-check ears-check ci-fingerprint-check include-str-check
check: needs-check $(CHECK_STEPS)
.PHONY: check-steps
check-steps: $(CHECK_STEPS)

# the ratio test (selfhost.session.ctl-ratio): make ctl-ratio times the checker natively and writes
# book/generated/ctl-ratio*; make check only reads the committed result, since timings vary by machine
ctl-ratio: build
	lake build leanfm-ctl-ratio
	.lake/build/bin/leanfm-ctl-ratio
	.lake/build/bin/leanfm-ctl-ratio --modes
	.lake/build/bin/leanfm-ctl-ratio --build
	.lake/build/bin/leanfm-ctl-ratio --choices
	python3 scripts/svg_to_pdf.py book/generated/ctl-ratio-*.svg

# LeanFM's own server under concurrent load (selfhost.mcp.logic.usl): writes book/examples/leanfm-load-run.jsonl
# and book/generated/load-run-clients.tex; timings vary by machine, so make book and make check never run it
.PHONY: load-run
load-run: build
	lake build leanfm-server
	python3 -I scripts/load_run.py

# The book's own Lean package (book/lean): its generators and the modules only they use, built against
# this checkout; its scripts run from the root, as `lake -d book/lean env lean --run book/lean/X.lean`.
.PHONY: book-lean
book-lean: build
	cd book/lean && lake build

# Who reaches each declaration: the product, only the book, or nothing (reports/reach.md, scripts/reach)
.PHONY: reach
reach: build
	python3 -I scripts/reach/reach.py

# The import graph's shape: family-level tangles (strongly connected) and nested-sink levels
.PHONY: shape
shape:
	python3 -I scripts/graph_shape.py

# No tangle among LeanFM's families (selfhost.build.structure)
.PHONY: shape-check
shape-check:
	python3 -I scripts/graph_shape.py --self-test
	python3 -I scripts/graph_shape.py --check
	python3 -I scripts/layer_map.py --check

# Namespaces follow packages (selfhost.build.structure): each library module opens its directory's package
.PHONY: namespace-check philosophy-check
namespace-check:
	python3 -I scripts/namespace_check.py --self-test
	python3 -I scripts/namespace_check.py

# The pipeline runs one way: a specification before the protocol checked against it (selfhost.build.pipeline)
.PHONY: pipeline-check
pipeline-check:
	python3 -I scripts/pipeline_order_check.py --self-test
	python3 -I scripts/pipeline_order_check.py

# The workflow's EARS step, kept (selfhost.requirements.openspec.ears): make ears writes each project's
# EARS to .kiro/specs/<area>/requirements.md from its openspec/; make ears-check fails when one is stale
.PHONY: ears ears-check
ears:
	lake build leanfm-mcp
	python3 -I scripts/write_ears.py

ears-check:
	lake build leanfm-mcp
	python3 -I scripts/write_ears.py --check

# each project's OpenSpec at a glance: scenarios, proved, sorry, questions, findings (writes nothing)
.PHONY: specs-status status
# where everything stands: each project's requirements and OpenSpec, and the last CI run (writes nothing)
status:
	@lake build leanfm-mcp >/dev/null
	@python3 -I scripts/status.py

specs-status:
	@lake build leanfm-mcp >/dev/null
	@python3 -I scripts/write_ears.py --status

# The book's Lean generators elaborate against the library, without TeX (selfhost.build.changed-tests)
.PHONY: book-lean-check
book-lean-check:
	python3 -I scripts/book_lean_check.py

# The philosophy calculator, a worked example of Lean outside LeanFM's library, checked where it lives
philosophy-check:
	lake env lean examples/philosophy/Existence.lean

# The structure drawings the book shows, by sink level: the code without tests, and Session opened
.PHONY: structure-book
structure-book:
	python3 -I scripts/structure_diagram.py --shape --reduce --no-title --min-lines 300 --out book/generated/structure-shape
	python3 -I scripts/structure_diagram.py --shape --reduce --no-title --min-lines 400 --focus LeanFM.Session. --out book/generated/structure-shape-session

# The book's picture of the protocol view (book/generated/view-protocol.png), taken again when the view
# changes. Chrome draws text a little differently on each machine, so make book does not take it.
.PHONY: book-view-shot
book-view-shot: build
	python3 scripts/book_view_shot.py

# A diagram of LeanFM's Lean code by layer (book/generated/structure-*); a portion with
# make structure ARGS="--focus LeanFM.Session" or ARGS="--layer served" or ARGS="--all"
.PHONY: structure
structure:
	python3 -I scripts/structure_diagram.py $(ARGS)

# LeanFM's modules by layer: foundational, specification, served, support (reports/layers.md)
.PHONY: layers
layers:
	python3 -I scripts/layer_map.py

# every LeanFM project answers the same targets (selfhost.project.interface)
project-interface-check: build
	python3 -I scripts/project_interface_check.py

ctl-ratio-check:
	python3 -I scripts/ctl_ratio_check.py --self-test
	python3 -I scripts/ctl_ratio_check.py

mdp-example-check: book-lean
	lake -d book/lean env lean --run book/lean/StochasticUserMDPExample.lean

.PHONY: selfhost-check requirements-check
# every requirement and implementation entry converted to CTL and decided; STRICT=1 fails on sorry too
requirements-check:
	lake build leanfm-requirements-check
	.lake/build/bin/leanfm-requirements-check $(if $(STRICT),--strict,)
	.lake/build/bin/leanfm-requirements-check --files examples/orders/Requirements.leanfm examples/orders/Implementation.leanfm

selfhost-check:
	lake build LeanFM.LLMGenerated.Requirements LeanFM.LLMGenerated.SelfHostingTests LeanFM.Proofs LeanFM.Logic LeanFM.MCP
	lake env lean --run scripts/lean/ProofCheck.lean --self-test
	lake env lean --run scripts/lean/ProofCheck.lean
	lake build leanfm-requirements-check
	.lake/build/bin/leanfm-requirements-check
	lake env lean --run scripts/lean/ReviewSelfHosting.lean
	python3 -I scripts/changed_tests.py --files-exist

video-check:
	python3 scripts/validate_video_overview.py
	lake env lean video/lean-tutorial/Tour.lean
	lake env lean video/lean-tutorial/protocols/Constructs.leanfm
	lake env lean video/lean-tutorial/protocols/Lookup.leanfm
	lake env lean video/lean-programming/Constructs.lean

video: needs-videos video-check
	$(VIDEO_PYTHON) -m manim -qm --media_dir video/media --output_file leanfm-overview.mp4 video/manim_overview.py LeanFMOverview
	cp video/media/videos/manim_overview/720p30/leanfm-overview.mp4 video/leanfm-overview.mp4

video-narrated: needs-videos video-check
	$(VIDEO_PYTHON) scripts/prepare_video_narration.py
	$(MAKE) video
	$(VIDEO_PYTHON) scripts/render_video_narration.py

# The TicTacToe walkthrough (video/tictactoe): LeanFM's real answers and viewer, captured, then narrated.
.PHONY: video-tictactoe
video-tictactoe: needs-videos
	python3 video/tictactoe/capture.py
	python3 video/tictactoe/produce.py

# OpenSpec, checked (video/openspec): LeanFM's real answers over stdio, a fresh project's make check and the
# ratio test measured during the capture, then narrated (selfhost.video.openspec).
.PHONY: video-openspec
video-openspec: needs-videos build
	lake build leanfm-ctl-ratio
	python3 video/openspec/capture.py
	python3 video/openspec/produce.py

# Kiro and the requirements game (video/kiro), made as video-openspec is, from video/capturelib.py and
# video/scenes.py (selfhost.video.kiro).
.PHONY: video-kiro
video-kiro: needs-videos build
	lake build leanfm-ctl-ratio
	python3 video/kiro/capture.py
	python3 video/kiro/produce.py

# A spec video (video/spec, selfhost.video.spec): a protocol file's diagrams, requirements, gaps and a
# simulated run, narrated before any code exists; written under the project's root, never published.
.PHONY: spec-video
spec-video: needs-videos build
	@test -n "$(FILE)" || { echo "make spec-video FILE=path/to/protocol.leanfm [PROJECT=name] [SERVICE=Label:20ms,...]"; exit 1; }
	python3 video/spec/capture.py "$(FILE)" "$(or $(PROJECT),LeanFM)" "$(SERVICE)"
	$(VIDEO_PYTHON) video/spec/produce.py "$(FILE)" "$(or $(PROJECT),LeanFM)"

# Arguing in Diagrams (video/arguing): the protocol view, its numbered diagrams, a simulated run and the
# diagram tool, captured from the real view and narrated (selfhost.video.arguing).
.PHONY: video-arguing
video-arguing: needs-videos build
	python3 video/arguing/capture.py
	$(VIDEO_PYTHON) video/arguing/produce.py

# Vibecoding to Kiro, and to LeanFM (video/kiro-vs-leanfm): the same shop both ways, CTL underneath Kiro,
# captured from the real tools and narrated (selfhost.video.kiro-vs-leanfm).
.PHONY: video-kiro-vs-leanfm
video-kiro-vs-leanfm: needs-videos build
	python3 video/kiro-vs-leanfm/capture.py
	$(VIDEO_PYTHON) video/kiro-vs-leanfm/produce.py

# Bottoming out (video/bottom-out): interaction diagrams to CTL, the handler under them stepped on the
# board, TLC beside Lean's exploration, and a real game; captured from real runs and narrated
# (selfhost.video.bottom-out).
.PHONY: video-bottom-out
video-bottom-out: needs-videos needs-tla build go-toolchain
	lake build leanfm-ctl-ratio
	python3 video/bottom-out/capture.py
	$(VIDEO_PYTHON) video/bottom-out/produce.py

# Lean as a programming language (video/lean-programming): LeanFM's server from the TCP socket to an MCP
# tool, the constructs it uses, CTL over PaxosKV, and the TLA-like parts in Lean (a handler binding,
# exploreHandler beside TLC, Assume); every excerpt cut from the source and every answer from a real run.
# video/listen.py transcribes a render and flags scenes whose words were garbled or dropped; whisper is
# memory-hungry, so it runs in a capped scope
LISTEN_SCOPE := systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0
.PHONY: video-lean-programming
video-lean-programming: needs-videos needs-tla build
	lake build leanfm-requirements-check
	python3 video/lean-programming/capture.py
	$(VIDEO_PYTHON) video/lean-programming/produce.py
	$(LISTEN_SCOPE) $(VIDEO_PYTHON) video/listen.py video/lean-programming

# Lean over TLA+ (video/search-to-proof): PaxosKV's voting in TLA+ and Lean, TLC beside Lean's search on the
# same instances, Houdini, the assistant's first draft and Lean's errors, and the proof for every size
# (selfhost.video.search-to-proof)
.PHONY: video-search-to-proof
video-search-to-proof: needs-videos needs-tla build
	lake -d projects/PaxosKV build -q voting-search spec.Voting spec.VotingAxioms
	$(MAKE) -C projects/Maqam/impl/zig/source build
	python3 video/search-to-proof/capture.py
	$(VIDEO_PYTHON) video/pronounce.py video/search-to-proof
	$(VIDEO_PYTHON) video/search-to-proof/produce.py
	$(LISTEN_SCOPE) $(VIDEO_PYTHON) video/listen.py video/search-to-proof

# Minus one twelfth, finitely (video/minus-twelfth): 1 + 2 + 3 + ... said with finite partial sums, the step
# at 2n, B fixed by its own sums, the same -1/12 from Sum_S alone and as a 13-adic limit; Lean runs in the
# Mathlib project MATHLIB_PROJECT (default ~/code/lean) (selfhost.video.minus-twelfth)
.PHONY: video-minus-twelfth
video-minus-twelfth: needs-videos
	$(MAKE) -C projects/Maqam/impl/zig/source build
	python3 video/minus-twelfth/capture.py
	$(VIDEO_PYTHON) video/pronounce.py video/minus-twelfth
	$(VIDEO_PYTHON) video/minus-twelfth/produce.py
	$(LISTEN_SCOPE) $(VIDEO_PYTHON) video/listen.py video/minus-twelfth

# The book in an hour (video/book-summary): every chapter of LeanFM's book in order, its own figures and
# passages, and the answers it prints asked again of LeanFM during the capture.
.PHONY: video-book-summary
video-book-summary: needs-videos build
	lake build leanfm-requirements-check
	python3 video/book-summary/capture.py
	$(VIDEO_PYTHON) video/book-summary/produce.py
	$(LISTEN_SCOPE) $(VIDEO_PYTHON) video/listen.py video/book-summary

# The book tour (video/book-tour): real terminal steps, real LeanFM answers, local narration.
.PHONY: video-tour
video-tour: needs-videos
	cp -n examples/guinea-pigs/cage.log logs/devices.log || true
	python3 video/book-tour/capture.py
	python3 video/book-tour/fetch.py
	python3 video/book-tour/live.py 4 40
	python3 video/book-tour/produce.py

# The channel (clause selfhost.video.channel), in two steps with the owner watching between them:
# make video-episode TARGET=name builds the episode (video/NAME/episode.json, made by make video-NAME) and
# prints the upload it would send; make video-publish TARGET=name uploads that same file, unrebuilt, after
# the owner types yes (YES=1 for a script the owner runs; an agent never sets it).
.PHONY: video-episode video-publish video-channel-check
video-episode: needs-videos
	@test -n "$(TARGET)" && test -f video/$(TARGET)/episode.json || { echo "make video-episode TARGET=name: video/name/episode.json is missing"; exit 1; }
	$(MAKE) video-$(TARGET)
	python3 scripts/youtube_publish.py video/$(TARGET) --dry-run
	@echo "watch the video above, then publish it with: make video-publish TARGET=$(TARGET)"

video-publish:
	@test -n "$(TARGET)" && test -f video/$(TARGET)/episode.json || { echo "make video-publish TARGET=name: video/name/episode.json is missing"; exit 1; }
	python3 scripts/youtube_publish.py video/$(TARGET) $(if $(YES),--yes,)

video-channel-check:
	python3 video/channel.py
	python3 -I scripts/youtube_publish.py --self-test

.PHONY: kerberos-video
kerberos-video:
	$(VIDEO_PYTHON) scripts/prepare_video_narration.py --project video/kerberos
	$(VIDEO_PYTHON) -m manim -qm --media_dir video/kerberos/media --output_file kerberos.mp4 video/kerberos/scenes.py KerberosVideo
	ffmpeg -hide_banner -loglevel error -y -i video/kerberos/media/videos/scenes/720p30/kerberos.mp4 -i video/kerberos/narration.wav -map 0:v:0 -map 1:a:0 -c:v copy -c:a aac -b:a 160k -shortest video/kerberos/kerberos-narrated.mp4

# The project specification check (scripts/spec_check.py, clause selfhost.project.implementations)
# and LeanFM's HTTP request framing and admission (clause selfhost.server.mcp-only).
.PHONY: spec-check-test
spec-check-test: sandbox-check build
	python3 scripts/spec_check_test.py
	lake build LeanFM.HttpRequestTests

go-toolchain:
	@set -e; if [[ -x "$(LOCAL_GO)" ]]; then \
	  "$(LOCAL_GO)" version; \
	else \
	  mkdir -p .toolchains; \
	  curl -fsSL "https://go.dev/dl/go$(GO_VERSION).linux-amd64.tar.gz" -o "$(GO_ARCHIVE)"; \
	  echo "$(GO_SHA256)  $(GO_ARCHIVE)" | sha256sum -c -; \
	  tar -C .toolchains -xzf "$(GO_ARCHIVE)"; \
	  rm -f "$(GO_ARCHIVE)"; \
	  "$(LOCAL_GO)" version; \
	fi

zig-toolchain:
	@set -e; if [[ -x "$(LOCAL_ZIG)" ]]; then \
	  "$(LOCAL_ZIG)" version; \
	elif command -v zig >/dev/null 2>&1; then \
	  echo "zig-toolchain: zig $$(zig version) is on PATH; nothing fetched"; \
	elif [[ "$$(uname -sm)" != "Linux x86_64" ]]; then \
	  echo "zig-toolchain: the pinned archive is for Linux x86_64; install zig 0.17 for $$(uname -sm)"; exit 1; \
	elif [[ -e .toolchains/zig ]]; then \
	  echo "zig-toolchain: .toolchains/zig exists without zig in it; remove it, then run this again"; exit 1; \
	else \
	  mkdir -p .toolchains; \
	  curl -fsSL "https://ziglang.org/download/$(ZIG_VERSION)/zig-x86_64-linux-$(ZIG_VERSION).tar.xz" -o "$(ZIG_ARCHIVE)"; \
	  echo "$(ZIG_SHA256)  $(ZIG_ARCHIVE)" | sha256sum -c -; \
	  tar -C .toolchains -xJf "$(ZIG_ARCHIVE)"; \
	  mv ".toolchains/zig-x86_64-linux-$(ZIG_VERSION)" .toolchains/zig; \
	  rm -f "$(ZIG_ARCHIVE)"; \
	  "$(LOCAL_ZIG)" version; \
	fi

# The reference example project: spec check plus go vet/test.
paxos-check: build
	$(MAKE) -C projects/PaxosKV check

# GoServer's own check (its Go tests, its kept EARS, its specification), in the long tier so an app's
# tests never fail unseen (selfhost.project.logs)
goserver-check: build
	$(MAKE) -C projects/GoServer check

# IslandUploads' check, and Maqam's kept EARS, specification and, where zig is on PATH, its Zig tests
# (CI installs no Zig, and says it skipped them), so every project's specification is checked in the long tier
projects-spec-check: build
	$(MAKE) -C projects/IslandUploads check
	python3 -I scripts/write_ears.py --root projects/Maqam --check
	$(MAKE) -C projects/Maqam spec-check
	$(MAKE) -C projects/Maqam zig-check

validate: build
	@lake exe leanfm | rg 'Per-task FSM CTL checks|CTL from initial observation|AF terminal|AG capacity'
	@lake exe leanfm-validate | rg '^ok: all generated requirements'
	@lake exe leanfm-validate | rg '^ok: generated implementation plan'
	@# library tests are checked when built (a failing #guard fails the build), so this names them and costs nothing when unchanged
	@lake build LeanFM.LLMGenerated.Requirements LeanFM.LLMGenerated.Implementation LeanFM.ArtifactsTests LeanFM.ReferenceExamples.RequestTests LeanFM.ReferenceExamples.RequestImplementationTests LeanFM.ProtocolTests LeanFM.StreamStatsTests LeanFM.PopulationTests LeanFM.CharacterizationTests LeanFM.CTLTests
	@lake build LeanFM.ReferenceExamples.Request
	@lake build LeanFM.ReferenceExamples.RequestImplementation
	@lake build LeanFM.MCPHost
	@lake build leanfm-mcp-tests leanfm-logic-tests
	@.lake/build/bin/leanfm-mcp-tests
	@.lake/build/bin/leanfm-logic-tests
	@python3 scripts/roundtrip_generated_scenario.py
	@python3 scripts/reduce_bakery_events.py --output /tmp/leanfm-bakery-stats.json --tex-output /tmp/leanfm-bakery-stats.tex >/dev/null
	@cmp examples/bakery-stats.json /tmp/leanfm-bakery-stats.json
	@cmp book/generated/bakery-stats.tex /tmp/leanfm-bakery-stats.tex

bakery-data:
	python3 scripts/generate_bakery_events.py

bakery-stats:
	python3 scripts/reduce_bakery_events.py --tex-output book/generated/bakery-stats.tex

http-check:
	python3 scripts/http_smoke.py "$(BASE_URL)"

diagrams: book-lean
	lake exe leanfm-diagrams
	lake -d book/lean env lean --run book/lean/RuntimeReliabilityDiagram.lean
	lake -d book/lean env lean --run book/lean/NestedForkJoinExample.lean
	lake -d book/lean env lean --run book/lean/StochasticUserMDPExample.lean
	lake -d book/lean env lean --run book/lean/BakeryFlowExample.lean
	lake -d book/lean env lean --run book/lean/OAuthGrammarExample.lean
	lake -d book/lean env lean --run book/lean/TopologyExample.lean
	lake -d book/lean env lean --run book/lean/MCPInteractionExample.lean
	lake -d book/lean env lean --run book/lean/LogicInteractionExample.lean

scripts:
	node scripts/format_assets.js
	node scripts/embed_static_assets.js

book: needs-book lean book-lean structure-book
	lake -d book/lean env lean --run book/lean/RuntimeReliabilityDiagram.lean
	lake -d book/lean env lean --run book/lean/NestedForkJoinExample.lean
	lake -d book/lean env lean --run book/lean/StochasticUserMDPExample.lean
	lake -d book/lean env lean --run book/lean/BakeryFlowExample.lean
	lake -d book/lean env lean --run book/lean/OAuthGrammarExample.lean
	lake -d book/lean env lean --run book/lean/TopologyExample.lean
	lake -d book/lean env lean --run book/lean/MCPInteractionExample.lean
	lake -d book/lean env lean --run book/lean/LogicInteractionExample.lean
	lake -d book/lean env lean --run book/lean/NeedhamSchroeder.lean
	lake -d book/lean env lean --run book/lean/SpansChapterExample.lean
	lake -d book/lean env lean --run book/lean/InstancesChapterExample.lean
	lake -d book/lean env lean --run book/lean/LanguageChapterExample.lean
	python3 scripts/svg_to_pdf.py book/generated/lang-*.svg
	lake -d book/lean env lean --run book/lean/SlaChapterExample.lean
	lake -d book/lean env lean --run book/lean/SecretsChapterExample.lean
	lake -d book/lean env lean --run book/lean/OAuthChapterExample.lean
	python3 scripts/svg_to_pdf.py book/generated/oauth-signin-*.svg
	lake -d book/lean env lean --run book/lean/TransportChapterExample.lean
	python3 scripts/svg_to_pdf.py book/generated/transport-*.svg
	lake -d book/lean env lean --run book/lean/SessionFiles.lean examples/oauth
	lake -d book/lean env lean --run book/lean/VersionsChapterExample.lean
	lake -d book/lean build ctl-book-example
	book/lean/.lake/build/bin/ctl-book-example
	for f in book/generated/ctl-*-ts-*.dot; do dot -Tsvg "$$f" -o "$${f%.dot}.svg"; done
	python3 scripts/svg_to_pdf.py book/generated/ctl-*.svg
	lake -d book/lean build requirement-lists-example
	book/lean/.lake/build/bin/requirement-lists-example
	python3 scripts/svg_to_pdf.py book/generated/req-*.svg
	lake -d book/lean env lean --run book/lean/SignalChapterExample.lean
	python3 scripts/svg_to_pdf.py book/generated/sig-*.svg
	lake -d book/lean env lean --run book/lean/RunChapterExample.lean
	python3 scripts/svg_to_pdf.py book/generated/run-*.svg
	lake -d book/lean env lean --run book/lean/SessionExample.lean
	lake -d book/lean env lean --run book/lean/GalleryExample.lean
	python3 scripts/svg_to_pdf.py book/generated/gallery-*.svg
	python3 scripts/protocol_diagrams.py
	python3 scripts/svg_to_pdf.py book/generated/pd-*.svg
	python3 scripts/protocol_diagrams.py --check
	lake -d book/lean env lean --run book/lean/BookListingsCheck.lean
	python3 scripts/book_listing_languages.py
	$(MAKE) -C book

.PHONY: tla-toolchain tla-check
tla-toolchain:
	mkdir -p .toolchains/tla
	curl -fsSL https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar -o .toolchains/tla/tla2tools-1.7.4.jar
	echo '936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88  .toolchains/tla/tla2tools-1.7.4.jar' | sha256sum -c -

tla-check: needs-tla
	python3 scripts/check_tla_example.py

# Spectra, for the comparison of GR(1) realizability with LeanFM's requirements game (clause
# selfhost.compare.spectra): the command line release, pinned by checksum.
.PHONY: spectra-toolchain spectra-check
spectra-toolchain:
	mkdir -p .toolchains/spectra
	curl -fsSL --retry 3 https://github.com/SpectraSynthesizer/spectra-cli/releases/download/version-2023-07-04/spectra-cli.jar -o .toolchains/spectra/spectra-cli-2023-07-04.jar
	echo '7c43f990bac66ad58a022fbccdade86fbe4ccc7475b10d5654a46399100da3fc  .toolchains/spectra/spectra-cli-2023-07-04.jar' | sha256sum -c -

spectra-check: needs-spectra
	python3 scripts/check_spectra_example.py

book-clean:
	$(MAKE) -C book clean

clean:
	lake clean

.PHONY: sandbox-check
sandbox-check:
	python3 scripts/sandbox_check.py

# The session-type language compiled to CTL in one standard-library Python file, against the
# verdicts recorded from session_ctl (clause selfhost.session.python).
.PHONY: python-session-check
python-session-check:
	python3 -I python/session_ctl.py --self-test

# A second CTL checker of the six constructors, in Python, against LeanFM.CTL.label
# (clause selfhost.mcp.logic.checker).
.PHONY: ctl-oracle-check
ctl-oracle-check:
	python3 -I scripts/ctl_tiny.py --against-lean

# CTL in a page of Lean, printed in the book's chapter CTL, a Logic of the Future: it compiles, and
# its guards hold.
.PHONY: ctl-tiny-check
ctl-tiny-check:
	lake env lean book/examples/CtlTiny.lean

# The actors below PlaceOrder, by hand: bounded searches and the proof (selfhost.book.layers).
.PHONY: actor-shop-check
actor-shop-check:
	lake env lean book/examples/ActorShop.lean

# leanfm-mcp --stdio --through: a rebuild takes effect at the next request (selfhost.mcp.through).
.PHONY: through-check
through-check:
	lake build leanfm-mcp
	python3 -I scripts/through_check.py

# One static leanfm-mcp carrying LeanFM's own read-only files, for an MCP client to name as its
# server with no checkout beside it (selfhost.build.single-binary).
.PHONY: single-binary single-binary-check
single-binary:
	lake build leanfm-mcp
	lake env lean --run scripts/lean/SingleBinary.lean

single-binary-check: single-binary
	python3 -I scripts/single_binary_check.py

# HTTP keep-alive on both servers, over raw sockets (selfhost.mcp.keepalive).
.PHONY: keepalive-check
keepalive-check: build
	python3 -I scripts/keepalive_check.py

# setup.sh and README.md's install table, generated from LeanFM/Deps.lean (selfhost.setup).
.PHONY: setup-script deps-check
setup-script:
	lake build LeanFM.Deps
	lake env lean --run scripts/lean/SetupScript.lean

deps-check:
	python3 -I scripts/deps_check.py --self-test
	python3 -I scripts/deps_check.py

# The book's paragraphs and subsections stay within their bounds (selfhost.book.structure).
.PHONY: book-structure-check
book-structure-check:
	python3 -I scripts/book_structure_check.py --self-test
	python3 -I scripts/book_overfull_check.py --self-test
	python3 -I scripts/book_structure_check.py --strict

# Every listing of LeanFM text in the book passes the checker as printed (selfhost.book.listings).
# the ci-clean skip rule's fingerprint and staged-outputs check (selfhost.build.ci-clean)
# include_str inputs rebuild a module only when their content changed (selfhost.build.changed-tests)
.PHONY: include-str-check
include-str-check:
	python3 -I scripts/invalidate_include_str.py --self-test

.PHONY: ci-fingerprint-check
ci-fingerprint-check:
	python3 -I scripts/ci_fingerprint.py --self-test
	python3 -I scripts/svg_to_pdf.py --self-test

# where the long tier's time goes: each step of check, and the book, timed (selfhost.build.check-times)
.PHONY: check-times
check-times:
	python3 -I scripts/check_times.py

.PHONY: ci-clean
# CI's steps in a clean copy of the working tree: nothing built locally can hide a CI failure
ci-clean:
	bash scripts/ci_clean.sh

.PHONY: book-listings-check
book-listings-check: build book-lean
	lake -d book/lean env lean --run book/lean/BookListingsCheck.lean --self-test
	python3 scripts/book_listing_languages.py --self-test
	python3 scripts/protocol_diagrams.py --self-test
	python3 scripts/protocol_diagrams.py --check
	lake -d book/lean env lean --run book/lean/BookListingsCheck.lean
	python3 scripts/book_listing_languages.py

.PHONY: constructors-check
constructors-check:
	lake env lean examples/ConstructorsExample.lean

# The short tier: test what changed (clause selfhost.build.changed-tests); make check is the long tier.
.PHONY: test
# the short tier runs in a memory-capped scope where systemd-run --user works, so a test that grows
# without bound is stopped at TEST_MEMORY instead of the machine (selfhost.build.changed-tests);
# TEST_MEMORY=0 turns the cap off
TEST_MEMORY ?= 14G
TEST_SCOPE := $(shell [ "$(TEST_MEMORY)" != "0" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1 && echo "systemd-run --user --scope --quiet -p MemoryMax=$(TEST_MEMORY) -p MemorySwapMax=0")
test:
	@python3 scripts/invalidate_include_str.py
	python3 -I scripts/changed_tests.py --self-test
	$(TEST_SCOPE) python3 -I scripts/changed_tests.py

# Every environment variable read is in LeanFM/Env.lean (clause selfhost.env.registry).
# Logs read by line ranges: 206, 416, ETag, appends (clause selfhost.session.log-paging).
.PHONY: log-range-check
log-range-check:
	lake build leanfm-server
	python3 -I scripts/log_range_check.py

# Projects outside the checkout, named by --project (clause selfhost.project.external).
.PHONY: external-project-check
run-log-check:
	lake build leanfm-mcp
	python3 -I scripts/mcp_run_log.py

# the generated skeletons carry and check versions (selfhost.session.skeleton-versions)
.PHONY: skeleton-check
skeleton-check:
	lake build leanfm-mcp
	python3 -I scripts/skeleton_versions_check.py

external-project-check:
	lake build leanfm-server leanfm-mcp LeanFM
	python3 -I scripts/external_project_check.py

# The LeanFM-Limits header raises limits for one HTTP request (clause selfhost.mcp.limits).
.PHONY: header-limits-check
header-limits-check:
	lake build leanfm-server leanfm-mcp LeanFM
	python3 -I scripts/header_limits_check.py

.PHONY: env-registry-check
env-registry-check:
	python3 -I scripts/env_registry_check.py

# Serialized make runs (clause selfhost.build.lock): two makes at once must not overlap.
.PHONY: make-lock-check lock-probe
make-lock-check:
	python3 -I scripts/make_lock_check.py
LOCK_PROBE_LOG ?= .cache/lock-probe.log
lock-probe:
	@echo "start $$(date +%s%N)" >> $(LOCK_PROBE_LOG); sleep 2; echo "end $$(date +%s%N)" >> $(LOCK_PROBE_LOG)

endif

# The TLA+ project's examples in LeanFM.Inductive Search, compared with the TLC counts each file records (selfhost.logic.tla-examples)
tla-examples:
	$(MAKE) -C examples/tla check

# the models over 100,000 states, minutes each; in no test tier
tla-examples-slow:
	$(MAKE) -C examples/tla check-slow

# PRISM's benchmark models transliterated into LeanFM.Probabilistic (selfhost.logic.prism-examples):
# each model's counts and values compared with PRISM's and the reference values'
prism-examples:
	$(MAKE) -C examples/prism check

# the models over 100,000 states or 1,000,000 transitions; in no test tier
prism-examples-slow:
	$(MAKE) -C examples/prism check-slow
