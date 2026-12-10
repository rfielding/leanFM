# maqam-live in Zig. Needs zig 0.17 and libasound2-dev (Linux) or the Command Line Tools (macOS);
# nothing outside this directory.
# The targets the project's scripts/compare.py measures every implementation by:
#   check   build and run every test
#   render  SESSION=... CYCLES=... RATE=... WAV=...   offline render (deterministic)
#   bench   SESSION=... SECONDS=... [NAM=...]           live audio path against a null device
ZIG ?= zig
# extra zig build options; CI gives -Dcpu=baseline so its kept build cache is valid on any runner's
# CPU (a native build's cache is keyed by the CPU it was built on); a local build stays native
ZIGFLAGS ?=
BIN := zig-out/bin/maqam-live
SESSION ?= default.mq
CYCLES ?= 1
RATE ?= 48000
WAV ?= render.wav
SECONDS ?= 10
NAM ?=

.PHONY: all build check test render bench run clean
all: build

build:
	$(ZIG) build --release $(ZIGFLAGS)

test:
	$(ZIG) build test --summary all $(ZIGFLAGS)

check: build test

render: build
	$(BIN) --render $(SESSION) --cycles $(CYCLES) --rate $(RATE) --wav $(WAV)

bench: build
	$(BIN) --bench $(SESSION) --seconds $(SECONDS) --frames 64 --rate 48000 $(if $(NAM),--nam $(NAM),) $(if $(PERIOD_LOG),--period-log $(PERIOD_LOG),)

# a developer's run writes the LeanFM event log to the project's logs/events.log; DEBUG=0 make run
# writes none, so the audio never waits on the disk unless asked (LeanFM's selfhost.project.logs)
DEBUG ?= 1
EVENT_LOG ?= $(abspath ../../../logs/events.log)
run: build
	DEBUG=$(DEBUG) MAQAM_EVENT_LOG=$(EVENT_LOG) $(BIN)

clean:
	rm -rf zig-out .zig-cache
