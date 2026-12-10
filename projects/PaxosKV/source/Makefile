# Requirement refs: paxos_kv.visible_behavior; spec/runtime.json; actor:Runtime.
.PHONY: build run serve stop test check events clean clean-data
GO ?= $(if $(wildcard ../../../.toolchains/go/bin/go),$(abspath ../../../.toolchains/go/bin/go),go)
PORT ?= 8082
export GOCACHE := $(abspath ../.cache/go-build)
export GOMODCACHE := $(abspath ../.cache/go-mod)
BINARY := ../.cache/paxos-kv
# make run writes LeanFM event lines to ../events/events.log; DEBUG=0 writes none
DEBUG ?= 1

build:
	@mkdir -p ../.cache
	$(GO) build -o $(BINARY) ./cmd/paxos-kv

# Foreground: three replicas (kv-0..kv-2) and three web apps (web-0..web-2) on 127.0.0.1:$(PORT) and the two ports after it.
run: build
	@DEBUG=$(DEBUG) PAXOS_WEB_PORT=$(PORT) python3 $(abspath runtime.py) run
serve: run

stop:
	python3 $(abspath runtime.py) stop

test:
	$(GO) vet ./...
	$(GO) test -race ./...

check: build test

# A run of four writes as LeanFM event lines (web tier and replicas), for make log-check.
events:
	@mkdir -p ../.cache
	PAXOSKV_EVENTS=$(abspath ../.cache/events.log) $(GO) test -count=1 -run TestWriteLogForQuorumWrite ./internal/paxos

clean:
	$(RM) $(BINARY)

# Durable replica state survives restarts; this deletes it.
clean-data:
	$(RM) -r ../.cache/data ../events
