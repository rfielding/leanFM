# Requirement refs: goserver; spec/runtime.json; durable local launch contract.
.PHONY: web build run serve stop test check turn-log request-log book-tour clean
GO ?= $(if $(wildcard ../../../.toolchains/go/bin/go),$(abspath ../../../.toolchains/go/bin/go),go)
PORT ?= 8081
export GOCACHE := $(abspath ../.cache/go-build)
export GOMODCACHE := $(abspath ../.cache/go-mod)
BINARY := ../.cache/goserver
# The browser app: React + TypeScript in web/, built into cmd/demo/static/app/ and embedded by Go.
web:
	@test -d web/node_modules || (cd web && npm ci --no-audit --no-fund)
	cd web && npm run check && npm run build && npm run check:bundle
build: web
	@mkdir -p ../.cache
	$(GO) build -o $(BINARY) ./cmd/demo
# a developer's run writes the LeanFM event log; DEBUG=0 make run does not (selfhost.project.logs)
DEBUG ?= 1
run: build
	@DEBUG=$(DEBUG) GOSERVER_PORT=$(PORT) python3 $(abspath runtime.py) run
serve: run
stop:
	python3 $(abspath runtime.py) stop
test:
	$(GO) test -race ./...
check: build test
# writes a bot game's event log to OUT (replacing it), for the project's make log-check
turn-log:
	$(GO) test -run '^TestWriteTurnLogForLogCheck$$' -count=1 . -args -turnlog="$(OUT)" >/dev/null
request-log:
	$(GO) test -run '^TestWriteRequestLogForLogCheck$$' -count=1 . -args -requestlog="$(OUT)" >/dev/null
book-tour: build
	python3 book_tour.py
clean:
	$(RM) $(BINARY)
	$(RM) -r cmd/demo/static/app
