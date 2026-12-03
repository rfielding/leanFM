# LeanFM's common project interface (clause selfhost.project.interface).
#
# A project's Makefile sets LEANFM to the LeanFM checkout and includes this file:
#
#   LEANFM := /path/to/leanFM
#   include $(LEANFM)/mk/project.mk
#
# Every project then answers the same targets: help, deps, deps-install, deps-help, check, book,
# all and clean. Each target that needs outside programs runs need-<target> first, so a missing
# program stops it before any work, named with what it is for and how to install it. Only make and
# sh are needed here: Python may be what is missing.
#
# A project lists what its targets need on top of the ones below:
#
#   DEPS_videos += ffmpeg
#   DEP_ffmpeg_test := command -v ffmpeg
#   DEP_ffmpeg_for  := the videos
#   DEP_ffmpeg_apt  := ffmpeg
#   DEP_ffmpeg_brew := ffmpeg
#   DEP_ffmpeg_run  := (commands, when no package has it)
#
# No _for, _apt, _brew or _run value may contain a single quote or a |: they are written into
# shell strings. A _test is run as written, so it may use both.
#
# ARTIFACTS lists what make all builds; one whose programs are missing is skipped and named in the
# summary (STRICT=1 makes a skip fail).

ifndef LEANFM
$(error set LEANFM to the LeanFM checkout before including mk/project.mk)
endif

COMMON_TARGETS := help deps deps-install deps-help check book all clean

# The workflow's EARS step for this project alone (selfhost.requirements.openspec.ears): make ears
# writes .kiro/specs and reports/open-questions.md from openspec/; make ears-check fails when stale
.PHONY: ears ears-check
ears: need-check
	cd $(LEANFM) && python3 -I scripts/write_ears.py --root $(CURDIR)
ears-check: need-check
	cd $(LEANFM) && python3 -I scripts/write_ears.py --root $(CURDIR) --check
ARTIFACTS ?= check book
TARGET ?= check

# what LeanFM itself provides to every project
DEPS_check += leanfm python3
DEPS_book += pdflatex
DEP_leanfm_test := test -x $(LEANFM)/.lake/build/bin/leanfm-mcp
DEP_leanfm_for := the LeanFM server, built in $(LEANFM)
DEP_leanfm_run := make -C $(LEANFM) build
DEP_python3_test := command -v python3
DEP_python3_for := the project checks
DEP_python3_apt := python3
DEP_python3_brew := python
DEP_pdflatex_test := command -v pdflatex
DEP_pdflatex_for := the book PDF
DEP_pdflatex_apt := texlive-latex-extra
DEP_pdflatex_brew := --cask mactex-no-gui

# the targets that list programs, for make deps
DEP_TARGETS = $(sort $(patsubst DEPS_%,%,$(filter DEPS_%,$(.VARIABLES))))

# one shell line per program of target $(1): prints "id|for|apt|brew|run" for each missing one
define missing_of
$(foreach d,$(DEPS_$(1)),( $(DEP_$(d)_test) ) >/dev/null 2>&1 || printf '%s|%s|%s|%s|%s\n' '$(d)' '$(DEP_$(d)_for)' '$(DEP_$(d)_apt)' '$(DEP_$(d)_brew)' '$(DEP_$(d)_run)';)
endef

# how to install one missing program, from its "id|for|apt|brew|run" line
define explain
while IFS='|' read -r id for apt brew run; do \
  printf '  - %s (%s)\n' "$$id" "$$for"; \
  [ -n "$$apt" ] && printf '      apt:      sudo apt-get install -y %s\n' "$$apt"; \
  [ -n "$$brew" ] && printf '      Homebrew: brew install %s\n' "$$brew"; \
  [ -n "$$run" ] && printf '      run:      %s\n' "$$run"; \
  true; \
done
endef

# a DEP_ value with a single quote or a | would break the shell strings it is written into: stop at
# the first one, naming it (expanded when a target runs, after the project has set its values)
values_ok = $(foreach v,$(filter DEP_%_for DEP_%_apt DEP_%_brew DEP_%_run,$(.VARIABLES)),$(if $(or $(findstring ',$($(v))),$(findstring |,$($(v)))),$(error $(v) contains a single quote or a |; mk/project.mk writes DEP_ values into shell strings, so write it without them)))

.PHONY: $(COMMON_TARGETS) need-%

need-%:
	@$(values_ok)missing="$$( $(call missing_of,$*) )"; \
	if [ -n "$$missing" ]; then \
	  echo "make $* stops before it starts: these programs are missing"; \
	  printf '%s\n' "$$missing" | $(explain); \
	  echo "Install them with: make deps-install TARGET=$*   (or make deps-help TARGET=$* for an assistant)"; \
	  exit 1; \
	fi

help:
	@echo "LeanFM project targets (the same in every LeanFM project):"
	@echo "  help          this list"
	@echo "  deps          every target's missing programs, with install commands (exit 1 when any is missing)"
	@echo "  deps-install  install TARGET's missing programs (TARGET=$(TARGET)); prints each command first"
	@echo "  deps-help     write .cache/deps/prompt.md for an assistant (AGENT=claude runs it)"
	@echo "  check         the project's checks: its specs over its protocol"
	@echo "  ears          write the EARS (.kiro/specs) and open questions from openspec/; ears-check checks them"
	@echo "  book          the book's PDF"
	@echo "  all           $(ARTIFACTS), skipping any whose programs are missing (STRICT=1 fails instead)"
	@echo "  clean         remove what the targets built"

deps:
	@$(values_ok)bad=0; \
	$(foreach t,$(DEP_TARGETS),missing="$$( $(call missing_of,$(t)) )"; \
	if [ -n "$$missing" ]; then echo "$(t): missing"; printf '%s\n' "$$missing" | $(explain); bad=1; else echo "$(t): ok"; fi;) \
	exit $$bad

deps-install:
	@$(values_ok)missing="$$( $(call missing_of,$(TARGET)) )"; \
	if [ -z "$$missing" ]; then echo "$(TARGET): nothing is missing"; exit 0; fi; \
	apts="$$(printf '%s\n' "$$missing" | cut -d'|' -f3 | tr '\n' ' ' | xargs)"; \
	brews="$$(printf '%s\n' "$$missing" | cut -d'|' -f4 | tr '\n' ' ' | xargs)"; \
	runs="$$(printf '%s\n' "$$missing" | cut -d'|' -f5 | grep -v '^$$' || true)"; \
	if command -v apt-get >/dev/null 2>&1 && [ -n "$$apts" ]; then \
	  echo "+ sudo apt-get install -y $$apts"; sudo apt-get install -y $$apts || exit 1; \
	elif command -v brew >/dev/null 2>&1 && [ -n "$$brews" ]; then \
	  echo "+ brew install $$brews"; brew install $$brews || exit 1; \
	fi; \
	if [ -n "$$runs" ]; then printf '%s\n' "$$runs" | while IFS= read -r c; do echo "+ $$c"; sh -c "$$c" || exit 1; done || exit 1; fi; \
	$(MAKE) --no-print-directory need-$(TARGET) && echo "$(TARGET): everything it needs is present"

deps-help:
	@$(values_ok)mkdir -p .cache/deps; \
	missing="$$( $(call missing_of,$(TARGET)) )"; \
	if [ -z "$$missing" ]; then echo "$(TARGET): nothing is missing"; exit 0; fi; \
	{ echo "# Install what make $(TARGET) needs in $(CURDIR)"; echo; \
	  echo "These programs are missing:"; printf '%s\n' "$$missing" | $(explain); echo; \
	  echo "This machine: $$(uname -a)"; [ -f /etc/os-release ] && sed -n 's/^PRETTY_NAME=//p' /etc/os-release; echo; \
	  echo "Install only what is missing. Ask before any command that needs sudo."; \
	  echo "Finish by running: make need-$(TARGET)"; } > .cache/deps/prompt.md; \
	echo "wrote .cache/deps/prompt.md"; \
	if [ -n "$(AGENT)" ]; then $(AGENT) "$$(cat .cache/deps/prompt.md)"; fi

# make all: each artifact whose programs are present is built; the others are skipped and named
all:
	@built=""; skipped=""; \
	for a in $(ARTIFACTS); do \
	  out="$$($(MAKE) --no-print-directory -s need-$$a 2>&1)"; \
	  if [ -z "$$out" ]; then \
	    $(MAKE) --no-print-directory $$a || exit 1; built="$$built $$a"; \
	  elif printf '%s\n' "$$out" | grep -q "stops before it starts: these programs are missing"; then \
	    skipped="$$skipped $$a"; echo "skipped $$a, since these programs are missing:"; \
	    printf '%s\n' "$$out" | grep '^  '; \
	  else \
	    echo "make all: checking what $$a needs failed, which is not a missing program:"; printf '%s\n' "$$out"; exit 1; \
	  fi; \
	done; \
	echo "make all: built:$${built:- nothing}; skipped:$${skipped:- nothing}"; \
	if [ -n "$$skipped" ]; then echo "install what a skipped artifact needs with make deps-install TARGET=<artifact>"; fi; \
	if [ -n "$$skipped" ] && [ "$(STRICT)" = "1" ]; then exit 1; fi
