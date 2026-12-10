# IslandUploads project: its specification checked, its OpenSpec's EARS kept, and its book.
# Requires the LeanFM installation two directories up (`make build` there).
LEANFM := $(abspath ../..)
# the targets every LeanFM project answers, each checking its programs first (make help)
include $(LEANFM)/mk/project.mk
ARTIFACTS := check book

.PHONY: all check spec-check log-check book clean

# Canonical LeanFM project check: compiles spec/Requirements.lean and spec/Implementation.lean in the
# sandbox, validates both and the proto, and derives spec/tasks.json.
spec-check:
	cd $(LEANFM) && python3 scripts/spec_check.py $(CURDIR) \
	  Project.Requirements.requirements Project.Implementation.implementation

# the simulated log (scripts/busy_log.py) follows Upload and Process, checked by LeanFM's session_conform
log-check:
	python3 -I scripts/log_check.py

check: need-check ears-check spec-check log-check

book: need-book
	cd book && pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null && echo "wrote book/main.pdf"

clean:
	rm -f book/*.aux book/*.log book/*.out book/*.toc
