LATEX := pdflatex
# Reproducible PDFs (clause selfhost.build.reproducible): one fixed date (2026-01-01), as LeanFM's book,
# so the same sources give the same bytes.
export SOURCE_DATE_EPOCH := 1767225600
export FORCE_SOURCE_DATE := 1
MAIN := main
DARK := main-dark

.PHONY: all light dark clean

all: light dark

light:
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex

dark:
	$(LATEX) -jobname=$(DARK) -interaction=nonstopmode -halt-on-error "\def\darkmode{1}\input{$(MAIN).tex}"
	$(LATEX) -jobname=$(DARK) -interaction=nonstopmode -halt-on-error "\def\darkmode{1}\input{$(MAIN).tex}"

clean:
	rm -f $(MAIN).aux $(MAIN).log $(MAIN).out $(MAIN).toc $(MAIN).pdf $(DARK).aux $(DARK).log $(DARK).out $(DARK).toc $(DARK).pdf
