LATEX := pdflatex
# Reproducible PDFs (clause selfhost.build.reproducible): one fixed date (2026-01-01), from which
# pdfTeX also derives the document ID with the job name, so the same sources give the same bytes. Not
# the last commit's time: committing the PDF would move that date, and the next build would differ.
export SOURCE_DATE_EPOCH := 1767225600
export FORCE_SOURCE_DATE := 1
MAIN := main
DARK := main-dark
LIGHT_BUILD := main-build
DARK_BUILD := main-dark-build

.PHONY: all light dark clean

# A design rule of the book: nothing sticks out of the text block by more than 10pt
# (scripts/book_overfull_check.py names each offender). Another: no undefined references or citations. The build fails on one,
# naming it, instead of printing ?? in the PDF.
no-undefined = if grep -E "(Reference|Citation) .* undefined|There were undefined" $(1).log; then \
	echo "book: undefined reference or citation in $(1).log (listed above)" >&2; exit 1; fi

all: light dark

light:
	$(LATEX) -jobname=$(LIGHT_BUILD) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	bibtex $(LIGHT_BUILD)
	makeindex $(LIGHT_BUILD).idx
	$(LATEX) -jobname=$(LIGHT_BUILD) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(LATEX) -jobname=$(LIGHT_BUILD) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	@$(call no-undefined,$(LIGHT_BUILD))
	@python3 ../scripts/book_overfull_check.py $(LIGHT_BUILD).log
	mv $(LIGHT_BUILD).pdf $(MAIN).pdf

dark:
	$(LATEX) -jobname=$(DARK_BUILD) -interaction=nonstopmode -halt-on-error "\def\darkmode{1}\input{$(MAIN).tex}"
	bibtex $(DARK_BUILD)
	makeindex $(DARK_BUILD).idx
	$(LATEX) -jobname=$(DARK_BUILD) -interaction=nonstopmode -halt-on-error "\def\darkmode{1}\input{$(MAIN).tex}"
	$(LATEX) -jobname=$(DARK_BUILD) -interaction=nonstopmode -halt-on-error "\def\darkmode{1}\input{$(MAIN).tex}"
	@$(call no-undefined,$(DARK_BUILD))
	@python3 ../scripts/book_overfull_check.py $(DARK_BUILD).log
	mv $(DARK_BUILD).pdf $(DARK).pdf

clean:
	rm -f $(MAIN).aux $(MAIN).bcf $(MAIN).bbl $(MAIN).blg $(MAIN).idx \
		$(MAIN).ilg $(MAIN).ind $(MAIN).lof $(MAIN).log $(MAIN).lot \
		$(MAIN).out $(MAIN).run.xml $(MAIN).toc $(MAIN).pdf \
		$(DARK).aux $(DARK).bcf $(DARK).bbl $(DARK).blg $(DARK).idx \
		$(DARK).ilg $(DARK).ind $(DARK).lof $(DARK).log $(DARK).lot \
		$(DARK).out $(DARK).run.xml $(DARK).toc $(DARK).pdf
	rm -f $(LIGHT_BUILD).* $(DARK_BUILD).*
	rm -f chapters/*.aux
