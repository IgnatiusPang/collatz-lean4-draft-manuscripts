LATEX = pdflatex
BIBTEX = bibtex
PYTHON = python3
MAIN = main

.PHONY: all sync clean distclean

all: $(MAIN).pdf

sync:
	$(PYTHON) ../simulations/sync_lean_manuscript.py

lean_crossref_table.tex: $(MAIN).tex ../simulations/sync_lean_manuscript.py
	$(PYTHON) ../simulations/sync_lean_manuscript.py

$(MAIN).pdf: $(MAIN).tex references.bib lean_crossref_table.tex figures/fig1_delta2_phase_diagram.png figures/fig2_same_sa_split_and_multiplier_scaling.png
	$(PYTHON) ../simulations/sync_lean_manuscript.py
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(BIBTEX) $(MAIN)
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex

clean:
	rm -f *.aux *.bbl *.blg *.fdb_latexmk *.fls *.log *.out *.synctex.gz *.toc

distclean: clean
	rm -f $(MAIN).pdf
