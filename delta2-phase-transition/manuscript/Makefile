LATEX = pdflatex
BIBTEX = bibtex
MAIN = main

.PHONY: all clean distclean

all: $(MAIN).pdf

$(MAIN).pdf: $(MAIN).tex references.bib figures/fig1_delta2_phase_diagram.png figures/fig2_same_sa_split_and_multiplier_scaling.png
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(BIBTEX) $(MAIN)
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex
	$(LATEX) -interaction=nonstopmode -halt-on-error $(MAIN).tex

clean:
	rm -f *.aux *.bbl *.blg *.fdb_latexmk *.fls *.log *.out *.synctex.gz *.toc

distclean: clean
	rm -f $(MAIN).pdf
