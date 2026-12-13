TECTONIC ?= tectonic
SOURCES := main.tex notation.tex references.tex $(wildcard sections/*.tex)

.PHONY: pdf

pdf: main.pdf

main.pdf: $(SOURCES)
	$(TECTONIC) main.tex
