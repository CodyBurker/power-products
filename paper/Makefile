# Build the paper: `make` (runs pdflatex twice for references), `make checks` (Python referee
# checks, about half a minute), `make clean`.
TEX = pdflatex -interaction=nonstopmode -halt-on-error

power_products.pdf: power_products.tex
	$(TEX) power_products.tex >/dev/null
	$(TEX) power_products.tex >/dev/null
	$(TEX) power_products.tex | grep -E "Warning|Overfull|Underfull|Output written" || true

checks:
	cd checks && python3 example12.py && python3 params.py 4096 1000000 && python3 construct.py

clean:
	rm -f *.aux *.log *.out *.toc

.PHONY: checks clean
