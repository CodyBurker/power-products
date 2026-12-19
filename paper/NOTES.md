# paper/ — log of the PAPER agent (sprint 2, 2026-12-19/20)

Files: `power_products.tex` (source), `power_products.pdf` (built, committed), `Makefile`,
`checks/*.py` (referee checks, untrusted discovery aids, NOT proofs).

Labels as in `research/binary_final/AGENT_RULES.md`: LEAN, TESTED, PAPER, OPEN.

## Log
- 2026-12-19 22:30 UTC: skeleton + Sections 1-2 (intro, reduction, n = 12 worked example).
  `checks/params.py` checks every constant of Sections 5-6 in closed form for all n in
  [4096, 10^6]: 0 failures, max |J| = 11 (TESTED).

## Environment
- No TikZ/pgf, cleveref, enumitem in the local TeX installation. Figures use the LaTeX
  `picture` environment (in the source, no external files).

## Gaps, doubts and differences found (referee notes)
(see the list at the end of the file; updated as sections are written)
