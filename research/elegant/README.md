# Exploratory line: an elegant proof (branch `exp/elegant-proof`)

Goal: look for a substantially simpler proof of the Power Products conjecture than M1–M3.
Files: `ideas.md` (hypotheses), `results.md` (established facts, counterexamples),
`proof_draft.md` (strongest argument), scripts and Lean scratch in this directory.
Labels: CONJ (conjectural), TESTED (computationally tested, range given), PAPER (argued on paper),
LEAN (certified in Lean, file named).

## Current status (2026-12-06)

Main idea under test: **the binary design** (`ideas.md` §1). Use only the prime 2:
bases are exactly the numbers whose odd part is ≤ N/4 (N = 2n). This set has exactly n elements
for n ≡ 0, 3 (mod 4) and n ∓ 1 otherwise (TESTED n ≤ 3999; PAPER proof in `results.md`), and the
whole conjecture becomes a purely additive design problem on the exponents (zero-sum groups per
odd column + one global 2-adic balance). No 3-, 5-, 7-smooth tiling, no Φ, no 4-dimensional
defect balancing.
