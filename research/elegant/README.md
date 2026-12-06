# Exploratory line: an elegant proof (branch `exp/elegant-proof`)

Goal: look for a substantially simpler proof of the Power Products conjecture than M1–M3.
Files: `ideas.md` (hypotheses), `results.md` (established facts, counterexamples),
`proof_draft.md` (strongest argument), scripts and Lean scratch in this directory.
Labels: CONJ (conjectural), TESTED (computationally tested, range given), PAPER (argued on paper),
LEAN (certified in Lean, file named).

## Current status (2026-12-06, latest)

**Main idea: the binary design** (`ideas.md` §1, `proof_draft.md`). Use only the prime 2:
the bases are the numbers whose odd part is ≤ N/4 (N = 2n) — exactly n of them for n ≡ 0, 3
(mod 4), with a one-element fix otherwise (R1, R3). Equality of the products then reduces to
(Z) a zero signed exponent sum in every odd column k·2^i and (D) one global 2-adic balance —
**LEAN** (`Binary.lean`, `column_design_balanced`, standard axioms). The conjecture becomes a
purely additive zero-sum partition problem on two arithmetic progressions of exponents.

* Explicit families cover almost everything (L = 3 local triples, double 5- and 7-gadgets,
  6-groups, domino 4-blocks); a small repair window handles boundaries (R4, R7).
* TESTED: binary designs found and checked for every n from 10 to 1189 (first pass, ~95% at
  seed 0, failures retried with other seeds — see `data/families_*.log`), big-integer checked up
  to n = 400. n = 9 is outside the scheme (no 3j); n ≤ 8 are certificates anyway.
* Remaining obstacle for a *proof* for all n ≥ n₁ (n₁ ≈ 10): replace the repair window by a fixed
  finite list of boundary patterns (depending on N mod a power of 2) and prove the run bookkeeping
  (`proof_draft.md` §4). The families are affine, so this is interval arithmetic, not number theory.

**Relevance to M4 (finite range 1001..8461).** Even before a proof, a binary-design certificate is
checked by `column_design_balanced` with *linear* sums only (column sums and Σ i·e of size ~n·N),
no big-integer powers. **LEAN**: `certs/Bin1000.lean` (n = 1000, ~6 s) and `certs/Bin8000.lean`
(n = 8000, ~37 s) check `Nonempty (Solution n)` via `designOK_balanced` + `fastPermCheck`,
axioms propext, Classical.choice, Quot.sound only. Generator: `emit_lean.py n out.lean`
(n ≢ 1 mod 4 so far; n ≡ 1 needs the extra base 3j in the certificate format).
And the explicit families make a uniform-in-n construction (direction 6) plausible.

Negative results (N1–N3): local extension Solution(n) → Solution(n+k), interval induction and
doubling induction all fail for density reasons; the binary scheme is *exactly critical*
(base density exactly 1/2), and odd column lengths force "ratio 3/2" exchanges.
