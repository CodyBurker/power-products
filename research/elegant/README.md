# Exploratory line: an elegant proof (branch `exp/elegant-proof`)

Goal: look for a substantially simpler proof of the Power Products conjecture than M1–M3.
Files: `ideas.md` (hypotheses), `results.md` (established facts, counterexamples),
`proof_draft.md` (strongest argument), scripts and Lean scratch in this directory.
Labels: CONJ (conjectural), TESTED (computationally tested, range given), PAPER (argued on paper),
LEAN (certified in Lean, file named).

## Current status (2026-12-06, latest)

**PARKED (coordinator decision, 2026-12-06).** The uniform proof is far off, and as a certificate
pipeline this route does not beat the one already running (which has no hard-n failures).

Lean certificate cost (whole file, single core, axioms propext / Classical.choice / Quot.sound):

| n | n mod 4 | file | time |
|---|---|---|---|
| 1000 | 0 | `certs/Bin1000.lean` | 4 s |
| 1001 | 1 | `certs/Bin1001.lean` | 5 s |
| 8000 | 0 | `certs/Bin8000.lean` | 27 s |
| 8461 | 1 | `certs/Bin8461.lean` | 32 s |

Hard n (no design at seeds 0–5): 728, 1288, 1319, 1351, 1384, 1448. n = 728 also fails with
30 seeds; the 30-seed retry of the other five was stopped at its time limit before reaching them.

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
no big-integer powers. **LEAN**: `certs/Bin{1000,1001,8000,8461}.lean` check
`Nonempty (Solution n)` via `designOK_balanced` / `designOK1_balanced` (n ≡ 1 mod 4, extra base 3j)
+ `fastPermCheck`, axioms propext, Classical.choice, Quot.sound only, in 4 s / 5 s / 27 s / 32 s
(whole file, single core, `decide +kernel`, `noncomputable def`). Generator:
`emit_lean.py n out.lean` (design search < 1 s at n = 8461). Estimated cost for all of 1001..8461:
≈ 7461 × ~17 s ≈ 35 core-hours of Lean, less if several n share one file (imports amortised).
Design search failures at seeds 0–5: 728, 1288, 1319, 1351, 1384, 1448; n = 728 also fails with 30 seeds
(systematic repair-window failure, not bad luck — needs a CP-SAT fallback with a longer timeout or a
bigger window; the others were not finished within the time limit).
And the explicit families make a uniform-in-n construction (direction 6) plausible.

Negative results (N1–N3): local extension Solution(n) → Solution(n+k), interval induction and
doubling induction all fail for density reasons; the binary scheme is *exactly critical*
(base density exactly 1/2), and odd column lengths force "ratio 3/2" exchanges.
