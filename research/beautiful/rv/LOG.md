# Agent RV — adversarial review of the slide design (LOG)

## 2026-12-20
- Read RULES.md, MISSION_ADJUSTMENT_3 §5–§6, CL CLOSURE.md (origin/exp/beauty-cl e153b4d),
  G TILING3.md (origin/exp/beauty-g c6ad912).
- Wrote `rv_construct.py` from the text only (CL's closure.py and G's tiling3.py NOT read).
  Choices the text leaves open are marked `AMBIG(...)` in the code. First run: n = 262..269,
  1000..1007, 5398..5405 all build and verify, except n = 265, 269 (square not free; below the
  claimed range 441).
- Sweep [262, 20000] running (`data/rv_sweep_262_20000.txt`, incremental). Up to 9307: only
  failures are 14 n ≡ 1 (mod 4) in [265, 437] ("square p^2 not a free exponent").
- Closed-form thresholds (`rv_threshold.py`, every even N in [10796, 2e6]): every inequality
  holds, min margins in data/rv_threshold_10796_2e6.txt. Lemma C3 exact errors ≤ 0.56 λ.
- Brute force (`rv_brute.py`): Theorem 2 on E(N) = Z/2+Z/4 for N in [18,48]; Theorem 5 agrees
  on 416 intervals; **Theorem 3(b) is false as stated**: X = {13..23 odd} ∪ {18,22}, f = 2
  (the block hypothesis is counted before the window quad destroys the block).
- REVIEW.md drafted (findings E1, G1–G6, A1–A7, C1–C6).
- Sweep [262, 20000] complete: 19725 OK, 14 FAIL (all n ≤ 437, n ≡ 1 mod 4, square not free).
- Adversarial list (318 n to 998003): 0 failures (one restart after the process was killed by
  memory pressure from other agents' jobs; resumable driver, no n lost or duplicated).
- Random 48 n in [5398, 1e6] (seed 20261220): 0 failures.
- REVIEW.md completed; verdict: correct construction, not yet a complete PAPER proof as written
  (E1 + gaps G1–G5), all closable in about a page.
