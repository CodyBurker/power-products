# Agent H log (exposition and independent review) — branch `exp/beauty-h`

Labels as in `research/beautiful/RULES.md`. Dated entries, newest last.

## 2026-12-19 ~22:50 UTC — start

Read RULES, MISSION, STATE; baseline: elegant_induction LOG (S1–S3), elegant results R1–R8,
Design L PROOF.md v4, paper draft `paper/power_products.tex` (exp/binary-final, fe75fcb).
Plan: (1) re-verify every numerical claim I will use (`checks/`), (2) build a small complete
binary design and a doubling instance as the running picture, (3) EXPLAINER_BASELINE.md,
EXPLAINABILITY_AUDIT.md, REVIEW_PROTOCOL.md, REVIEW_FINDINGS.md.

## 2026-12-19 ~23:20 UTC — baseline facts re-verified; first running examples

- `checks/foundations.py` (exact, ~6 s): paper solutions n = 3, 4, 5, 6, 12; R1 (n ≤ 4000);
  "length ≤ 2 ⇔ k > N/4"; S1 bijection for all N ≡ 0 (mod 8) ≤ 4000 and the LOG's boundary
  patterns for N ≡ 2, 4, 6 (mod 8), all even N ≤ 4000; S2 on all 19062 zero-sum signed groups of
  size 2..5 with distinct entries ≤ 40 (none ≡ 0 mod 4); S3/H1 second-difference formula for all
  even N ≤ 8000 and all L ≥ 3; translation invariance; D₊ + D₋ = 4D on 9+14=23. All OK (TESTED).
- `checks/running_example.py`: n = 8 has 236 binary designs up to side swap (column 3 takes
  5+9=14 or 5+10=15); an n = 16 design found. **New small obstruction (PAPER, trivial):** the first
  n = 16 design found has only odd exponents in column 1; their children are all odd, and the new
  column 3 at N = 64 has length 5, so the pure top-bit repair is impossible from it (a zero-sum
  group of odd length needs an element ≡ 2 mod 4). Children inherit the type (odd ↦ odd,
  2 mod 4 ↦ 2 mod 4): the residue content of column 1 is part of any doubling invariant.
- REVIEW_PROTOCOL.md first version.
