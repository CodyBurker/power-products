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

## 2026-12-19 ~23:45 UTC — doubling chain 32→64→128→256; "one rule doubles the whole grid"

- `checks/running_example.py` (≈3 min; output `running_example.out`): a binary design at N = 32
  (n = 16) and three doublings to N = 64, 128, 256, each obtained by: split every tile of every
  column k ≥ 3 (S2) into two columns of the same length; the 2(t+1) children of the column-1
  exponents fill the new column 1 (t+2 cells) and the new column 3 (t cells, chosen zero-sum);
  torque rebalanced by sign choice (DP). Every design verified by exact big-integer products.
  Needed a DFS: a column-1 content of only odd numbers kills the next odd-length column 3.
- **U1 (TESTED all even N < 2^14, `checks/grid_split.py`; proof is a short floor computation,
  not yet written):** Φ(2^i·m) = {2^i(2m−1), 2^i(2m+1)} (m odd) — keep the power of two, split
  the odd part — maps {1..N}×{±} injectively onto {1..2N} up to exactly one missing number and
  one number > 2N per *run of consecutive 1-bits* of N. On exponents Φ is S1; on bases it sends
  column k to columns 2k−1, 2k+1 cell by cell (same positions). For N = 2^t: missing {2N},
  extra {3N}. (`checks/column_split.py`: with this natural pairing a child column is one cell
  longer/shorter only once per run of 1-bits — the S3 per-bit corrections telescope along runs.)
- Consequence (PAPER, one line): if each cell's two children sit at the same position with the
  same sign, the torque is exactly 4·D(N) — no translation invariance needed, column-1 singles
  included. The cell-wise doubled design fails only at (a) the run-of-ones boundary cells and
  (b) column 3 = child of column 1, which falls under the zero-sum rule.

## 2026-12-20 ~00:30 UTC — round-1 deliverables complete

- U1 proof written (`U1_GRID_DOUBLING.md`, PAPER) and the exact per-level boundary formula
  TESTED for every N in [1, 2^13) (odd N included).
- `checks/plus_two.py`: for N ≡ 0 (mod 8), E(2N+2) = split(E(N)) ⊔ {2N+1, 2N+2} (TESTED N ≤ 6000);
  patterns for N ≡ 2, 4, 6 recorded.
- PAPER (two cases): at N = 32, if every column incl. column 1 is tiled by zero-sum tiles, the
  doubled inventory ({3⁸,4²} or {6²,4²,3⁴}) cannot fill heights {7,5,4,4,3,3,3,3}: pure re-packing
  needs flexible columns.
- EXPLAINER_BASELINE.md, EXPLAINABILITY_AUDIT.md (with WISH 1–6), REVIEW_PROTOCOL.md,
  REVIEW_FINDINGS.md (F1–F7), SUMMARY.md.

## 2026-12-20 — round 2 (orchestrator's tasks: review B, A, SYNTHESIS_1; worked example; storyboard; scores)

- B's Theorem 2 (with discard): staircase proof re-derived, complete and self-contained (uses only
  heights ≥ 3 and the congruence); re-tested on 725 non-binary height multisets, 0 mismatches
  (`checks/r2/packing_review.py`). GAP: "discard"/"4-tiles are free" is not arithmetic: 666 of
  1398 (3-tile, 5-tile) pairs at N = 32 cannot be re-cut into two quads (`dissolve.py`); legit
  only for complete sibling families (H2) or via an exact-packing-with-surplus lemma (proposed).
- A's Theorem A: complementary to B (exact + constructive vs characterization + reserve); show B's
  clock/staircase and A's copy swap, not Theorem A's invariant.
- SYNTHESIS_1: frame lemma correct; ladder values/reach/replication correct; §2's parity remark
  understated (use C's version); §4 n ≡ 1 ghost tile is not translation-invariant (fix statement).
  At N = 64 only 4 disjoint s+v=b triples exist (need 6).
- Worked examples in the frame, exact: N = 32 (smallest found) and N = 64 (ladder does −12, +8).
- STORYBOARD.md v1 (10 scenes, obstacle → invention, honest OPEN table). Scores in REVIEW_ROUND2 §4:
  Design L 45 (C), explicit tiling ≈ 61 (B), recursive tiling ≈ 66 target (B), Tier A conditions.
