# Agent H: summary (exposition and independent review), rounds 1–2, 2026-12-20

## Round 2 (2026-12-20): see REVIEW_ROUND2.md and STORYBOARD.md
- B's packing theorem (with discard): PAPER-correct, self-contained, uses only heights ≥ 3 and the
  congruence; re-TESTED on 725 non-binary height families. GAP for its use: discarded odd tiles
  are not re-cuttable in general (666/1398 counterexamples at N = 32); fix: exact packing with
  surplus (neutral packs {3,5}, {3⁴}, {5⁴} replace fours), or keep surpluses in sibling families.
- A's Theorem A: complementary to B, not implied; for the audience use B's clock + staircase and
  A's copy swap.
- SYNTHESIS_1: frame lemma correct; ladder correct; parity remark to be replaced by C's version;
  n ≡ 1 ghost tile not translation-invariant (state its fixed position).
- Worked example in the frame (mission §17.4): N = 64, every tile, column, D, greedy, ladder
  (−12, +8), exact product check; N = 32 smallest found.
- Scores: Design L 45 (C); explicit tiling ≈ 61 (B); recursive tiling ≈ 66 as a target (B);
  Tier A needs: one domino identity for the chain ends, forced one-move classes, clock + exact
  surplus lemma, a small base, ladder from the quad identity.

## Round 1

Branch `exp/beauty-h`, directory `research/beautiful/h/`. Statuses: LEAN, PAPER, TESTED,
CONJECTURE, OPEN, REFUTED.

## Deliverables
- `EXPLAINER_BASELINE.md`: 10-scene storyboard of the mathematics as it stands (MISSION §18
  arc), with every example re-checked; fact sheet with statuses.
- `EXPLAINABILITY_AUDIT.md`: Design L and the doubling program graded step by step; three
  explanations and the seven questions for each; scorecard (Design L: Tier C, 45/100); ideal
  storyboard; **WISH 1–6** (the statements whose proof would make the storyboard a proof).
- `REVIEW_PROTOCOL.md`: how candidates will be reviewed (re-derivation, falsification with mixed
  transitions, 12 failure modes, scoring the critical path including relocated lemmas).
- `REVIEW_FINDINGS.md`: F1–F7. No error found in the baseline; one overstatement (doubling LOG),
  one new obstruction (F2), three structural notes.
- `U1_GRID_DOUBLING.md`: the unifying lemma below.
- `checks/`: `foundations.py`, `running_example.py`, `column_split.py`, `grid_split.py`,
  `plus_two.py` with outputs `*.out`.

## Strongest results
1. **U1 (PAPER + TESTED every N < 2^13): one rule doubles the whole board.**
   Φ(2^i·m) = {2^i(2m−1), 2^i(2m+1)} (keep the height, split the odd part) maps {1..N}×{±}
   injectively onto {1..2N} up to one missing and one extra number per run of consecutive 1s of
   N, with an exact formula per level ((b_i, b_{i−1}) = (1,0): extra (2⌊N/2^i⌋+1)2^i; (0,1):
   missing (2⌊N/2^i⌋+1)2^i). S1 is U1 on exponents; S3 is U1 on column heights (the per-bit
   corrections telescope along runs; F3); S1's residue patterns are the same events at heights
   ≤ 2 (F4); the "two halves of column 1" are columns 1 and 3. Holds for every N, so
   N → 2N + 2 is Φ applied to {1..N+1}.
2. **Torque for free (PAPER, one line):** children placed in their parent's child cells with the
   parent's sign give total torque exactly 4·D(N), column-1 singles included.
3. **Cell-wise doubling defects** are only: (a) the run-of-ones cells, (b) column 3 = child of the
   free column 1 must be zero-sum.
4. **For N ≡ 0 (mod 8): E(2N+2) = split(E(N)) ⊔ {2N+1, 2N+2}** (TESTED N ≤ 6000; other
   residues listed in `checks/plus_two.out`).
5. **Running pictures (TESTED, exact):** n = 8 has 236 binary designs up to swapping sides; a
   doubling chain N = 32 → 64 → 128 → 256 by split + column-1 → column-3 handoff + sign search.
6. **Obstructions (PAPER):** F2: residue type is inherited, so an all-odd column 1 cannot seed an
   odd-height column 3; F7: pure rigid-tile re-packing already fails at N = 32 → 64.

## Candidate architecture I believe in most (for the explainer)
"Fully tiled doubling" (WISH 2): every column, column 1 included, is a stack of rigid zero-sum
bricks of sizes 3, 4, 5 with total torque 0; doubling splits each brick (S2) and the board (U1);
for N ≡ 0 (mod 8) the exponents match exactly and the torque stays 0; the only remaining task is
a **packing lemma**: the doubled brick inventory fits the new column heights, which differ by one
± pair per run of 1s. Plus WISH 4 for the +2 step (two new exponents, residue change to
n ≡ 1 mod 4). Status: CONJECTURE/OPEN. If proved with a reserve of flexible columns: Tier A
(scorecard estimate 75–80), with the caveat that WISH 4 (residues) is the likely ugly part.

## Open questions / next
- Write U1 in Lean (cheap, reusable); write the N ≡ 4, 6 (mod 8) boundary case of F4 by hand.
- Test WISH 2 computationally from a base with flexible columns (N₀ ≈ 256–1024) if no agent does.
- Await candidates from A–G for review under `REVIEW_PROTOCOL.md`.
