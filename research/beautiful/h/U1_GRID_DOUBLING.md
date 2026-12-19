# U1 — one rule doubles the whole picture (Agent H, 2026-12-19)

Status: **PAPER** (proof below) and **TESTED** (`checks/grid_split.py`: every N in [1, 2^13),
exact boundary formula; injectivity; `checks/column_split.py`: column version, all even
N < 2^15). Not LEAN.

## Statement

Every positive integer is x = 2^i·m with m odd ("height" i, "column" m). Define

    Φ(2^i·m) = { 2^i·(2m − 1), 2^i·(2m + 1) }      (keep the height, split the odd part).

**Theorem U1.** For every N ≥ 1, Φ is injective on {1, …, N} × {±}, and its image is
{1, …, 2N} with exactly the following changes, level by level (w = ⌊N/2^i⌋, b_i the binary
digits of N, b_{−1} = 0):

* (b_i, b_{i−1}) = (1, 0): one *extra* number (2w + 1)·2^i > 2N appears;
* (b_i, b_{i−1}) = (0, 1): one number (2w + 1)·2^i ≤ 2N is *missing*;
* otherwise level i is reproduced exactly.

So there is exactly one missing and one extra number per **run of consecutive 1-digits** of N
(the extra one at the bottom digit of the run, the missing one just above its top digit).
For N = 2^t: missing {2N}, extra {3N}.

**Proof.** The odd numbers form a binary tree under m ↦ 2m ± 1: each odd m′ ≥ 1 has exactly one
odd parent (exactly one of (m′ − 1)/2, (m′ + 1)/2 is odd; for m′ = 1 it is 1). Since the height
is kept, Φ is injective. Fix a height i and put u = N/2^i; the parents are the odd m ≤ u, the
targets the odd m′ ≤ 2u. Parents form an initial segment of the odd numbers ending at M (largest
odd ≤ u), so the children are exactly the odd numbers ≤ 2M + 1. Let w = ⌊u⌋, so 2u ∈ [2w, 2w+2)
and the first binary digit after the point of u is b_{i−1} (2u ≥ 2w + 1 ⇔ b_{i−1} = 1).
If w is odd (b_i = 1): M = w, and 2M + 1 = 2w + 1 ≤ 2u ⇔ b_{i−1} = 1; the next odd number
2w + 3 > 2u. So level i is exact if b_{i−1} = 1 and has the extra child 2w + 1 if b_{i−1} = 0.
If w is even (b_i = 0): M = w − 1, children end at 2w − 1 ≤ 2u, and the targets end at 2w + 1
if b_{i−1} = 1 (one missing) and at 2w − 1 otherwise (exact). ∎

## What it unifies (for the explainer and for agents C, D)

* **S1** is U1 restricted to the exponents (columns of height ≤ 2; exponents are the cells
  2^i·m, i ≤ 1, m > N/4). The boundary patterns of S1 for N ≢ 0 (mod 8) are run-of-ones events
  at the lowest levels, where a column crosses the line between height 2 (exponents) and height
  3 (bases). Example N ≡ 2 (mod 8): the column of N/2 has parent of height 2 and is itself of
  height 3 at 2N, so N/2 and N move from exponents to bases and 2N is new; 2N + 2 is the extra.
  (Worked out by hand for N ≡ 2 (mod 8) only; N ≡ 4, 6 not yet written out — the patterns
  themselves are TESTED in `checks/foundations.py`.)
* **S3** (column heights) is U1 read column by column: column k has children 2k − 1, 2k + 1,
  and a child is one cell taller or shorter than its parent exactly at the run-of-ones events.
  With this natural pairing the S3 per-bit corrections (j+1, j+1) → (j, j+2) telescope along a
  run of ones: only the two ends of the run cost anything.
* **The top bit**: column 1 has children 1 and 3: "the two halves of column 1" of S3 are the
  columns 1 and 3 at 2N.
* **Both binary transitions are the same operation.** n → 2n is Φ applied to {1..N};
  n → 2n + 1 (N → 2N + 2) is Φ applied to {1..N+1}: the old picture plus one number N + 1,
  doubled (N + 1 is odd: its children are 2N + 1 and 2N + 3, the latter is the extra).

## Torque comes for free (PAPER, one line)

Give each child the sign of its parent and put it in the child cell of the parent's cell (same
height i). A cell (2^i k, signed exponent s·x) becomes two cells at height i carrying
s(2x + εd) and s(2x − εd): the 2-adic sum Σ height·signed exponent becomes exactly 4·D(N).
This holds for column-1 singles too, without any translation invariance. The odd-prime sums of
a column with signed sum 0 split into two zero-sum children by S2 (LEAN, `group_split`).

So the doubled design at 2N is a valid design except at
(a) the run-of-ones cells (one missing, one extra per run), and
(b) **column 3, the child of column 1**: column 1 is free, column 3 is not; the children of
column 1's content must contain a zero-sum group of the right length.
Everything else (every odd prime, the prime 2) survives doubling automatically.
