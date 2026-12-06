# SCORECARD — odd-column families (E2), 2026-12-06

## Best candidate: ONE affine run covers all odd columns (L odd ≥ 5)

Pools (after the L = 3 rule): O = odd ∩ (N/2, N], V' = {16m ± 2} ∩ (N/2, N].
Relation y = x + 8m; steps (x, y, m) += (8, −8, −2).
* D5: {y, y+4 | x, x+2, 16m+2}, {y+2, y+6 | x+4, x+6, 16m−2}
* D7: {y, y+2, z+2 | x, x+2, z, 16m+2}, {y+4, y+6, z+4 | x+4, x+6, z+6, 16m−2}
  (= 5-core with imbalance ∓2 + one free domino; same relation as D5).
Run = J₇ D7-steps then J₅ D5-steps; z-quads right after the x-run. Uses exactly: odd numbers of
[x₀, x₀ + 8(J₅ + 2J₇)), odd numbers of [y₀ − 8(J−1), y₀ + 6], pairs P_{m₀−2j}, j < J.
x₀ = least odd > N/2 plus 8, m₀ = ⌊(N − 14 − x₀)/8⌋; valid when 64J + 64 < N (N ≥ 1024 on paper,
tested N ≥ 320). Leftover O is a union of aligned dominoes; leftover V' a union of whole pairs.

| item | count |
|---|---|
| essential ideas | 2 (shared relation y = x + 8m; 7 = imbalanced 5-core + free domino) |
| families | 2 (D5, D7), one run |
| boundary patterns | 2 half steps (lone A5 / lone A7 when T₅ / T₇ odd; ≤ 4 singles to column 1) |
| constants | margins 8 (bottom/top), condition 64J + 64 < N |
| 2-adic defect | 5-groups 0 (identity); 7-groups ≤ 16J + 40 < N/4 + 24 |
| est. length | ~1 page paper + OddRun.lean (~400 lines) |

Status: LEAN (OddRun.lean; final re-check pending, see LOG), PAPER counting bound, TESTED
N 320..60000 (odd_run.py), classification TESTED (classify.py).

## Dead ends
* Parity flips of an L ≥ 11 column to fix odd T₅ (needs N ≥ 3072) — replaced by half steps.
* Exact defect 0 for 7-groups: impossible with odd z in this family (LOG).
* Single 5-groups from whole dominoes {y, y+2 | x, x+2, v}: v ≡ 0 mod 4, impossible.
