# Agent A log — local tile rearrangements (branch exp/beauty-a)

## 2026-12-19 — round 1, geometry of heights

Read RULES, MISSION §1–§6, STATE, elegant-induction LOG/atoms.py/doubling.py, and the forwarded
FOUNDATIONS of Agent F (items 1, 3, 5 agree with what follows).

**TESTED (`heights.py`, all even N ≤ 65536, 0 failures).** Count every odd k ≤ N as a column of
height L(k) = ⌊log2(N/k)⌋ + 1 (heights 1, 2 = exponent cells, ≥ 3 = base columns, k = 1 = column 1).
Then, as count vectors H(N) over heights:
* doubling: H(2N) = 2H(N) + Σ_{j ∈ bits(N)} (e_j − 2e_{j+1} + e_{j+2});
* plus two: H(N+2) = H(N) + e_1 + (e_{v+1} − e_v), v = v2(N+2) (one column gains one cell, a new
  height-1 column k = N+1 appears). Hence H(2N+2) = H(2N) + e_2: the odd transition adds one
  exponent column {N+1, 2N+2} and changes no base column (agrees with F item 1).
One rule (j+1, j+1) → (j, j+2) per set bit covers everything: bits 0–2 are the exponent/base
boundary, bits 3..t−1 the base columns, bit t the two copies of column 1.

## 2026-12-19 — exploratory greedy simulations (`sim.py`, `chain.py`, `sweep.py`)

Compressed tile model (column = (n3,n4,n5) with multiplicity; doubling multiplies counts by 2).
Greedy: corrections by direct copy-swap when possible, otherwise by flipping one "switch"
column (8: {3,5}↔{4,4}; 9: {4,5}↔{3,3,3}; 10: {3,3,4}↔{5,5}).
* Without top feeding, every chain from N0 = 3·2^k (binary 11000…) FAILS (e.g. N0 = 1536: after 5
  generations the unique tallest column is {5,5,5} at height 15). Reason: when b_{t−1} = 1 the
  unique column of height t must be corrected every generation; pair-local moves keep its atom
  count while its height grows by one per generation (NEG, see SUMMARY).
* With feeding (the fresh column made from column-1 material takes the climbing role by one
  unit transfer with a copy of the old climber): no top failures. Remaining failures of the
  ad-hoc greedy were bookkeeping artifacts (10-switch exhausted; pure-4 fresh columns).
Sweep N0 ∈ [2048, 6144] step 8, 2 seeds, 40 generations: 1010/1026 OK, 16 artifacts at height 10.
These motivated the clean scheme (`scheme.py`).

## 2026-12-19 — the clean scheme and Theorem A (`scheme.py`, `PROOF.md`)

Rules: rigid table for heights 4–9 with a bank of 8/9-switches; copy swap of a good column for
10 ≤ h ≤ t−2; at the top the fresh column F (column-1 material: x ≡ −t mod 4 three-atoms + 4-atoms,
then one 8-flip to install a 5) is fed by the old tallest column (one 3↔4 exchange) and becomes the
new tallest; the B-swap at height t−1 uses the youngest column, choosing a so that the upgraded copy
stays good. Bugs on the way: B-swap with a = 4 first made {3^x,4^(y−3),5^2}-type columns lose all
4s (fixed: choose a keeping Bup good); fresh columns without a 5 and with < 3 threes fail the
lineage (fixed by the flip).
TESTED: N0 = m·2^(k−2), m ∈ {4,5,6,7}, k = 15..23, 3 seeds, 50 generations, random 2N / 2N+2: all
OK (k ≤ 14 fails only because the fresh column is too short to be rainbow). N0 ∈ [16384, 17384]
step 8, 40 generations: 126/126 OK. Theorem A written with full proof in PROOF.md.

## 2026-12-19 — robustness check and threshold
`scheme.py` now checks (T) exactly (all top columns good, all robust except one Bup at height t−1).
`scheme.py sample 14 30 60 2000`: 2000 random N0 ∈ [2^14, 2^30), 60 generations: all OK.
With (F) forced rainbow: 1500 random N0 ∈ [2^15, 2^18), 50 generations: all OK; below t = 15 the
initial top columns cannot be robust (heights 11–14 have no rainbow packing), hence Theorem A is
stated for t ≥ 15. (An earlier exhaustive sweep N0 ∈ [16384, 65536] was killed by its timeout.)
