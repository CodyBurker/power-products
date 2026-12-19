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
