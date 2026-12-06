# E1 scorecard (2026-12-06, end of session)

## Current best candidate argument: search-free uniform binary design (`uniform.py` + `absorb.py`)

1. Reduction (LEAN, `Binary.lean` `column_design_balanced`): column sums (Z) + 2-adic balance (D).
2. Garbage column (PAPER, trivial): only the multiset of group sizes matters; column 1 is free in (Z),
   so once every column k ≥ 3 is filled exactly, the L1 = ⌊log₂N⌋+1 leftover elements go to column 1.
   Long columns L ≥ 6 by L mod 4: 0 → quads, 1 → triple + 6-group + quads, 2 → 6-group + quads,
   3 → triple + quads. So demand = c₃+… triples, c₅ fives, H 6-groups, Q quads.
3. Families (PAPER identities, positions TESTED): T1 {3a | a, 2a}, odd a ∈ (N/4, N/3] (homogeneous, no
   boundary at all); T2 long dominoes {s_i + s_{i+h} | s_i, s_{i+h}} in S2 = odd (N/3, N/2] with
   consecutive V-sums (h = m − t2, even); F {y, y+4 | x, x+2, 2(y−x)+2}, y ≡ 1 (mod 6) descending from N
   (complements T1's multiples of 3), x and v consecutive. Rest: dominoes → quads (two equal-difference
   dominoes) and 6-groups (2 D2 + 1 D4). n ≡ 2: base 1 is junk; n ≡ 1: extra base 3j with ghost groups.
4. (D) by the E5 absorber (LEAN in `exp/elegant-absorber`, `Absorber1D.lean` `absorber`,
   `binary_absorber`): coin 1 and coin 2 squares at the bottom of V ∩ (2N/3, N], coin-4 quads
   (dominoes i, i+2 of a run), fives at defect 0, T1 parity switch (defect a ↔ 4a).

Status: TESTED (exact permutation, all column sums, D = 0, complete defect sequence) for every
n in [401, 5098] (`data/uniform_2013_up.log`, LOG.md), and the deterministic construction never
searches. PAPER: the group identities and the reduction. Not yet written: the inequalities
(room for each run, counts) and the junk bound.

- Essential ideas: binary columns; garbage column 1; 3 affine families (one homogeneous);
  domino quads/6-groups; 2-adic absorber; 3j fix for n ≡ 1 (mod 4).
- Exceptional cases: n < n₀ (certificates). Empirical n₀ = 401; provable n₀ depends on the junk bound.
- Constants: junk ≤ 11 observed (n ≥ 401); a crude run count gives ≤ ~14, i.e. n₀ ≈ 2^13 on paper.
- Page estimate: ~6–8 pages (families + interval bookkeeping), much shorter than M3/M4.

## Open step (next agent)
1. Write the inequality proof (membership/disjointness of T1, T2, F, coins; counts t2 ≤ h,
   v-run above 2N/3, x-run above N/2) with explicit margins: all are linear in N.
2. Junk bound: count the runs of the free set (≤ 9) and couple parities (shifting the x-run by 2
   toggles both neighbouring odd runs) to prove junk ≤ L1 for N ≥ 2^9 or so; otherwise reduce runs.
3. Lean: family identities in the `colOK`/`colItem` language of E5 (trivial ring proofs), then the
   interval bookkeeping.

## Dead ends
- Fully local design: impossible (N1); quantified: odd columns need 2 S each locally, S budget is
  N/8 < N/6 (LOG).
- 6-groups of one scale never reach defect 0 (E5 N4); harmless here because the absorber only
  needs a complete sorted sequence, not small defects.
