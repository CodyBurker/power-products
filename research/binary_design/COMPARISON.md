# Design L against E1's design (2026-12-07)

E1 = `research/elegant/uniform.py` + `absorb.py` as of branch `exp/elegant-proof` (families
T1 {3a | a, 2a}, T2 {s+s′ | s, s′} with gap h, F {y, y+4 | x, x+2, 2(y−x)+2}). I have not read
E1's later closed-form table on `exp/binary-e1layout`, so the E1 column describes the earlier
state. Design L = `PROOF.md` in this directory.

## What a reader must hold in their head

**E1**
1. Binary columns and the reduction to (Z) + (D).
2. T1: homogeneous triples on a ∈ (N/4, N/3]; they take the multiples of 3 in (3N/4, N].
3. T2: sums of two elements of S ∩ (N/3, N/2] at index distance h = m − t2 (h even).
4. F: fives with y ≡ 1 (mod 6) descending from N, so that (y, y+4) avoids T1's multiples of 3.
5. The free set after T1, T2, F: runs with period 6 near the top, found by scanning.
6. Dominoes → quads and sixes; column 1 takes the rest.
7. Absorber: coin squares 1 and 2 found by scanning a window; coin-4 quads; T2 constant
   size; T1 sizes spread over (N/4, N/3]; completeness was only tested.

**Design L**
1. Binary columns and the reduction to (Z) + (D).
2. One core relation s + v = b, used as {s, v | b} (run A) and {s, b | v} (run C); each run is
   three intervals with affine formulas.
3. A five is an A-core with sum off by 2 plus one domino.
4. Dominoes → sixes (windows of 8 integers) and quads; six named free intervals and one hole;
   column 1 takes the rest.
5. Absorber as a chain of levels: 1, 2, 4; 8; 16; c equal triples of size 4c; the rest.

## Exceptional cases

| case | E1 | Design L |
|---|---|---|
| n ≡ 2 (mod 4) | exponent 1 is junk | exponent 1 is junk |
| n ≡ 1 (mod 4) | 3j ghost groups (two coupled quads); later replaced by the square gadget with j = 3b | square gadget (p²)^e = p^(2e); e, 2e at ends of runs; p² one hole in M′ |
| N mod 3, mod 6 | positions of T1 and F depend on them | not used |
| N mod 8 | enters through σ, τ | enters through σ, τ only (same statements, different constants) |
| small n | n < 401 fails (tested), no proved threshold | proved from n = 4096; version 1 had no failure for n ≥ 1094 (TESTED) |

## Lean provability

| aspect | E1 | Design L |
|---|---|---|
| membership / disjointness | intervals plus residues mod 3, 6; multiplicative maps a ↦ 2a, 3a | intervals plus parity; all formulas affine: `omega` |
| coverage | not stated in closed form in the version I read | three chains of adjacent intervals (PROOF.md §3) |
| counts needed | exact numbers of T2 and F from m, T1 | upper/lower bounds from three dyadic intervals |
| absorber hypotheses | tested completeness | explicit: 1, 2, 4, K₈ ≥ (17N/64 − 115)/8 eights, c or c−1 items of size 4c, rest ≤ (L₁−1)N |
| already kernel-checked | not checked by me | I1–I6, chain inequalities, (T), core of Lemma 5 (`Ineq.lean`); the ten atoms (`Atoms.lean`) |

## Recommendation

Adopt Design L. It has fewer ideas (one core relation instead of three unrelated families), no
residues beyond mod 4, no scanning, and every layout fact is a linear inequality. Its cost: the
free set has a hole and up to seven runs, so the junk bound is 12 against 13 cells at N = 8192;
that margin is exact bookkeeping, not slack, and should be formalised early.
