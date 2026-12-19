# Agent F — round 2: attacking the three-layer frame (SYNTHESIS_1 §1–§4), and forcedness

Scripts: `frame.py` (exact CP-SAT in the frame formulation, every solution re-checked against the
original statement by big-integer products), `apquad.py`, `sweep_frame.sh`; data `data/frame.txt`.
Labels as in RULES.md.

## A. The frame lemma (§1) — correct for n ≡ 0, 3; two defects in §4

**A1 (PAPER).** The frame lemma is correct as stated for n ≡ 0, 3 (mod 4): zero-sum tiles have
placement-independent D; column 1 minus the cell 1 is an ordinary column of height t (tiling it is
stronger than needed, column 1 needs no zero sum, but harmless); the cell 1 sits at level 0, so z
contributes nothing; every integer is used once because B(N) and E(N) are complementary and
|B(N)| = |E(N)| = n. Checked on real data: every CP-SAT frame solution below is converted back to
pairs and the two products are compared exactly.
Hidden constraint (T5): z is forced to be odd iff #odd(E) is odd, i.e. iff n ≡ 4, 7 (mod 8).

**A2 (NEG, PAPER; TESTED N = 28, INFEASIBLE).** §4's rule for n ≡ 2 (mod 4) — "1 is an exponent
inside a tile, nothing left out" — is **impossible for n ≡ 6 (mod 8)**. Then every element of
E ∪ {1} lies in a zero-sum tile, so #odd(E ∪ {1}) = #odd(E) + 1 must be even; but #odd(E) is even
for n ≡ 6 (mod 8) (T5 table: odd iff n ≡ 1, 2, 4, 7 mod 8). For n ≡ 2 (mod 8) the rule passes the
parity test (TESTED: N = 36, 52 OPTIMAL; N = 20 INFEASIBLE, small).
Fix: for n ≡ 6 (mod 8) drop a different cell b from the bases (b becomes an exponent), keep the pair
1^z; parity then needs [b odd] ≡ [z odd] (mod 2) — e.g. b = 2^t, the top of column 1, and z even.

**A3 (NEG, PAPER + exhaustive scan).** §4's rule for n ≡ 1 (mod 4) — the column p of the square
p² carries "one tile a + 2e = b + c on three cells" — needs a column p of height 3 or ≥ 6 (heights
4 and 5 have no composition containing a 3). For p² ∈ (N/4, N], N/p ∈ [√N, 2√N), so all
candidate squares have column height 4 or 5 for **34 values N ∈ {10, 42, 58, 66, 74, …, 346}**
(n ≡ 1 mod 4); for N ≥ 354 a good square always exists. Fix: allow the special piece to have 3, 4
or 5 cells (sum −2e): then N = 42, 58 are OPTIMAL (`frame.py --spec345`).
**A4 (PAPER).** The special piece of n ≡ 1 is not zero-sum, so its D is NOT placement-independent:
moving it up one level changes D by −2·(signed e). The frame's separation (C)/(L) fails for that one
piece: its level in column p is part of the data (one extra integer degree of freedom, harmless).
Parity for n ≡ 1: 1 + [z odd] + [e odd] ≡ #odd(E) (mod 2) (p² is odd) — always satisfiable.

**A5 (TESTED, exact CP-SAT, 90 s each, `data/frame.txt`).** Smallest N with a frame solution:
n ≡ 0: N = 24; n ≡ 1: N = 18; n ≡ 2: N = 36 (n ≡ 2 mod 8 only, A2); n ≡ 3: N = 22.
Every N from 18 up (see the data file for the current range) is solved except: N = 20, 28 (n ≡ 2,
infeasible), 44 (n ≡ 6 mod 8: UNKNOWN, impossible by A2), and the A3 values without --spec345.

## B. The ladder (§2)

**B1 (TESTED, `apquad.py`; PAPER is a 3-line computation).** The AP quad {x, x+3d | x+d, x+2d} has
exactly 8 orders whose D does not depend on x: values {0, 0, ±6, ±8, ±10} for d = 2, i.e.
{0, ±3d, ±4d, ±5d}; side patterns + − − + (values ±4d, ±5d) and − + + − (0, ±3d). Two quads of step
d reach every multiple of d in [−10d, 10d] (±1 = 4 − 3, ±2 = 5 − 3). Ladder lemma: correct.
**B2 (PAPER) Why quads are forced as the coins.** A tile whose elements are x + βᵢ (a translate
family) has D independent of x iff Σ sᵢ = 0 and Σ pᵢsᵢ = 0; the first needs even size with balanced
signs, so **size 4 is the smallest translation-invariant ("coin") tile**, and its sign-by-position
pattern must be + − − + or − + + − (the only balanced 4-patterns with Σ p s = 0). Triples can never
give D = 0 (T4). So the AP quad is the minimal steerable tile; nothing smaller exists.
**B3 (capacity, PAPER).** The ladder needs ≈ 2 log₂(N/10) quads of large odd numbers only (step
d ≤ N/10, x ∈ (N/2, N − 3d]); it never touches the small exponents S = odd ∩ (N/4, N/2], so it
does not compete with the triples (each triple needs ≥ 1 element of S, T9; |S| ≈ N/8 ≥ p ≈ 0.0823 N).
Evens: each triple has exactly 1 even, each five 1 or 3; p + q ≈ 0.1 N ≤ N/8 evens: compatible, with
≈ 0.025 N evens left for (2,2)/(0,4) quads or (2,3) fives.
