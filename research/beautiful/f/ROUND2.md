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
Every even N in [18, 160] is solved (60–90 s each) except: UNKNOWN (solver time) at N = 96, 100, 102, 118; N = 20, 28 (n ≡ 2,
infeasible), 44, 60, 76, … (n ≡ 6 mod 8: impossible by A2), and the A3 values without --spec345.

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

## C. Forcedness: "each obstacle forces the next invention" (storyboard chain)

Each step states what ANY solution / any tiled design must contain, with its assumption.
1. **Cancel every odd prime.** Simplest sufficient rule: each odd part k has zero signed exponent
   sum (Z). [choice; only n ≡ 1 mod 4 is forced to break it, step 9]
2. **A zero-sum group needs ≥ 3 numbers** (1 or 2 distinct positive numbers never cancel). Hence
   under Z only columns with ≥ 3 cells can hold bases: the bases are FORCED to be B(N) and the
   exponents E(N) = cells of the columns with ≤ 2 cells (T1). Count: exactly half (density
   1 − 1/4 − 2/8), because the smallest identity a + b = c has 3 terms.
3. **The shortest columns (3 cells) force a + b = c**, and a sum of two numbers > N/4 that stays
   ≤ N needs a summand < N/2: a **second scale** is forced (T9c). The small exponents are exactly
   twice the 3-columns (|S| = 2c₃ ± 2, T9d): the supply is critical.
4. **Columns of height 5 force a 5-term group** (5 is not 3 + something ≥ 3), with signs 3 against 2
   (T3); q ≥ #(height-5 columns) ≈ N/64. Every L ≥ 6 is a sum of 3s and 4s: no larger tile is forced.
5. **Powers of two do not cancel inside a column:** a 3-column is never 2-adically balanced,
   |D| ≥ 4, and |D| = 4 exactly for (m−2, −2m, m+2) (T4, the R4 rule, forced by minimality). So the
   2-adic sum must be cancelled ACROSS tiles: a global steering is forced.
6. **Self-cancellation cannot do it alone** (T11): if every 5- and 6-column were self-cancelling,
   ≥ N/8 + N/192 even exponents would be needed, only N/8 exist. Some tiles must carry genuine,
   steerable D.
7. **The smallest translation-invariant ("coin") tile is a quad** (B2): D independent of the
   position on the number line needs balanced signs (even size) and Σ pos·sign = 0; size 4 is
   minimal and the sign-by-position pattern is forced to be + − − + / − + + −. With an AP the
   values are {0, ±3d, ±4d, ±5d} (B1): two coins per scale make a complete purse (ladder).
8. **Parity** (T5): the zero-sum tiles hold an even number of odd exponents; when #odd(E) is odd
   (n ≡ 4, 7 mod 8 in the exact classes) one odd exponent must stay outside every tile: the pair
   1^z on the cell 1 is forced as the parity outlet.
9. **n ≡ 1 (mod 4) is one base short:** any solution must break Z, in ≥ 2 odd parts, and with
   exactly 2 they are powers of one m: the square gadget (m², m) is the minimal possibility (T2).
   In the frame its column must be tall enough (A3).
10. **n ≡ 2 (mod 4) has one base too many:** one cell must become an exponent; using the number 1
   works iff n ≡ 2 (mod 8); for n ≡ 6 (mod 8) parity forbids it (A2) and another cell (e.g. the top
   of column 1) is used.
Not forced (honest list): the ladder itself (T10: balanced designs exist without it at small N),
R4 (only minimal), the exact inventory (only B's polytope), the particular families of triples.
11. **Triples need both orientations** (checks G's §8 claim; PAPER). A triple in E has exactly one
   element of V = 2S and at least one of S; its types are s + v = b, s + b = v, s + s′ = v (b + b′ and
   v + v′ are impossible). s + v = b forces v < 3N/4, s + b = v forces v > 3N/4, so each of the first
   two types holds ≤ #V ∩ (half) ≈ N/16 triples, while the odd-height columns not served by fives
   need ≥ m − F ≈ N/12 − N/60 = N/15 > N/16 triples (margin only N/240). So one orientation is
   never enough, and the third type costs two small exponents.

## D. Compatibility across generations (the hybrid), adversarial

**D1 (PAPER) The free exponent z and parity.** In classes n ≡ 0, 3 the frame forces z odd iff
n ≡ 4, 7 (mod 8). Per transition (cells to fill at M minus cells covered by the children):
* n ≡ 0 (8) → 2n: z even, z' even; children of z = an even domino {2z−2, 2z+2}; +1 cell: one child
  can be z', the other must enter a tile (possible by re-signing one tile only if it contains a
  signed subset of sum ±(z ± 1), since adding one element u to a union of zero-sum tiles needs
  u = 2·|signed subset sum|).
* n ≡ 4 (8) → 2n: z odd, z' even: the two odd children MUST both enter tiles and an even z' must
  leave one: "two odd in, one even out" (forced by T5).
* n ≡ 3 (8) → 2n+1 (≡ 7): z even, z' odd, new 2N+1 odd: +2 cells; either z' = 2N+1 and the even
  domino is tiled, or z' is an odd exponent taken out of a tile (TESTED: both occur).
* n ≡ 7 (8) → 2n+1: z odd, z' odd, new 2N+1: three odd free elements, two of them must be tiled.
So EVERY transition re-tiles at least one child tile; no transition is "pure doubling + bookkeeping".
**D2 (TESTED, `gen.py`, exact CP-SAT; one frame solution at N, fixed split signing per tile).**
Minimal number R of child tiles dissolved so that M has a frame solution keeping all other child
tiles intact (layers T + C; layer L checked afterwards by CP-SAT with free mirroring: always OK):

| N → M | z | R arithmetic only (no packing) | R with exact packing at M |
|---|---|---|---|
| 24 → 48 | 15 (odd) | 2 | 4 (of 6) |
| 32 → 64 | 22 (even) | 1 | ≥ 3 (R ≤ 2 infeasible) |
| 40 → 80 | 25 (odd) | 2 | ≥ 5 of 10 (R ≤ 4 infeasible) |
| 48 → 96 | 26 (even) | 2 | ≥ 4 of 12 (R ≤ 3 infeasible) |
| 56 → 112 | 39 (odd) | 2 | – |
| 64 → 128 | 50 (even) | 1 | **1** (the repaired inventory (11,2) happens to be packable) |
| 22 → 46 (odd step) | 14 (even) | 2 | (the R = 2 solution is packable) |
| 30 → 62 (odd step) | 9 (odd) | 1 | – |
| 38 → 78 (odd step) | 26 (even) | 1 | – |
| 46 → 94 (odd step) | 23 (odd) | 1 | – |
| 54 → 110 (odd step) | 34 (even) | 2 | – |
| 62 → 126 (odd step) | 51 (odd) | 1 | – |

Why (exact DP, `gen.packset`): the exactly packable inventories (p, q) are single points here —
N = 24, 32, 40, 48: (1,0), (2,1), (2,1), (3,2); at 2N: (3,2), (6,1), (7,2), (10,1); doubled: (2,0),
(4,2), (4,2), (6,4). The doubled inventory misses the target by up to +4 threes / −3 fives (digit
corrections at short heights), and every extra triple costs a re-tiling.

Reading: the ARITHMETIC interface costs 1–2 tiles in all 13 transitions (both N → 2N and the odd
step N → 2N+2; R = 0 is always infeasible, as D1 proves); at small N the
GEOMETRIC interface is the expensive one — the doubled inventory is not packable at M and most
tiles must change size. This is Agent B's rigidity (|F| = 1 for N ≤ 256; reserve needed), seen in
the frame. **Collision found:** at N ≤ 64 the three mechanisms are not compatible without
re-tiling ≥ half of the tiles; the hybrid can only start above B's reserve threshold
(N₀ ≈ 1000). Layer L never caused a failure (mirroring alone balanced every case).
**D3 (adversarial check of G, TESTED).** `lite.build` (G's tiling, `tiling.py` options) re-checked by
an independent script (sympy factorisation of every base, prime-by-prime balance, permutation
check) for 34 random n in [3175, 20000]: 0 failures.
