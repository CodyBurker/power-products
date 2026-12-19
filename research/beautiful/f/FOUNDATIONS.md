# FOUNDATIONS — exact statements of S1–S3, H1–H4, R1, R3 (Agent F, 2026-12-19)

Independent re-derivation and re-check. Scripts: `foundations.py` (R1, S1 survey),
`foundations2.py` (S1 boundary formulas, S2 counts, S3/H1, H4), `foundations3.py` (odd step).
Labels: PAPER = hand proof below; TESTED = range given.

Notation. N = 2n even. odd(x) = odd part. E(N) = {x ≤ N : 4·odd(x) > N} (exponents),
B(N) = complement in [1, N] (bases). d(x) = 1 (x odd), 2 (x ≡ 2 mod 4). Every element of E(N)
is odd or ≡ 2 (mod 4) (if 4 | x then odd(x) ≤ x/4 ≤ N/4). Column k (k odd) = {k·2^i ≤ N},
length L_N(k) = bitlen(⌊N/k⌋). **Useful reformulation:** [1, N] is the disjoint union of all
columns k (k odd ≤ N); E(N) = all cells of the columns of length ≤ 2, B(N) = all cells of the
columns of length ≥ 3 (k ≤ N/4).

## R1 — CONFIRMED. PAPER (R1 proof in results.md is right), TESTED n ∈ [3, 20000]
|E(2n)| = n, n+1, n−1, n and |B(2n)| = n + δ, δ = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).

## S1 — CONFIRMED, with the exact boundary for every residue. PAPER, TESTED even N ∈ [8, 2998]
The multiset S(N) = {2x ± d(x) : x ∈ E(N)} has no repetitions (all N), and

| N mod 8 | S(N) versus E(2N) | versus E(2N+2) = E(2N) ∪ {2N+1, 2N+2} |
|---|---|---|
| 0 | S = E(2N) (bijection) | E(2N+2) = S ∪ {2N+1, 2N+2} |
| 2 | S = E(2N) ∪ {N/2, N, 2N+2} | S = E(2N+2) ∪ {N/2, N} \ {2N+1} |
| 4 | S = E(2N) \ {N/2+1, N+2} | E(2N+2) = S ∪ {N/2+1, N+2, 2N+1, 2N+2} |
| 6 | S = E(2N) ∪ {2N+2} | E(2N+2) = S ∪ {2N+1} |

Origins of the discrepancies (PAPER, two lines each): the upper end x ≤ N vs 2x + d ≤ 2N fails
only for x = N ≡ 2 (mod 4) (child 2N+2; cases 2, 6). The lower end: for N ≡ 4, N/4 is odd, so
the would-be parents N/4 and N/2 of N/2+1 = 2(N/4)+1 and N+2 = 2(N/2)+2 are bases at N (missing
children); for N ≡ 2, the parents (N+2)/4 (odd) and N/2+1 (≡ 2 mod 4) are exponents at N but
their children N/2 = 2·(N+2)/4 − 1 and N = 2(N/2+1) − 2 are the two lowest cells of the new
length-3 column k = N/2 at 2N (bases). The other children are fine.
**Consequence:** a pure split step exists only for N ≡ 0 (mod 8); every other residue has 1–4
boundary elements (and the odd transition always adds 2N+1).

## The odd transition — PAPER, TESTED even N ∈ [4, 4000]
For every even N: E(2N+2) = E(2N) ∪ {2N+1, 2N+2} and B(2N+2) = B(2N), with identical columns
(the threshold (N+1)/2 has no odd integer in (N/2, (N+1)/2]). So n → 2n+1 changes NO column: it
only adds two exponents, one odd (d = 1) and one ≡ 2 mod 4 (d = 2).
General step M → M+2 (M even): if 4 | M, +{M+1, M+2}; if M+2 ≡ 4 (mod 8), +{M+1} and the new
length-3 column k = (M+2)/4 takes k, 2k out of E (and M+2 = 4k is its top); if 8 | M+2, +{M+1}
and M+2 extends an existing column by one cell.

## S2 — CONFIRMED; exact count. PAPER, TESTED (formula vs brute force, a, b ≤ 6)
Let G = {sᵢxᵢ} be zero-sum, xᵢ ∈ E(N) (any N), a = #{dᵢ = 1}, b = #{dᵢ = 2}. Then a is even, and
if a = 0 then b is even. The split sign vectors ε (Σ sᵢεᵢdᵢ = 0) are in bijection with sign
vectors t = sε of the multiset {1^a, 2^b} summing to 0; their number is
  σ(a, b) = Σ_q C(b, q)·C(a, a/2 + b − 2q) (> 0 under the two parity conditions),
independent of the xᵢ and of the signs sᵢ; the number of unordered splits is σ/2. Small values
(unordered): (a, b) = (2, 1) → 1 [every triple splits uniquely], (2, 2) → 2, (0, 2) → 1,
(4, 0) → 3, (4, 1) → 4, (2, 3) → 3, (0, 4) → 3, (4, 2) → 7, (6, 0) → 10.
**Conservation law (PAPER):** the split preserves d: odd → odd, ≡ 2 → ≡ 2 (mod 4). Hence each
child of G has the same type (a, b) as G. Every triple has type (2, 1) (a = 0, b = 3 is
impossible mod 4; a + b = 3 with a even). Types are inherited forever along a split chain.
Children lie in E(2N) only via S1 (so with boundary corrections unless N ≡ 0 mod 8).

## S3 and H1 — CONFIRMED, and true for EVERY even N and EVERY length L ≥ 1. PAPER, TESTED N < 2^15
Count all odd k ≤ N as columns (length-1/2 columns = exponent cells). c_{≥L}(N) = #{odd k ≤ N/2^{L−1}}.
(i) Shift view (trivial, exact): c_{≥L}(2N) = c_{≥L−1}(N): the column of k at 2N is the column of
k at N plus one cell on top (2^{L}k); new columns k ∈ (N, 2N] of length 1. Restricted to base
columns: every base column gets one cell longer, and the old length-2 columns k ∈ (N/4, N/2]
become the new length-3 columns.
(ii) Doubling view: c_{≥L}(2N) − 2c_{≥L}(N) = b_{L−2} − b_{L−1} and
c_L(2N) − 2c_L(N) = b_{L−2} − 2b_{L−1} + b_L (bᵢ = binary digits of N, b_{−1} = 0). So H1 is right:
the length multiset at 2N is twice that at N, corrected once per set bit j of N by
(j+1, j+1) → (j, j+2). For base columns only, bits j ≥ 2 act on lengths ≥ 3 entirely, bit j = 1
turns two length-2 exponent columns into lengths 1 and 3 (one extra length-3 column), bit j = 0
never occurs (N even). The top bit j = t acts on the two copies of column 1 (length t+1) and
gives column 1 at 2N (length t+2) plus one column of length t.
The odd transition 2N → 2N+2 changes no column (above).

## H2 — CONFIRMED (trivial identity) with the precise consequence. PAPER
For x, y ∈ E(N) with d(x) = d(y) = d: (2x+d) + (2y−d) − (2x−d) − (2y+d) = 0, so the four children
form a zero-sum 4-tile of type (4,0) or (0,4). The two children of ONE element never form a
zero-sum group. Column 1 (no zero-sum condition): its L₁ = bitlen(N) exponents have 2L₁ children;
they can be grouped into such quads iff #odd and #(≡2) among them are both even; otherwise one or
two "pairs" are left over and must be absorbed elsewhere. Note the quads are not the S2 split (they
are a different regrouping of the same children).

## H3 — CORRECTED. PAPER
Zero-sum groups have size ≥ 3 (sizes 1, 2 impossible for distinct positive xᵢ). Under the
column zero-sum rule with contiguous tiles: L = 3, 4, 5 force one tile of exactly that size; L = 6,
7 can be 3+3 / 3+4 (or a single 6-, 7-tile): flexibility already starts at L = 6 if larger tiles
are allowed. With tiles restricted to sizes {3, 4, 5}: L = 6: {3,3}; 7: {3,4}; 8: {4,4}, {3,5};
9: {3,3,3}, {4,5}; 10: {3,3,4}, {5,5}; every L ≥ 8 has ≥ 2 options. **Size 5 is necessary
(columns of length 5 exist for N ≥ 16 and 5 is not a sum of 3s and 4s); size ≥ 6 is never
necessary for the size bookkeeping** (every L ≥ 6 is a sum of 3s and 4s). Columns with L ≥ 8:
k ≤ N/128, about N/256 of them (H3's count is right).

## H4 — CONFIRMED under an explicit placement assumption. PAPER, TESTED (random)
Assumption P: each child H± of a tile G (positions pᵢ, signs sᵢ, elements xᵢ, split vector ε)
is placed with the SAME relative positions (pᵢ + c±, any shifts c±, any columns). Then
D(H±) = 2D(G) ± δ, δ = Σ pᵢsᵢεᵢdᵢ (translation invariant because Σ sᵢεᵢdᵢ = 0).
Consequences: co-oriented children give D₊ + D₋ = 4D(G), so **a balanced design at N splits into
a design whose split part is again balanced (total 4·0 = 0) — no correction at all**; flipping
one child (all signs, or reversing its vertical order, both negate D of a zero-sum tile) gives
±2δ. Per tile the options are {±4D(G), ±2δ_ε(G)} (δ depends on the chosen ε). Without P
(children stretched, reordered or re-tiled) nothing of this holds; the defect must then be
recomputed for the re-tiled columns only.

## R3 — CONFIRMED, and it holds for ALL solutions in a weaker form. PAPER
(a) Under the column rule Z (every odd k ≥ 3 has zero signed exponent sum), a column with 1 or 2
bases is impossible, so the bases lie in B(N) and #bases ≤ |B(N)| = n + δ: for n ≡ 1 (mod 4) the
pure scheme is impossible, for n ≡ 0, 3 the bases are exactly B(N), for n ≡ 2 exactly one cell
of B(N) is used as an exponent (column 1 or a column of length ≥ 4).
(b) Unconditionally (any solution of the problem, no design assumption): for n ≡ 1 (mod 4) at
least one base a has 4·odd(a) > N; its column has at most 2 bases and therefore a non-zero
signed exponent sum; so every solution for n ≡ 1 (mod 4) balances some odd part across
columns through shared primes. Design L's square gadget is one instance; a "second prime" is
not literally forced (k could share a prime with any other column), but cross-column coupling is.
