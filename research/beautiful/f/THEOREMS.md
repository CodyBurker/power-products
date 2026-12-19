# Agent F — structural theorems and impossibility results (with proofs)

Notation as in FOUNDATIONS.md. A *solution* is any partition of [1, N] into n pairs (a, e) with
two sides and equal products. For a solution and odd k ≥ 3 let S_k = Σ s·e over the pairs whose
base has odd part k (s = ±1 the side). **Assumption Z (column design):** S_k = 0 for every odd
k ≥ 3. Under Z the products agree iff the 2-adic total D = Σ s·e·v₂(a) is 0 (R2, LEAN).
A *tile* is a zero-sum signed set of exponents on consecutive cells of one column.

---

## T1. Why exactly half: the base set is forced, and |E(N)| = N/2 is the arithmetic of "3 cells". PAPER

(a) Under Z, a column with 1 or 2 bases has S_k = ±e or ±e ± e' ≠ 0 (distinct positive
exponents). Hence every odd k ≥ 3 that carries a base carries ≥ 3, so its column has length
≥ 3, i.e. k ≤ N/4: **the bases lie in B(N)**. With |B(N)| = n + δ (R1):
n ≡ 0, 3 (mod 4): bases = B(N) exactly, exponents = E(N) exactly (no choice at all);
n ≡ 2: bases = B(N) minus one cell; n ≡ 1: impossible.
So within column designs the exponent set (threshold N/4) is **not a design choice**; any
"different base/exponent split" (truncated columns, other thresholds) must violate Z.
(b) Why |E(N)| ≈ N/2: E(N) = cells of the columns with ≤ 2 cells = odd numbers in (N/4, N] (3/8
of [1, N]) plus doubles of odd numbers in (N/4, N/2] (1/8). If the minimal zero-sum group size
were m (instead of 3), the exponents would be the columns with ≤ m−1 cells, of density
1 − 2^{−(m−1)} − (m−1)/2^m: m = 2: 1/4, **m = 3: 1/2**, m = 4: 11/16. The theorem lives exactly
at the size of the smallest identity a + b = c.

## T2. n ≡ 1 (mod 4): a cross-column coupling is unavoidable, and the square gadget is the minimal one. PAPER

No assumption (any solution). Let U = {odd k ≥ 3 : S_k ≠ 0}.
(i) Some base a has 4·odd(a) > N (there are n > n − 1 = |B(N)| bases); its column has ≤ 2
cells, so S_{odd(a)} ≠ 0: U ≠ ∅.
(ii) For every odd prime p, Σ_k S_k v_p(k) = 0 (p-adic balance; column 1 has no odd primes).
So U ≠ ∅ forces |U| ≥ 2.
(iii) If |U| = 2, U = {k, k'}, then S_k v(k) = −S_{k'} v(k') (prime-exponent vectors), so v(k), v(k')
are parallel: **k = m^u, k' = m^w for one integer m** (u ≠ w).
So the minimal possible violation of Z involves exactly two columns that are powers of one
number; Design L's square gadget (base m² ∈ (N/4, N] coupled to column m: (m²)^e = m^{2e}, i.e.
S_m = −2S_{m²}) is of this minimal type, and the older "3j" gadget (U = {3j, j, 3}) is not minimal.
The gadget is not "a second prime" but "a second column of the same radical".
Necessary condition for |U| = 2: some power m^u (u ≥ 2, m odd ≥ 3) lies in (N/4, N] with m^w ≤ N/4
carrying a column — true for all N ≥ 36 (take m = the largest odd integer with m² ≤ N, then
m² > N/4 because (m+2)² > N; m ≤ √N ≤ N/4 for N ≥ 16).

## T3. Necessary tile sizes. PAPER

Under Z: zero-sum groups have size ≥ 3. A column of length 5 can only be one group of size 5
(5 is not a sum of parts ≥ 3 otherwise); length 3 and 4 likewise force one group. Every L ≥ 6
is a sum of 3s and 4s. So **sizes 3, 4, 5 are necessary and sufficient as a size inventory;
5 cannot be avoided by any rearrangement inside Z** (columns of length 5 exist for N ≥ 16).
Pairing two columns (dropping Z for them) can only help when the two are powers of one m (T2(iii)),
so a length-5 column k ∈ (N/32, N/16] can avoid its 5-group only if k = m^u with column m^w
also unbalanced — impossible for all but O(√N) of the ≈ N/64 length-5 columns.
Sign patterns forced by E(N) ⊂ (N/4, N]: a 5-group is 3 against 2 (4 against 1 would need four
elements summing to ≤ N, each > N/4); a 4-group is 2 against 2 or 3 against 1 with ≥ 2 elements
< N/2; a triple a + b = c has min(a, b) < N/2. Types (a = #odd, b = #(2 mod 4)): triples (2,1);
5-groups (4,1) or (2,3); 4-groups (4,0), (2,2), (0,4).

## T4. Length-3 columns are never self-balanced; R4 is the unique minimal-defect choice. PAPER

A length-3 column holds a + b = c (a < b). Its 2-adic defect over positions {0,1,2}: with c in the
middle D = ±(b − a); with c at an end |D| ≥ a + 2b... (≥ 2a + b > 0). So **D ≠ 0 always**
(no column of length 3 balances itself; inter-column compensation is unavoidable under Z).
If N ≢ 2 (mod 8): when c is even (c ≡ 2 mod 4, a, b odd) a ≡ b (mod 4) so b − a ∈ {4, 8, …}; when c is
odd, the even summand y ≡ 2 (mod 4) has odd part > N/4, so y ≥ N/2 + 2 (4 | N) resp. y ≥ N/2 + 3
(N ≡ 6 mod 8), hence b − a ≥ 2y − N ≥ 4 and b − a is odd, ≥ 5. (For N ≡ 2 (mod 8) — the gadget
class n ≡ 1 mod 4 — the single boundary triple (N/2 − 2) + (N/2 + 1) = N − 1 has |D| = 3.)
**Hence (N ≢ 2 mod 8) |D| ≥ 4 for every length-3 column, with equality iff the column is (a, −(2a+4), a+4)
with the sum in the middle** — exactly the R4 local rule (2k∓1, 2k±3, 4k±2). So R4 is not an
arbitrary choice: it is the unique way to make every length-3 column minimally unbalanced, and
then the length-3 columns cancel in pairs (reverse one of each pair); one ±4 remains iff their
number is odd. Tiles of size 4 and 5 *can* be self-balanced (examples at N = 64: positions 0..3
(−19, 17, 23, −21); positions 0..4 (17, −19, 21, −53, 34); `negs1.py`).

## T5. Parity: column 1 is forced to be the parity absorber. PAPER, TESTED n < 400

The elements of a union of zero-sum groups have even sum (Σ y ≡ Σ s y = 0 mod 2), so they contain
an even number of odd elements. Under Z all exponents outside column 1 are in zero-sum columns.
Hence **#(odd exponents in column 1) ≡ #(odd exponents of the design) (mod 2)**. For the exact
designs (exponents = E(N)) this number is #odd ∩ (N/4, N], which is odd iff n ≡ 1, 2, 4, 7 (mod 8)
(`negs1.py`). Consequences: (a) for n ≡ 4, 7 (mod 8) column 1 cannot be tiled by zero-sum tiles;
(b) **an odd new element (e.g. 2N+1 in the transition N → 2N+2) can never be absorbed into the
tiles by any re-partition of tile elements alone**: some element must move between column 1 and the
tiles (re-signing a zero-sum set changes its sum by an even amount). In particular the step
n → 2n+1 always touches column 1 or removes another odd exponent (the gadget base m² in T2).

## T6. N1 corrected. PAPER
"A zero-sum group of odd size cannot live in a window of ratio < 2" is false for sizes ≥ 5:
17 + 19 + 21 = 27 + 30 in E(64), ratio 30/17 < 1.77. Correct statement: a zero-sum group of size
2m+1 with elements in [t, rt) needs r > (m+1)/m (p ≥ m+1 positives: (m+1)t ≤ Σ⁺ = Σ⁻ < m r t).
For triples r > 2 (two scales), for 5-groups only r > 3/2.

## T7. Doubling corrections: which are pure tile re-packings. PAPER (+ exhaustive table, `negs1.py`)

Setting: N ≡ 0 (mod 8), every tile split and both children placed co-oriented with the parent's
relative positions (assumption P). Then (FOUNDATIONS, H4) D(2N) = 4·D(N) on the split part, and
tiles may be moved between any columns of equal-enough length without changing D (translation
invariance). The base cells at 2N: |B(2N)| = 2|B(N)| + 3b₁ − 2b₂ (bits of N) — conserved for
N ≡ 0 mod 8 — and the length multiset (column 1 excluded) changes, relative to two copies, by
(j+1, j+1) → (j, j+2) for each set non-top bit j of N, plus one new column of length t (top bit t),
which with column 1 (t+1 → t+2 cells) receives the 2(t+1) children of column 1.
(a) A correction (j+1, j+1) → (j, j+2) can be done **inside the doubled pair** (moving the
doubled tiles X ∪ X only) iff X ∪ X has a sub-multiset of sum j. With tiles in {3, 4, 5} this
**always fails for column length j+1 ∈ {3, 4, 5, 6, 8}** and for homogeneous X; it always succeeds
for j+1 ∈ {7, 11, 14, 17, 19} (table in `negs1.py`). So short corrections need a *reserve*:
exchange with other columns (e.g. (4,4) → (3,5) needs a column containing {3,5} to become {4,4};
(5,5) → (4,6) needs {3,3,4} → {5,5}; (6,6) → (5,7) needs {3,3,3} → {4,5}).
(b) Reserves double under the split (2T), corrections consume O(1) per set bit, so a reserve of a
few tiles of each pattern, once present, is never exhausted along a doubling chain. The inventory
closure under N → 2N (N ≡ 0 mod 8) is therefore **not obstructed** by sizes; the only non-free
parts are column 1 + the new top column, and the boundary elements of the other residues.
(c) The odd transition never changes the columns (FOUNDATIONS); for n even it lands in n ≡ 1
(mod 4), where Z is impossible (T1): **no family of Z-designs is closed under n → 2n+1**; a gadget
(T2) must be inserted at every n ≡ 1 (mod 4) and removed again at both children (2n ≡ 2,
2n+1 ≡ 3 mod 4 admit Z-designs), so a gadget is never inherited.

## T8. The minimal-defect (R4) tiling of all length-3 columns exists iff N mod 32 ∉ {4, 6, 12, 20}. PAPER (N ≡ 6 mod 32) + TESTED (all even N in [12, 3000], `r4match.py`; all quantities are floor-linear in N, so period 32 holds)

By T4, |D| = 4 forces the shape {a, a+4 | 2a+4}, a odd, a > N/4, 2a + 4 ≤ N. The summands are odd
numbers in (N/4, N/2 + 2], in two chains (≡ 1 and ≡ 3 mod 4) with edges a — a+4; the c₃ length-3
columns need c₃ disjoint edges. Supply and demand are exactly critical (slack 0 or ±1).
Proof for N = 32m + 6 (n ≡ 3 mod 16): c₃ = #odd k ∈ (4m + 3/4, 8m + 3/2] = 2m + 1; summands lie in
[8m+3, 16m+5], i.e. 4m + 2 = 2c₃ numbers, so all must be used; but each chain
(8m+3, 8m+7, …, 16m+3) and (8m+5, …, 16m+5) has 2m + 1 elements — odd — and a path of odd length
has no perfect matching. ∎
**Consequences.** (i) For n ≡ 3 (mod 16) every Z-design has a length-3 column with |D| ≥ 5
(next values after 4: c even ⇒ |D| ≥ 8, c odd ⇒ |D| ≥ 5). Same residue class as N3 (R4 + the local
L = 4 rule infeasible exactly at n = 19, 35, 51); N3's model let unserved boundary columns use any
triple, so whether the two mechanisms coincide is CONJ (both are "exactly critical rule + odd
chain" phenomena).
(ii) In the Z-exact classes (N ≡ 0, 6 mod 8) the only failing class is N ≡ 6 (mod 32); in the
surplus class n ≡ 2 (N ≡ 4 mod 8) it fails unless N ≡ 28 (mod 32).
(iii) Where it works, the slack is 0 for half the residues: the R4 rule is a perfect matching of a
path — rigid, with no spare small odd exponents.

## T9. The small-exponent budget: why 6- and 7-groups appear (two scales, exactly exhausted). PAPER, TESTED (identity (d), even N in [16, 4000])

Let S = E(N) ∩ [1, N/2] (the "small" exponents).
(a) Every exponent ≡ 2 (mod 4) exceeds N/2 (its odd part exceeds N/4), so S = odd ∩ (N/4, N/2].
(b) A zero-sum group inside (N/2, N] (one dyadic scale) has p positives and m negatives with
p < 2m and m < 2p; so it has size ≥ 4 and its sign pattern is 2:2 (size 4), 3:2 (size 5), 3:3
(size 6), 4:3 (size 7), …: **no triples within one scale**.
(c) Every triple a + b = c in E(N) has min(a, b) < N/2, i.e. uses ≥ 1 element of S.
(d) |S| − 2c₃ ∈ {0, 1, −2, −1, 1, 2, −1, 0} for N ≡ 0, 2, …, 14 (mod 16): the small exponents are
**exactly twice** the length-3 columns, up to ±2.
(e) Hence: if all length-3 columns have minimal defect (R4 shape, T4; both summands ≤ N/2 + 2), they
use all of S up to ≤ 3 elements, so at most 3 triples exist elsewhere: **all but ≤ 3 columns of
length 6 must be a single 6-group and all but ≤ 3 of length 7 a single 7-group** (6 = 3+3 and
7 = 3+4 need triples). Conversely, every triple placed outside the length-3 columns forces a
length-3 column with one summand b > N/2 (a + b = c ≤ N, a ∈ S), and t such columns have pairwise
distinct b > N/2 and a < N/2, so their total defect is Σ(b − a) ≥ t(t+1) (Σb ≥ tN/2 + t(t+1)/2, Σa ≤ tN/2 − t(t+1)/2). **Trade-off:** 6/7-groups (Design L's 6-groups, R7's double 7-gadgets) are the
price of minimal-defect length-3 columns; removing them requires a larger 2-adic correction.
This is the precise sense in which "more than one multiplicative scale is unavoidable": triples
need two dyadic scales, and the small scale is exactly saturated by the length-3 columns.

## T10. Global 2-adic correction is not necessary (TESTED); the split is not minimal-defect (PAPER)

(a) TESTED (`selfbal2.py`, data/selfbal2*.txt). For every N ≡ 0, 6 (mod 8) in [16, 176] and N = 200 (N = 256, 302: UNKNOWN in 240 s, solver limit) except
N ≡ 6 (mod 32) (and the tiny N = 14), there is a Z-design in which **every column of length ≥ 4
is 2-adically self-balanced (D_k = 0), every length-3 column is R4 (D = ±4) and column 1 has
|D₁| ≤ 4**; for N = 38, 70, 102, 134 (≡ 6 mod 32, where T8 forbids R4 everywhere) the strong
variant holds instead: every column of length ≥ 4 and column 1 have D = 0, and the length-3 columns'
defects sum to 0. (UNKNOWN within 90 s: N = 166 with --r4, expected infeasible by T8.) Every
solution is re-checked independently (permutation of E(N), zero sums, D-values). So the absorber
is not forced: the 2-adic balance can be made **column-local**, the only non-local step being
the cancellation of the ±4's of the length-3 columns in pairs (column 1 takes the parity).
Universal self-balanced 4-tile seen in the solutions: (x+4, −x, −(x+12), x+8) at positions 0..3
(sum 0 and D = 0 identically in x). Odd sizes need two scales (T6, T9) but are not obstructed.
(b) PAPER. The unique split of the R4 triple {a, a+4 | 2a+4} is {2a+1, 2a+9 | 4a+10} and
{2a−1, 2a+7 | 4a+6}: gap 8, |D| = 8. In general a split doubles every gap (D(H±) = 2D ± δ, and for
the R4 triple in its middle arrangement δ = 0, so both children have D = 2D(G) exactly).
**Minimal-defect designs are not split-invariant; split designs are self-similar** (all geometry
scales by 2; total balance is inherited exactly by co-orientation, or cancelled pairwise by
anti-orientation when δ = 0 as for R4 triples). Recursions should not try to preserve R4.
(c) PAPER. Arithmetic of R4: the triple is {m−2, m+2 | 2m} with m odd, i.e. "two small exponents
symmetric about m, and 2m"; the even exponents are exactly V = 2·S (doubles of the small ones).

## T11. NEG for "every tile self-cancelling" (Agent C's C2 programme): the even exponents run out by a factor 1 + 1/24. PAPER (N > 2115) + TESTED (N ≤ 40000: holds for every N ≥ 496, N ≡ 0, 6 mod 8)

Definitions (Agent C): the shadow of a tile is its vertical sequence of d-values (1 = odd, 2 = ≡ 2 mod 4);
the tile is *self-cancelling* (SC) if some split signing t has Σ t_p d_p = 0 and Σ p t_p d_p = 0
(then the mirrored twin children cancel exactly, independently of D).
**Assumptions:** Z; exponents = E(N) (n ≡ 0, 3 mod 4); every column of length 5, and every column of
length 6 that is a single 6-group, is SC. (Nothing is assumed about other columns, tile sizes,
contiguity, or column 1.)
**Facts.** (a) Every column with odd L contains an odd number (≥ 1) of evens (a zero-sum set has an
even number of odd elements). (b) A length-3 column has exactly one even. (c) SC 5-shadows are exactly
(1,2,2,2,1) and (2,1,2,1,2) (`shadows.py`, agrees with C2): 3 evens. (d) An all-odd 6-group is never SC
(Σt = 0 and Σpt = 0 need the positions 0..5 split into two halves of equal sum 15/2); so a length-6
column has ≥ 2 evens. Hence the evens needed are
  ≥ c₃ + 3c₅ + 2c₆ + Σ_{L odd ≥ 7} c_L ≈ N(1/16 + 3/64 + 1/64 + 1/192) = N/8 + N/192,
while there are only #odd ∩ (N/4, N/2] ≈ N/8 evens. With c_L ≥ N/2^{L+1} − 1 the deficit is
positive for N > 2115; exact counts (`sc_budget.py`) show it for every N ≡ 0, 6 (mod 8) in [496, 40000].
(The lengths 3, 5, 6 alone consume exactly N/8 = all evens asymptotically.)
**Conclusion.** No design with all tiles self-cancelling exists for N ≥ 496, whatever the tile
alphabet. At least ≈ N/384 length-5/6 columns must be non-SC (each saves ≤ 2 evens; e.g. type-(4,1)
5-groups); their δ's must then be balanced by other means (co-orientation, signs). The obstruction
disappears if one drops "all SC" for a linear number of tiles, or uses co-oriented children (which
inherit D exactly). For size-9 tiles one even suffices for SC (`shadows.py`), so the parity pattern
min #evens = (−s) mod 4, true for s ≤ 8, does not persist — but (a)–(d) suffice.
