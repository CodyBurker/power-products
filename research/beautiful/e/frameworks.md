# Agent E — alternative representations: statements and proofs

Labels as in `research/beautiful/RULES.md`. N = 2n. odd(x) = odd part, v_p = p-adic valuation,
P(x) = largest prime factor. A *configuration* is a set B of n bases, a bijection e : B → E
(E = [1, N] \ B) and signs s : B → {±1}; it is a solution iff Π_{a∈B} a^{s(a)e(a)} = 1, i.e.
Σ_{a∈B} s(a)e(a)v_p(a) = 0 for every prime p. Write w(a) = s(a)e(a) (signed exponent).

---------------------------------------------------------------------------------------------

## Framework Q — the quotient tower (exact, scheme-free)

**Q1 (PAPER, exact reformulation).** Group bases by odd part: column k (k odd) holds the cells
k·2^i ≤ N, *every* odd k ≤ N, of every length (also lengths 1 and 2). Put
c_k = Σ_{a ∈ B, odd(a) = k} w(a)  (column imbalance), D = Σ_{a∈B} v_2(a) w(a).
Then the configuration is a solution **iff**
  (i) D = 0, and
  (ii) Π_{k odd, k>1} k^{c_k} = 1, i.e. the imbalance vector c lies in the relation lattice
       Λ_N = {c ∈ Z^{odd ≤ N} : Σ_k c_k v_p(k) = 0 for all odd primes p}.
*Proof.* Π a^{w(a)} = Π_k k^{c_k} · 2^D; the odd part and the power of 2 of a positive rational
are independent. ∎  (Column k = 1, the powers of 2, has no condition (ii): 1^c = 1.)

The binary design is the special case **c = 0** ("each column returns to zero"). Under c = 0 a
column with 1 or 2 bases is impossible, which forces every short column (odd k > N/4) to be
exponents — this is exactly where the binary scheme's criticality (density exactly 1/2) comes
from. The two exceptional devices of Design L are the smallest nonzero relations:
* the "3j trick" (n ≡ 1 mod 4): c_3 = c_j = −c_{3j}  (3 · j = 3j);
* the square device: c_p = −2c_{p²}  ((p²)^e = p^{2e}).
So *all* of Design L's departures from "c = 0" are elements of Λ_N of support ≤ 3.

**Q2 (TESTED, exhaustive n ≤ 7; partial n = 8; `quotient_small.py`).** Real solutions, classified
by their imbalance vector c (up to scaling):
* n = 5: 2 of 2 solutions have c ∝ (c_3, c_9) = (−2, 1);
* n = 6: 72 of 78 (raw, before canonical merging) have c ∝ (−2, 1) on (3, 9), 6 have c = 0;
* n = 7: all 245 (raw) have c ∝ (−2, 1) on (3, 9) — *no* binary (c = 0) solution exists;
* n = 8 (713 of the ≈ 6000 solutions, CP-SAT enumeration cut at 850 s): 390 use (3, 9) only,
  83 use 3·5 = 15, 47 use 5²·9 = 15² … ; 10 have c = 0.
So small real solutions are "binary columns + the relation 3² = 9", later 3·5 = 15. The quotient
view describes *every* real solution, not only the scheme's.

**Q3 (PAPER, the tower).** Condition (ii) is again a problem of the same shape one prime higher:
write odd k = 3^j m (gcd(m, 6) = 1), C_m = Σ_j c_{3^j m}. Then (ii) ⟺ (Σ_k v_3(k)c_k = 0 and
Π_m m^{C_m} = 1). Iterating over the primes 2, 3, 5, … unfolds the problem into "a column
condition with a moment at each prime" — an Eratosthenes-type tower. A construction chooses the
level at which it sets the remaining imbalances to 0:
* stop at level 1 (prime 2) → binary design: one global moment D, density of possible bases
  exactly 1/2 (critical, see R below);
* stop at level 2 (primes 2, 3) → the class model (classes coprime to 6; T3/T5/H1/W1 lineage):
  two global moments, positive slack (forced exponents ≈ 5N/18 < N/2);
* never stop → the true problem: forced exponents only those with P(x) > N/3 (see F below),
  density → 0.
This places the earlier programs on one axis and explains why the binary one is the most rigid
(and the most canonical) truncation.

**Q4 (PAPER, which columns can carry an imbalance).** Let N ≥ 9 and k > 1 odd, k ≤ N. Some
c ∈ Λ_N has c_k ≠ 0 iff P(k) ≤ N/3 — the same set as in F1.
*Proof.* ⇒: if a prime p > N/3 divides k then k = p (3p > N, so p is its only odd multiple
≤ N) and the p-coordinate of the condition reads c_p = 0. ⇐: if k = ab is composite (a, b > 1
odd) use c_a += 1, c_b += 1, c_k = −1 (a = b allowed: c_a = 2); if k = p ≥ 5 is prime with
3p ≤ N use (c_3, c_p, c_{3p}) = (1, 1, −1); if k = 3 use (c_3, c_9) = (2, −1). ∎

**Obstruction for Q as a proof route.** Q gives the exact space of solutions, and shows that
nonzero imbalances buy back all the slack the binary scheme throws away, but every *use* of a
nonzero c needs bookkeeping across the columns of a relation (equal magnitudes on the columns
k, ak, bk, abk of a parallelogram relation; coefficient −2 for squares). I found no family of
relations that is used *uniformly* and makes the odd-column problem (N1) disappear: with a single
exponent per column the relations need repeated exponents (e.g. 3·5 = 15 needs |c_3| = |c_5| =
|c_15|), so the "imbalance carriers" must be groups again. Verdict: Q is a unifying *language*
(and explains Design L's exceptions as the three smallest relations), not yet a simpler proof.

---------------------------------------------------------------------------------------------

## Framework R — why the prime 2 (one-ratio skeletons)

**R-density (PAPER + TESTED).** Fix a prime r and the skeleton "columns k·r^i (r ∤ k), every
column zero-sum (c = 0), one global r-adic moment". A column with ≤ 2 cells cannot carry bases,
so the possible bases are the x whose r-free part is ≤ N/r². Their density tends to
      f(r) = (1 − 1/r)·(3/r² + Σ_{i≥3} r^{−i}) = (3r − 2)/r³.
f(2) = 1/2 exactly, f(3) = 7/27 ≈ 0.259, f(5) = 13/125, f(7) ≈ 0.055 (`ratio_density.py`:
exact agreement for N = 10⁴, 10⁶). **So 2 is the only prime whose towers can carry the theorem,
and it carries it with zero slack**: "half of all numbers can still be doubled twice after
removing their factors of 2". This is the cleanest statement I know of *why the binary skeleton is
canonical* and why it has to be exactly critical (hence the mod 4 boundary cases).

The binary picture in three bands (PAPER, immediate from odd(x) ≤ N/4 ⟺ base):
[1, N/4]: all bases; (N/4, N/2]: the even numbers are bases, the odd ones exponents;
(N/2, N]: the multiples of 4 are bases, the rest exponents. (N/4 + N/8 + N/8 = N/2.)

---------------------------------------------------------------------------------------------

## Framework F — what large primes force (descent direction A)

**F1 (PAPER).** For a prime p > √N all multiples p·m (m ≤ N/p) have v_p = 1 and the sets
C_p = {multiples of p} are pairwise disjoint. The condition for p is Σ_{a ∈ B∩C_p} w(a) = 0.
Hence |B ∩ C_p| ∉ {1, 2}. In particular:
* every x with a prime factor p > N/3 is an exponent in every solution (|C_p| ≤ 2);
* for N/4 < p ≤ N/3 (and p > √N): {p, 2p, 3p} are all bases with a Schur triple of exponents
  (a + b = c), or all exponents.
The number of forced exponents is π(N) + π(N/2) − 2π(N/3) ~ (5/6)·N/ln N: density → 0.
(Compare: the binary scheme forces N/2.)

**F2 (TESTED, exhaustive n = 6, 7).** The set of numbers that are a base in *no* solution is
exactly {x ≤ N : P(x) > N/3} (n = 6: 5, 7, 10, 11; n = 7: 5, 7, 10, 11, 13, 14).
**CONJ F3:** this holds for every n ≥ 6.

**F4 (PAPER, self-similarity of prime columns).** C_p = p·[1, ⌊N/p⌋] is a scaled copy of an
initial segment, and the condition for p on C_p is "zero signed exponent sum" — the same column
condition as in the binary design, with the cofactors' own primes passed to the global
conditions. Descent idea that this suggests: solve the columns C_p by *homogeneous* balanced
configurations on [1, M] (Σw = 0 and Π m^{w} = 1). **Obstruction (PAPER):** a homogeneous
configuration's exponents must come from the global pool, not from [1, M], so a solution for M
cannot be reused as is; only gadgets whose exponent sets are affine-invariant (kernel containing
the signed all-ones vector, e.g. GP4×AP4, cubes) transfer, and those are the old local-gadget
covers, whose density needs very large N (P(x) > N/8 excludes a number from every geometric
quadruple; that is ≈ ln(ln N / ln(N/8)) of all numbers: 36% at N = 1000).

---------------------------------------------------------------------------------------------

## Framework W — columns as closed walks (representation for the explainer)

For a column with signed exponents w_0, …, w_{L−1} (bottom to top) let W_j = w_0 + … + w_{j−1}.
**W1 (PAPER).** Σ_i i·w_i = (L − 1)W_L − Σ_{j=1}^{L−1} W_j. So for a closed walk (W_L = c_k = 0)
the 2-adic contribution is minus the *area* under the walk. Consequences, all one line:
* reversing a closed column (top ↔ bottom) negates its area; flipping all signs negates it too;
* concatenating closed walks adds areas — this *is* translation invariance (MISSION Property 4);
* column 1 (powers of 2) is the only column whose walk need not close.
Picture: every column is a mountain profile whose steps are its exponents (up = left side,
down = right side); each profile must come back to sea level (odd parts cancel) and the total
signed area must be 0 (powers of 2 cancel). Q1 says the endpoints may be nonzero as long as the
endpoints form a multiplicative relation among the column labels.

---------------------------------------------------------------------------------------------

## Framework G — reflections (direction B)

**G1 (PAPER).** A 4-tile x + w = y + z is two chords with a common midpoint; folding any run of
4m numbers with common difference d at its midpoint gives m chords with one midpoint, hence m
4-tiles (this is Design L's "block quad" family read geometrically). A Schur triple a + b = c is a
chord (a, b) with midpoint c/2 together with its *dilation*: the midpoint doubled. The L = 3
local rule (results.md R4) reads: for an odd centre m ≡ 3 or 5 (mod 8) in (N/4, N/2],
(m − 2) + (m + 2) = 2m — "reflect by ±2 around m, dilate the centre by 2". So the triples are
reflection + dilation, the quads are reflections only. **Obstruction (= N1):** every
reflection-only group (chords with common midpoints, any number of them) has even size; odd
groups need a dilation, i.e. a second scale. The odd columns cannot be done by reflections alone
— this is the geometric content of N1.

---------------------------------------------------------------------------------------------

## Framework H — counting (why the theorem should be true)

**H1 (heuristic, PAPER-level estimate).** In the binary skeleton: n!·2^n assignments; about n/4
column conditions each satisfied with probability ≈ 1/(N√L) up to a constant, and one D
condition. Expected number of binary designs ≈ exp((3/4) n ln n − O(n)). In the true problem:
log(# configurations) ≈ n ln n + O(n), and the ≈ 2n/ln(2n) prime conditions cost ≈ ln N each,
O(n) in total; expected number ≈ exp(n ln n − O(n)). So the conditions are vastly outnumbered by
the configurations; the theorem is "generically" true and the only real obstructions are local
(primes > N/3, odd groups in narrow windows, n ≤ 2). Solution counts (distinct, unordered sides):
1, 2, 2, 77, 214, (5969), (86738) for n = 3..9 (n ≥ 8 from Hoffman's table halved);
ln S(n)/(n ln n) = 0.39, 0.52, 0.57 for n = 7, 8, 9, increasing as predicted. CONJ: → 1.
**Hoffman convention (TESTED n ≤ 7):** Friedman's page (Hoffman's program) counts ordered sides;
its numbers are exactly twice ours for n = 3..7.

---------------------------------------------------------------------------------------------

## Literature (direction C)

Searched (web, 2026-12-19): zero-sum partitions; prescribed-sum partitions.
* Kaplan–Lev–Roditty (Discrete Math. 2009, "On zero-sum partitions and anti-magic trees") and
  Zeng (Integers, 2015), Cichacz–Suchan (arXiv 2203.09395, DMTCS): partitions of Γ \ {0} for a
  finite abelian group Γ into zero-sum subsets of prescribed sizes. Seen as search-result
  abstracts only. **Hypotheses do not match:** they partition *all* nonzero group elements with
  no choice of sign; we need a sign per element (each group = two parts of equal sum) and our set
  E(N) is a structured subset of Z, not a group.
* Chen–Fu–Wang–Zhou, "Partition of a set of integers into subsets with prescribed sums", Taiwanese
  J. Math. 9(4) (2005) (title and setting seen; theorem statement not retrieved): [1, n] into
  parts with prescribed *sums*. We prescribe *sizes* and require zero signed sums: not applicable.
* From memory, unverified: Skolem (1957) / O'Keefe (1961): [1, 3m] splits into m triples
  a + b = c iff m ≡ 0, 1 (mod 4) (via Skolem sequences; hooked sequences for 2, 3 mod 4). This is
  exactly the L = 3 problem for an *interval*; E(N)'s L = 3 share is not an interval but two
  progressions, where the local rule R4 is simpler than Skolem sequences.
Conclusion: I found no published theorem from which (Z) — signed zero-sum partition of E(N) into
groups of prescribed sizes ≥ 3 — follows. The closest structural fact is classical (Schur triples
↔ Skolem), and it covers only the size-3 groups.

---------------------------------------------------------------------------------------------

## Framework M — the design-space map (capacities of the truncations of the tower)

"Capacity" = asymptotic density of the numbers that can be bases under the stated rule; a
scheme needs capacity ≥ 1/2. Level 1 = columns by odd part (one global moment, prime 2);
level 2 = classes coprime to 6, rows 3-smooth (two global moments). s_j = j-th 3-smooth number.

| scheme | rule per column/class | capacity | source |
|---|---|---|---|
| level 1, zero-sum groups | column usable iff ≥ 3 cells | **1/2 exactly** (critical) | R-density, PAPER |
| level 1, quads only | 4⌊L/4⌋ cells per column | 4/15 ≈ 0.267 | PAPER: ½·4·Σ_i 2^{−(4i−1)} |
| level 2, zero-sum groups | class usable iff ≥ 3 cells | 13/18 ≈ 0.722 | PAPER: ⅓(1 + Σ_{j≥4} 1/s_j) |
| level 2, quads only | 4⌊C/4⌋ cells per class | (4/3)Σ_i 1/s_{4i} ≈ 0.5556 | PAPER + `level2_capacity.py` (N ≤ 10⁶) |
| level 2, self-balanced parallelograms | multiplicative squares | ≤ 0.384 (N = 3000) | earlier work, RESEARCH_LOG 2026-12-05 |
| 7-smooth rows, parallelograms | | 0.537 (N = 12000) | earlier work |

Derivation (PAPER): class m (density 1/3 among m) has C(m) = j cells iff N/m ∈ [s_j, s_{j+1});
with f(j) cells used, capacity = ⅓ Σ_j f(j)(1/s_j − 1/s_{j+1}) = ⅓ Σ_j (f(j) − f(j−1))/s_j.

**Reading.** (1) *Quads only* — every exponent group a pair of chords with a common midpoint
(Framework G: reflections only, no N1 problem, no odd columns, no tile zoo) — is impossible at
level 1 (0.267) and possible at level 2 with slack ≈ 0.056. (2) Making the tiles also
*self-balanced* (no global moment at all) costs too much capacity at level 2 (≤ 0.384).
(3) The binary design sits at the unique point with **one** global moment and enough capacity,
which is why it is critical. **Trade-off (NEG-shaped, assumptions as in the table):** among
these truncations, "one global moment" forces the critical capacity 1/2 and odd groups (size 3
in half of the columns); "only reflection tiles" forces ≥ 2 global moments.

**Candidate (CONJ, untested): level-2 quads design.** Bases: the 4⌊C(m)/4⌋ smallest members of
each class m ≤ N/T (T ≈ 4.8 so that the count is n; the class of 3-smooth numbers fills the
count exactly), exponents: the rest, cut into quads {x, y+d | x+d, y} from equal-difference
pairs of the sorted list (above N/4 the gaps are ≤ 4, so ≤ 4 difference values and ≤ 4 parity
bits), two global moments balanced by flips + the 3-smooth class as absorber. This is the
square architecture of 2026-12-05 with 3-smooth instead of 7-smooth rows and with arbitrary
(not multiplicative-square) base quadruples. It removes every odd tile and every mod-4 case,
but replaces the 1-D absorber by a 2-D one whose contributions per quad are of size ~N unless
the four cells form a lattice parallelogram (which is the capacity-0.384 restriction).
Judgement: not more elegant than Design L; recorded so nobody re-derives it.

---------------------------------------------------------------------------------------------

## Round 2 — layer (T) of SYNTHESIS_1 vs Skolem/Langford (orchestrator's lead 1) and pictures (lead 2)

Notation: S = odd(N/4, N/2], V = 2S (≡ 2 mod 4, in (N/2, N]), B = odd(N/2, N]; E = S ∪ V ∪ B.

**K1 (PAPER) — the three triple types.** a + b = c needs 0 or 2 odd terms. v + v′ > N, and two
odd terms of B sum to > N, so every Schur triple in E is one of
  (I) s + s′ = v,   (II) s + v = b (forces v < 3N/4),   (III) s + b = v (forces v > 3N/4).
Each contains exactly one element of V and at least one of S.

**K2 (PAPER) — V is the currency of odd tiles.** A zero-sum tile has even element sum, so it
contains an even number of odd elements; an odd-size tile therefore contains an odd number
(≥ 1) of elements of V. Hence #(odd tiles) ≤ |V| = N/8 + O(1). With SYNTHESIS_1's cheapest
inventory (p, q) ≈ (0.0823 N, 0.0177 N) the odd tiles need ≈ 0.100 N of the 0.125 N available:
20% slack. (Consistent with T11/C4; this is the one-line form.)

**K3 (PAPER) — Skolem's residue condition is a parity law, and so is ours.** A partition of
[1, 3m] into Schur triples needs Σ[1, 3m] = 3m(3m+1)/2 even, i.e. m ≡ 0, 1 (mod 4); Skolem
sequences (pairs (a_i, b_i) partitioning [1, 2m] with b_i − a_i = i) give the triples
(i, a_i + m, b_i + m), so the condition is also sufficient. [Skolem: exists iff m ≡ 0, 1 mod 4;
hooked (O'Keefe): iff m ≡ 2, 3 mod 4 — statements as given by web-search summaries of
arXiv 1303.3421 Thm 2.1 and related theses; original papers not opened.] The analogue for us:
every tiled set has even sum. `parity_E.py` (TESTED 3 ≤ n < 4000, PAPER from the count of odd
numbers in (N/4, N]): **Σ E(N) is odd exactly for n ≡ 1, 2, 4, 7 (mod 8)**. So the parity of the
left-out exponent z (or of the extra element in the classes n ≡ 1, 2 mod 4) is dictated by n mod 8
— this is the parity law T5, and it is the *same* phenomenon as Skolem's mod-4 condition. The
program's four classes n mod 4 have a *different* origin (the count R1: |base cells| − n), so two
independent mod-4 phenomena overlap; neither is an artefact.

**K4 (PAPER) — no Skolem-type theorem is needed for the triples.** Layer (T) needs only a sparse,
partial selection of triples (≈ 0.08 N of the N/8 elements of V); leftovers go into quads. A
Skolem/Langford/hooked/Nowakowski theorem gives *exact* partitions of intervals, which is both
more than we need and the wrong shape (S, V, B are progressions with steps 2, 4, 2 in different
ranges). Explicit progressions already do it:
* type II, one family: s_i = σ + 2i ↑, v_i = v₀ − 4i ↓ ⇒ b_i = s_i + v_i = b₀ − 2i: **consecutive
  odd numbers** (Design L's A-triples). Capacity ≤ |V ∩ (N/2, 3N/4)| = N/16;
* type I, the interlocking-chord rule (results.md R4) read as reflections: each block of four
  consecutive odd numbers 8a+1, 8a+3, 8a+5, 8a+7 of S splits into the chords {8a+1, 8a+5} (midpoint
  8a+3) and {8a+3, 8a+7} (midpoint 8a+5); a chord with midpoint c pays with 2c ∈ V. Uses all of S
  and the half V ≡ 6, 10 (mod 16): N/16 triples, but two S-elements per triple.
Capacity bound (PAPER, from K1): with x triples of type I and y of types II/III, 2x + y ≤ |S| =
N/8 and x + y ≤ N/8; to reach 0.082 N triples one needs y ≥ 0.039 N single-S triples, i.e. type
II (≤ N/16, v < 3N/4) and/or type III (v > 3N/4). So any tiling mixes the two V-halves; a
single family cannot do it (the A-family alone stops at N/16 = 0.0625 N < 0.082 N).
Verdict on lead 1: the literature explains the *parity* residue (K3) but supplies nothing
for the selection itself, which is an easy sparse problem with 20% slack (K2).

**K5 (picture for lead 2).** Index S, V by i, j (s = σ + 2i, v = 2σ + 4j). Then b = s + v
corresponds to the weight i + 2j: type-II triples = rooks on the S × V board, no two in a row,
column, or line i + 2j = const ("semi-queens" with a slanted diagonal), below the line s + v = N.
The A-family is the anti-diagonal staircase of rooks. Type-I triples = chords of S reflected about
the points c with 2c ∈ V ("V = 2S: every even exponent is the double of an odd one and pays for a
chord around it"). With the walk/area picture (W) for layer (L), the whole tiling is: chords
(reflections) for quads and type-I triples, a rook staircase for type-II/III triples.
