# Cube gadgets: a general balanced building block

_2026-12-05. Status: the identity is **PROVEN in Lean** (`PowerProducts/Cube.lean`, `cube_balanced`,
axioms: propext only). The covering conjecture at the end is CONJECTURED._

## The identity

Let the 8 corners of the unit cube be v = (i, j, l) ∈ {0,1}³ and |v| = i + j + l.

- **Bases:** a multiplicative cube b(v) = g · xⁱ · yʲ · zˡ (g, x, y, z positive rationals such
  that all eight b(v) are positive integers).
- **Exponents:** an additive cube e(v) = e + iα + jβ + lγ (all eight positive integers).
- **Sides:** corner v goes on the left if |v| is even, on the right if |v| is odd.

**Claim.** ∏_{|v| even} b(v)^e(v) = ∏_{|v| odd} b(v)^e(v), for all parameters.

**Proof.** Take logarithms: log b(v) = log g + i log x + j log y + l log z is affine in v, and e(v)
is affine in v, so log b(v) · e(v) is a polynomial in (i, j, l) of degree ≤ 2 (using i² = i).
For any monomial missing some variable, say l, the alternating sum ∑_v (−1)^|v| (...) factors
through ∑_{l∈{0,1}} (−1)^l = 0. Every monomial of degree ≤ 2 misses a variable. ∎

(Over ℕ with integer ratios: b(v) = C · P_i · Q_j · R_l. The identity is
`C·P0·Q0·R0 ^ e · ...` — see the Lean target below.)

## Special cases already met

- **Twin-column gadget** (found first): bases {a, au, av, auv} × {m, m'}, exponents
  {q, q+6r, q+12r, q+18r} × {0, −2r}, i.e. four consecutive "twin pairs" r·{6k−1, 6k+1} of a row.
  Here x = u, y = v, z = m'/m — m, m' can be *any* two numbers, e.g. twin columns 6k−1, 6k+1.
- The AP gadget s^a (8s)^(a−d) = (2s)^(a+d) (4s)^(a−2d) is a *2-dimensional* relative: it works
  because both base and exponent are affine in one shared coordinate (degree 2 in 2 variables
  with the right signs). 2-cubes do not work in general; 3-cubes always do.

## Why this matters: the conjecture becomes a covering problem

Any pairing of a base cube with an exponent cube is balanced, and products of balanced
gadgets are balanced. Hence:

> **Covering conjecture (CC).** For every n ≥ n₀, {1, …, 2n} = B ⊔ E with |B| = |E| = n, where B
> is a disjoint union of multiplicative 3-cubes and E a disjoint union of additive 3-cubes,
> up to a bounded exceptional part handled by finitely many special gadgets
> (e.g. 1^e = 1 absorbs one exponent; exponent 1 absorbs a base).

Additive cubes are cheap: any 8 consecutive terms of an arithmetic progression form one
(e + i·d + 2j·d + 4l·d). Multiplicative cubes are the constraint: bases must come in families
like {1,2,3,6}·a × {m, m'} or {1,2,3,6,4,8,12,24}·a.

Counting heuristic (columns m = part of x coprime to 6, as in H1): bases ≈ cells of columns
m ≤ N/6 (19N/36 cells), exponents ≈ cells of columns m > N/6 (17N/36 cells; each row of those is
a union of twin pairs, i.e. of additive cubes); N/36 cells must move from the base side to the
exponent side. Whether the exact counts can always be met with cube-shaped base sets is the
open question; boundary effects at the thresholds N/t are finitely many per N but grow like
log² N.

## Lean target

```lean
theorem cube_balanced (C P0 P1 Q0 Q1 R0 R1 e α β γ : ℕ) :
    prodPow [(C*P0*Q0*R0, e), (C*P1*Q1*R0, e+α+β), (C*P1*Q0*R1, e+α+γ), (C*P0*Q1*R1, e+β+γ)] =
    prodPow [(C*P1*Q0*R0, e+α), (C*P0*Q1*R0, e+β), (C*P0*Q0*R1, e+γ), (C*P1*Q1*R1, e+α+β+γ)]
```

## Computational status of the covering conjecture (2026-12-05)

`scripts/cube_construct.py` builds solutions in which ≈ 99% of 1..2n is covered by cube gadgets,
for n = 2000..3400 (sampled every 200), with a fixed exceptional part of 32 numbers
(16 small 3-smooth bases with even total 2- and 3-adic valuation + 16 leftover exponents,
solved by a 2-equation CP-SAT model). For n ≤ 1800 the base side currently yields too few
cubes. Upper bounds on column-pure covers: 3-smooth rows ≈ 0.38 N (insufficient),
7-smooth rows 0.500 N (N = 3000), 0.537 N (N = 12000).

## Proof blueprint (what a universal proof along these lines needs)

1. **Lean glue (done):** `cube_balanced`, `prodPow_flatMap_balanced`, `Solution.ofPerm`,
   `isPermOfRange_iff`.
2. **Uniform base cubes.** An explicit rule, valid for all N ≥ N₀, choosing disjoint
   multiplicative cubes P × {k, k'} (P a parallelogram of 7-smooth rows, k, k' 7-rough columns).
   Packing efficiency only matters for small column types X = N // k (finitely many, a fixed
   table); for large X a block rule (e.g. s·{1,2,3,6}, s = 4^i 9^j 5^c 7^d) loses a vanishing
   fraction. Exact count control: drop cubes to hit the target.
3. **Uniform exponent cubes.** The complement is a union of row segments s·(7-rough ∩ (L, U]);
   7-rough numbers are periodic mod 210 (48 residues), so 8 consecutive terms of a residue class
   form an additive cube. Leftover ≤ 7 per residue per segment: bounded only if the number of
   row segments is bounded — the main technical risk.
4. **Exceptional part.** A fixed-shape gadget family for "small 3-smooth bases + large nearly
   equal exponents" (parity conditions known), proven once symbolically.
5. **Counting lemmas** for 7-rough numbers in intervals (periodicity mod 210 suffices; no prime
   number theory needed). This is what makes a Lean proof plausible: everything is defined by
   divisibility by 2, 3, 5, 7 and sizes, never by primality.

## Uniform proof architecture (2026-12-05, analysis; nothing here is PROVEN)

**Asymptotic base capacity.** The column-pure capacity tends to 1 − (48/210)·c with
c = Σ_X loss(X)/(X(X+1)) (see RESEARCH_LOG, "asymptotic base capacity"). Partial sum to X = 300:
c = 1.886, limit ≈ 0.569 if loss(X) stays bounded (observed loss(X) = 2 at X = 10, 30, 100, 300).

**Bounded loss is enough; a fixed loss set is not needed.** Let λ(X) ⊂ R_X be the uncovered rows
of column type X. These cells go to the exponent side. Columns with the same X form an interval
of k, so the cells s·k (s ∈ λ(X)) form row segments s·(7-rough ∩ (N/(X+1), N/X]). A segment
with ≥ 8 terms in a residue class mod 210 yields additive cubes (8-term APs, difference 210·s).
Only the X classes with fewer than about 8·48 columns (X ≳ √(N/1680)) leave a remainder,
and their total is O(√N) cells. The same holds for column-pair mismatches (one cell per X class) and
for count tuning (drop whole column classes). So the exponent side is "row segments + O(√N)
scattered cells".

**Absorbing scattered exponents.** A scattered exponent t can be put in an additive cube whose
other 7 corners lie in dense exponent rows (rows 1, 2, … for k > N/6): a parallelepiped with one
corner at t and 7 corners in [L, U] needs U ≥ 2L − t. Mod 2, the corners with |v| even have t's
parity, so both odd and even dense rows are needed. Each absorption uses 7 dense cells.

**Exceptional part without a solver.** n − 8c ≤ 7 pairs can be covered by fixed small gadgets:
- (1, e): 1^e = 1, any exponent;
- (s, 2e) | (s², e): s^(2e) = (s²)^e;
- s^a (8s)^(a−d) = (2s)^(a+d) (4s)^(a−2d): bases s·{1,2,4,8}, exponents a 4-term AP.
These make a construction with no CP-SAT repair possible in principle, if the exponent side can
be cut exactly into cubes plus these shapes.

**The real obstacle: the threshold n₀.** With the crude constants above (≈ 336 leftovers per
row segment, √N scattered cells, 7 dense cells per absorption) the argument needs N in the
millions or more before every inequality holds. A computer can't close that range with Lean
certificates (≈ 2–8 s each, plus construction time). Yet the actual construction leaves only
16–32 exceptional numbers at n ≈ 2000–10000. A proof therefore needs either
(a) a sharp, explicit exponent-side rule whose leftover is provably bounded by a small constant, or
(b) a different reduction for moderate n.
Recommended next experiment: replace the greedy exponent cubes and the CP-SAT repair by an
explicit rule (residue-class APs + absorption + the three small gadgets above) and measure for
which n it succeeds. That rule is what a proof would formalise.

## Two observations for a formal all-n proof (2026-12-05, analysis)

**1. Single-column parallelogram gadgets with a global balance (more flexible than cubes).**
Take one column k, a row parallelogram (a, au, av, auv) and an additive parallelogram of
exponents (e, e+α, e+β, e+α+β), with corners (a·k, e) and (auv·k, e+α+β) on the left and
(au·k, e+α), (av·k, e+β) on the right. The log-imbalance (left − right) is exactly
β·log u + α·log v. The column factor k cancels, and α, β may have either sign. So any family of such
gadgets is balanced iff Σ (β·u + α·v) = 0 in ℤ⁴, the exponent vectors over the primes 2, 3, 5, 7.
A cube is two such gadgets with opposite contributions (columns k, k′, same shape). The
generalisation needs no column pairing and uses 4-element exponent sets, at the price of one
global linear condition, which a small correction gadget can meet if the gadgets are chosen in
nearly cancelling ±pairs.

**2. N → N + 1 changes one column only.** Write N + 1 = s·k (s 7-smooth, k 7-rough). Going
from N to N + 1 changes only column k, whose row set gains its new maximum s. So any
construction defined column-by-column from a fixed packing table packing(X) changes locally
with N, and its base count can be tracked incrementally. For a formal proof this suggests
(a) a construction given as a Lean function of n with a general correctness proof,
(b) the counting inequality "capacity ≥ n" proved for n ≥ n₁ analytically, with n < n₁
checked by an incremental kernel computation (O(n₁) steps instead of O(n₁²)). Error terms
row by row (one interval of 7-rough numbers per row s, error ≤ 24 each, ~|R_N| rows)
put n₁ around 10⁵–10⁶ with crude constants, which is too large for per-n certificates but
maybe within reach of (b).

## Refined architecture: bases below A, a full top interval of exponents (2026-12-05, analysis)

Choose A < N with column-pure base capacity(A) ≥ n (asymptotically A ≈ 0.88 N; at N = 12000
about 0.93 N). Bases: cubes inside [1, A] only. Exponents E = (A, N] ∪ L, where L = cells of
[1, A] not in base cubes:
- columns k > A/X₀ (small column types) entirely: rows s ∈ R_{X₀}, one segment
  s·(7-rough ∩ (A/X₀, A/s]) each, i.e. boundedly many row segments;
- loss cells λ(A//k)·k of base columns (bounded per column; structured if λ is "stable").

Three exact tools for the exponent side:
1. **Top interval.** (A, N] is a full interval; any 8 consecutive integers form an additive
   cube (8-term AP), so it is cut exactly once its size is ≡ 0 mod 8 (adjust A).
2. **Row segments.** If k is 7-rough then so is 210m − k. Pairs (k, 210m − k) all have sum
   210m, so any two of them form an additive parallelogram. The 48 rough residues of one
   period pair up into 12 parallelograms P_j, and P_j ∪ (P_j + 210) is a cube: **two full
   periods of 7-rough numbers (96 numbers) split exactly into 12 additive cubes**, in any row
   (scaled by s). A row segment leaves only O(1) numbers at its two ends.
3. **Absorption.** Leftover pairs (t, t + γ), (t′, t′ + γ) from L (equal difference, |t − t′|
   small) plus 4 numbers of the top interval form a cube; single leftovers t ≥ 2A − N can be
   absorbed by 7 top-interval numbers.
What is missing for a proof: a packing table with stable loss sets λ(X), explicit end-of-row
bookkeeping, and the count n₀ from which all inequalities hold. If n₀ comes out near 10⁵, per-n
certificates below n₀ are too expensive (see the "two observations" section).

## Exponent side by equal-difference 4-APs (2026-12-05; analysis + computation, not PROVEN)

**Observation (immediate from the cube identity).** An additive 3-cube is F ∪ (F + r) for an
additive square F = {x, x+p, x+q, x+p+q}. A 4-term AP {x, x+d, x+2d, x+3d} is a square
(p = d, q = 2d). Hence **any two disjoint 4-APs with the same difference d form an additive
cube**: x + {0, d} + {0, 2d} + {0, y − x}, wherever they sit. `cube_balanced` already covers this
(it allows any a, b, c), so no new Lean is needed.

This reduces the exponent side from "cut E into 3-cubes" (8 elements, 3 free parameters per
cube, all inside E) to "cut E into 4-APs, then fix the parity of each difference". 4-APs are much
easier to find, and the pairing is global (the two APs need not be close).

**Structure of E under the tiling base rule.** Write s(x) for the 7-smooth part of x and M(s) for
the maximum of the tile of s. Then E = {x ≤ N : x > A·s(x)/M(s(x))} (minus the reserve and the
cells of unpaired tiles). E is upward closed inside each smooth class: if x ∈ E and y > x has
s(y) = s(x), then y ∈ E. In particular x + j·210·s(x)·t ∈ E for x ∈ E, as long as it is ≤ N.
E is sparse below A/6 (only rough numbers with M/s large), dense in (A/2, A] and full on (A, N].

**Greedy used** (`exponent_cubes_ap` in `research/scratch/tiling_construct.py`):
1. *Hard elements first, in pairs.* The 7-smooth exponents (isolated: cells of unpaired tiles or
   cut cubes) and the top 64 numbers. Take two of them, x and y, and use the smallest d such that
   both APs x + {0..3}d and y + {0..3}d lie in E. They are paired by construction.
2. *Everything else, ascending.* Take a 4-AP through the current element (in any of the 4
   positions, so earlier leftovers are picked up) with d ≤ 512. Prefer a d whose AP count is odd
   so far (this completes a pair), then the smallest d.
3. Pair the APs of each difference into cubes.

**Measured** (pure E from the rule, A = 0.951 N; `research/scratch/exponent_structure.py`):
ascending greedy without parity preference leaves 412 elements at N = 30000 (4 singles, but 102
differences with an odd count). With the parity preference it leaves 12 at both N = 10000 and
N = 30000. Inside the full construction at n = 12500 the old greedy was 5 cubes short; the new
one gets all 1559 cubes, leaves 28 elements, and the reserve repair succeeds.

**Why this matters for a uniform proof.** Parity is a finite, global bookkeeping problem (one
bit per difference), and 4-APs live inside each smooth class: s·k, s·(k + 210t), … are all in E
once the first one is. A provable version could (a) cut each class E_s into 4-APs of difference
210·s·t (residue classes mod 210), (b) move the O(1) boundary elements of each class with
cross-class APs of small difference, and (c) fix parities with a bounded gadget. Step (b) is
where a density argument is needed; it is the open part.
