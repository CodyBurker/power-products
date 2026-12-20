# UNIFY — are the devices of the proof instances of one principle? (Agent U, 2026-12-20)

Task: MISSION_ADJUSTMENT_2 §5 (unifying structure), the geometric half of §6, the acceptance test
§7. Labels: PAPER (complete proof in this file), TESTED (script and range stated), LEAN, CONJ,
OPEN, obstruction. Scripts in this directory: `verify_u.py` (every numbered check below, ~20 s),
`predict.py`, `frame_bal.py`, `variants.py` (generality tests, §5). Notation: N = 2n; a *column*
is the set of numbers with one odd part; the *level* of a cell is its 2-adic valuation;
E = S ∪ B ∪ V the exponents (S = odd numbers in (N/4, N/2], B = odd numbers in (N/2, N],
V = 2S), O = S ∪ B; a *tile* is a signed zero-sum set of exponents on consecutive cells of one
column, D its 2-adic contribution.

## 0. Answer in one paragraph

Yes for the *cancellation* devices, no for the *supply*. Zero-sum identities, the adjustable
quadruple, the three orders of a triple, mirroring and the power-of-two balance are one
statement, the **parallelogram lemma** (§1.1): four (cell, exponent) pairs at the corners of a
parallelogram in the plane (exponent, level) cancel up to the factor 2^(aq+bp), the polar form
of the quadratic form exponent × level on the two edge vectors; a triple is a parallelogram with
one corner on the axis "exponent 0". Doubling columns, the modular packing, the counts N/15,
N/30, N/60, N/120 and the map Φ are one picture, the **ruler board** (§1.4): the numbers 1..N
are the interval (N/2, N] with a tower of height v₂(x) + 1 under each x; the height class of a
tower is the lowest non-zero hexadecimal digit of x. The interval fractions of Tiling v3 are
explained by two facts (§1.5): 2/3 of the base towers have odd height, and a run of triples
without gaps is either a **fold** {c − r, c + r | 2r} or a **slide** {r − δ, r + δ | 2r}; one
of each is needed, and placing them without gaps cuts S into thirds. What does **not** reduce to a
principle is the existence of the tiling itself: a tiling cannot be local (§1.7: at least
N/48 − O(log N) odd tiles must join exponents more than N/12 apart, so some macroscopic interval
structure is forced), there is no global involution, and the polynomial formulation restates
the problem without solving it (§2). Verdict (§6): the three-layer frame is the natural one;
with the two unifications it compresses to four ideas plus one technical lemma (closure) and
four forced exceptions — Tier B, not yet Tier A.

## 1. Unifying statements that are proved

### 1.1 The parallelogram lemma (LEAN `Parallelogram.lean`; PAPER; TESTED `verify_u.py` §1–2)

Work in one column: cells g·2^ℓ (g odd, ℓ the level). A cell at level ℓ carrying the exponent e
with sign ε contributes the factor (g·2^ℓ)^(εe); call (e, ℓ) a *corner* with sign ε.

**Lemma P.** For integers c, a, b, j, p, q (and any g, and any ratio r in place of 2)

    (g r^j)^c · (g r^(j+p+q))^(c+a+b)  =  (g r^(j+p))^(c+a) · (g r^(j+q))^(c+b) · r^(aq + bp).

In words: the four corners z, z+u, z+w, z+u+w of a parallelogram, z = (c, j), u = (a, p),
w = (b, q), with signs + − − + (z and z+u+w against z+u and z+w), contribute exactly
2^(B(u,w)), **B(u, w) = aq + bp**, whatever z and g are.

*Proof.* The exponent of g is c + (c+a+b) − (c+a) − (c+b) = 0. The exponent of r is
Q(z) + Q(z+u+w) − Q(z+u) − Q(z+w) for the quadratic form Q(e, ℓ) = e·ℓ, and the second
difference of a quadratic form is its polar form: Q(u+w) − Q(u) − Q(w) = aq + bp. ∎

LEAN: `parallelogram_defect` (pattern + − − +), `parallelogram_defect'` (pattern − + + −),
and the special cases `triple_defect_svb`, `triple_defect_sbv`, `ap_quad_four`, `ap_quad_zero`,
`slide_defect`; each is one `ring`, `#print axioms`: propext only.

Two conventions make it universal. A corner with exponent 0 contributes 1 wherever it is, so it
needs no cell (a **ghost corner**). Two coincident corners with opposite signs cancel.

Everything the balance layer uses is a corollary (each line checked by `verify_u.py` §2):

1. *Zero sum.* The exponents of a parallelogram satisfy c + (c+a+b) = (c+a) + (c+b): every
   parallelogram is a tile, wherever it sits in its column (D does not depend on j).
2. *The quad and its eight orders.* {A, A+a+b | A+a, A+b} occupies four consecutive cells iff
   {0, p, q, p+q} are consecutive integers: (p, q) = ±(1, 2), ±(2, 1) (sign pattern + − − + by
   level) or ±(−1, 2), ±(2, −1) (pattern − + + −). So D ∈ ±{2a + b, a + 2b, 2a − b, 2b − a},
   independent of A. The other 16 placements are not parallelograms and their D moves with A.
3. *The adjustable quadruple.* For an arithmetic progression (a = d, b = 2d):
   D ∈ {0, ±3d, ±4d, ±5d}. This is C's Q1 / G's block quad / F's B1.
4. *The triple and its three orders.* {s, v | s+v} is the parallelogram with z = (0, ·): the
   three real corners are on consecutive cells iff (p, q) ∈ ±{(1, 2), (2, 1), (1, −1)}, and
   D = sq + vp ∈ ±{2s + v, s + 2v, v − s}: C's parity table. It is never 0 (s ≠ v), which is
   F's T4 ("a triple is never balanced"): *the ghost corner pins the parallelogram to the axis*,
   so a triple is translation invariant in level but not in value.
5. *Mirror.* Reversing the levels replaces (p, q) by (−p, −q): D ↦ −D. Reflecting the values
   does the same; a half-turn of the plane (both) keeps D.
6. *Self-cancelling tiles* are the isotropic pairs B(u, w) = 0, i.e. a : b = −p : q. On four
   consecutive cells this forces b = 2a or a = 2b: only arithmetic-progression quads can have D = 0. The
   LEAN identities `gp_ap_balanced`, `parallelogram_balanced`, `triple_balanced`
   (`research/elegant/Binary.lean`) are exactly the isotropic cases of Lemma P.
7. *Duality.* B is symmetric in (exponent differences) ↔ (level differences): the adjustable
   quad is "arithmetic progression × geometric progression", and D/d is the covariance of rank
   and level under the signed measure of the tile.

So the "common cancellation theorem" asked for in §5 of the adjustment exists and is one
line: **tiles are parallelograms; odd primes see the projection to the exponent axis (a
parallelogram of numbers, sum 0); the prime 2 sees the polar form.**

### 1.2 One identity instead of three (PAPER; TESTED `verify_u.py` §3)

Let T(x) = Σ ε x^e be the generating polynomial of the signed exponents of a tile.

* A set with as many + as − is zero-sum iff (1 − x)² | T(x), iff T is an integer combination of
  parallelograms x^c (1 − x^a)(1 − x^b). With one more element on one side: iff
  (1 − x)² | T ∓ 1 (the ghost corner x⁰).
* Tiling v3's tiles (g/TILING3.md §3):
  quad (I2): x^c (1 − x^a)(1 − x^b);
  triple (I1): 1 − (1 − x^s)(1 − x^v);
  six (I3, y ≡ 1 mod 4): −x^y (1 − x)(1 − x²)(1 − x³) = x^y [x(1 − x⁴) − (1 + x⁴)(1 − x²)];
  five: 1 − (1 − x^s)(1 − x^v) + (1 − x⁴)(x^b − x^X).
* Read as *dominoes* (a pair with its difference; x^c(1 − x^d) has difference d): every tile is
  a set of dominoes whose signed differences add to 0, plus at most one ghost: quad d − d;
  **six 4 − 2 − 2** (one V-domino against two O-dominoes: the two chains have steps 4 and 2);
  five = triple + (4 − 4); triple = the dominoes (0, s) and (v, s+v).

So I2 is the identity, I3 is I2 with three pairs, the triple of I1 is I2 with a corner at 0, and
"AP + AP = AP" is the remark that the identity is linear in its parameters, so a family of
tiles whose corners are affine in an index stays a family of tiles (a *run*).

### 1.3 The generating-function form, and what it does not do (PAPER)

For a column k let G_k(x, y) = Σ_cells ε x^(exponent) y^(level), G = Σ_k G_k. Then

    ∏ a^(εe)  =  ∏_k k^(∂ₓG_k(1,1)) · 2^(∂ₓ∂_yG(1,1)).

For an atom A = x^c y^j (1 − x^a y^p)(1 − x^b y^q): ∂ₓA(1,1) = 0 and ∂ₓ∂_yA(1,1) = aq + bp;
for a ghost y^ℓ both vanish. Hence: *if every G_k is a sum of atoms modulo ℤ[y], the two
products are equal iff Σ_atoms (aq + bp) = 0.* In one variable (P_k(y) = Σ_i w(k2^i) y^i, w the
signed exponent): a design is a solution if (1 − y) | P_k for every k and (1 − y)² | Σ_k P_k.
Abstractly: with I the augmentation ideal of ℤ[ℤ²], tiles live in I² (+ ghosts), the 2-adic
functional is the linear form "eℓ" on I²/I³ ≅ Sym²(ℤ²), and Thue–Morse blocks (§1.6) lie in I³.

This is a correct one-line divisibility criterion, and it derives I1–I3 and the quad values from
one polynomial identity. It is **not** a proof device for existence: the condition that the
exponents are a permutation of E is not an algebraic condition on G (§2, F1).

### 1.4 The ruler board: the better coordinate system (PAPER; TESTED `verify_u.py` §4, §5, §8)

**Top coordinates.** Every y ≤ N is x/2^i for a unique *top* x ∈ (N/2, N] and 0 ≤ i ≤ v₂(x)
(double y until it exceeds N/2). So the board is the interval (N/2, N] with a tower of height
v₂(x) + 1 hanging from x: the heights are the ruler sequence 1 2 1 3 1 2 1 4 …. Then

* exponents = the towers of height ≤ 2: all x ≢ 0 (mod 4) in (N/2, N] (B and V) and the halves
  of the x ≡ 2 (mod 4) (S). Bases = the towers under the multiples of 4. Exponent chains and
  base columns are the same object: towers of the ruler, separated only by height (≤ 2 or ≥ 3).
* **Exact digit formula.** With N = Σ b_i 2^i: the number of towers of height exactly h is
  **c_h = ⌊N/2^(h+1)⌋ + b_(h−1)**. *Proof.* The multiples of 2^j in (N/2, N] number
  A_j = ⌊N/2^j⌋ − ⌊N/2^(j+1)⌋ = ⌊N/2^(j+1)⌋ + b_j, and c_h = A_(h−1) − A_h. ∎
  (S3/F3's doubling law c_L(2N) − 2c_L(N) = b_(L−2) − 2b_(L−1) + b_L is its difference.)
* **The four classes.** |E| = c₁ + 2c₂ = n + d₀ − d₁, where d₁d₀ are the last two binary
  digits of n: the surplus 0, +1, −1, 0 of exponents over n for n ≡ 0, 1, 2, 3 (mod 4) is "last
  digit minus second-last digit" (R1 in one line).
* **Half and half.** Height-h towers hold h·N/2^(h+1) cells: 1/4 + 2/8 = 1/2 = Σ_(h≥3) h/2^(h+1).
* **Hexadecimal digit.** For a base tower (4 | x) the height mod 4 is read off the lowest
  non-zero hexadecimal digit u of x: u ∈ {4, 12}: height ≡ 3; u = 8: ≡ 0; u odd: ≡ 1;
  u ∈ {2, 6, 10, 14}: ≡ 2 (in the last two cases u is not the last digit). Hence the numbers of
  towers of height ≡ 3, 0, 1, 2 (mod 4) are N/2 times (2, 1, ½, ¼)/15, i.e.
  **N/15, N/30, N/60, N/120** (ratio 8 : 4 : 2 : 1, sum N/8), with error ≤ ¼·log₂N + 2 each
  (by the digit formula each height contributes an error b_(h−1) − {N/2^(h+1)} ∈ (−1, 1];
  TESTED: every even N < 6000 and samples to 10⁶, worst error 0.241·log₂N). This is G's
  counting lemma C3 with half the error and no computation; the picture is self-similar under
  x ↦ 16x. The fractions 1/12, 1/60, 1/120 of the task statement are the base-16 geometric
  series 1/16 + 1/64 + … = 1/12 (odd heights), and so on.
* **Φ.** In top coordinates Φ is x ↦ 2x ± 2^(v₂(x)): each tower is replaced by two towers of the
  same height, and the image of (N/2, N] is (N, 2N] up to O(log N) tops at the two ends
  (TESTED N < 3000). The boards for N and 2N are two windows of one infinite ruler.

### 1.5 Where the interval fractions come from: fold and slide (PAPER; TESTED `verify_u.py` §5, §6, §9, §11)

A triple contains exactly one element of V, say 2r with r ∈ S, and two odd numbers x < y; then
x + y = 2r or y − x = 2r. (For odd x < y exactly one of (x+y)/2, (y−x)/2 is odd.) So:

> **a triple is a chord {x, y} of the odd chain whose centre or whose radius is an element r
> of S, together with 2r.**

**Proposition R (gap-free runs).** Let (x_i, y_i, r_i) be a run of triples in which x, y and r
each run through *consecutive* elements of their chains. Then the run is either
a **slide** {r − δ, r + δ | 2r} (centre type; x, y, r move together; constant radius δ) or
a **fold** {c − r, c + r | 2r} (radius type; y and r move against x; constant centre c).
*Proof.* The three slopes are ±2. x + y = 2r forces slope(x) = slope(y) = slope(r);
y − x = 2r forces slope(y) = slope(r) = −slope(x). ∎

G's two runs are exactly these (formulas of TILING3 §4, v3.0, checked in `verify_u.py` §6):
the A-run is the fold with c = (s_i + b_i)/2 constant and v_i = 2·s_(a−1−i) — *each s is
paired with its mirror image inside the same interval*; the C-run is the slide with radius
2·#(C-triples) + 2h whose centres are the free run R1 (for h = 1: its S-part). In v3.1 the
same two shapes occur with other parameters (table below). Moreover **the invariant of a run
is its 2-adic weight**: with the
V-element on the middle cell a slide triple has D = ±2δ; in the order (s, v, b) a fold triple
has D = ±2c. Both are constant along the run, so two triples of one run cancel exactly when one
is mirrored (in v3.0 the slide's small weight 2δ = N/6 is what G's balance uses as N/24 equal
weights; in v3.1 it is 2δ = N/3).

**Why thirds.** S supplies two resources, |S| of each: its *elements* x and its *labels* r
(the V-element 2r). By §1.4, 2/3 of the base towers have odd height (heights 3, 5, …: N/16,
N/64, …, together N/12; heights 4, 6, …: N/32, N/128, …, together N/24), so the demand is
m = (2/3)|S| triples (up to O(log N)); a chord with its upper end in B uses one element and
one label. A fold's labels lie in the lower half of S (y = x + 2r ≤ N and x > N/4 force
r < 3N/8), a slide's centres in the upper half (y = 2r − x > N/2 and x > N/4 force r > 3N/8);
each half holds only |S|/2 = N/16 < m labels (this is the bound "one orientation holds ≤ N/16"
of E, F, G), so both shapes are needed, a + c = m with a, c ≤ |S|/2. Asking for a layout without
gaps in S then gives **a ≈ c ≈ |S|/3: S is cut into thirds S₁ < S₂ < S₃**, the fold's labels
being S₁ and the slide's centres S₃, in both versions of G's design (v3.0: `verify_u.py` §6;
v3.1: §11, the formulas of TILING3 §4 rebuilt independently, every n in [726, 6000], positions
within 1.75·log₂N of the stated fractions; a and c agree with G's builder on 325 sampled n):

| | Tiling v3.0 (6fa3dcc; the fractions of the task) | Tiling v3.1 (64b3bf3) |
|---|---|---|
| fold: labels r | S₁ = [1/4, 1/3] | S₁ |
| fold: left ends x | S₁ (folded onto itself: c − S₁ = S₁, centre c = 7/12) | S₂ = [1/3, 5/12] (centre c = 2/3) |
| fold: right ends c + S₁ | [5/6, 11/12] | [11/12, 1] (flush with N − 1) |
| slide: centres r | S₃ = [5/12, 1/2] | S₃ |
| slide: left ends x | S₂ (radius δ = 1/12) | S₁ (radius δ = 1/6) |
| slide: right ends S₃ + δ | [1/2, 7/12] | [7/12, 2/3] |
| exact condition fixing a, c | free S = the slide's centres: c = \|S\| − m, a = 2m − \|S\| | the fold's b ends at N − 1 |
| V used by triples | 2S₁ = [1/2, 2/3], 2S₃ = [5/6, 1] | the same |
| free V = 2S₂ = [2/3, 5/6] | sixes at its bottom [2/3, 11/15] | sixes at its top [23/30, 5/6] |
| fives (N/60 fold triples, b shifted by 4) | [53/60, 11/12] | at the bottom of the fold's b |
| free elements of S | S₃ (= R1) | S₃ (merged with [1/2, 7/12] into the run P) |

(Fractions of N; 8 numbers × N/120 windows = N/15 for the sixes, 2 × N/60 = N/30 for the
fives.) All ten fractions of v3.0 (1/4, 1/3, 5/12, 1/2, 7/12, 2/3, 11/15, 5/6, 53/60, 11/12) and
the eight of v3.1 are thereby accounted for by: 2/3 (odd towers), one fold and one slide, and
the hexadecimal counts N/60, N/120. The two versions differ only in which third the left ends
use and in the choice of c and δ inside their allowed ranges; nothing is tuned.

**The family behind it (PAPER).** These designs are points of a family (fractions of N): a
fold with labels [1/4, 1/4 + η] and centre c ∈ [1/2 + η, 3/4 − η] (v3.0 takes the least c, v3.1
the largest), plus a slide with centres (1/3 + η, 1/2] and a radius δ that keeps the four
intervals of ends apart. If the right ends may lie in S the fold can shrink: with the fold
folded onto itself, δ ∈ [1/12 − η/2, 1/12], and at η = 0 the fold disappears and δ = 1/12 is
forced: the **single slide**

    (r − N/12) + (r + N/12) = 2r,   r ∈ S, r > N/3

gives all N/12 triples by one formula (left ends (N/4, 5N/12], right ends (5N/12, 7N/12]) and
uses S exactly — zero slack: with m centres it needs an even radius δ with m ≤ δ ≤ 2(|S| − m),
so it exists only when 3m ≤ 2|S|, and 3m − 2|S| fluctuates with the binary digits of N (it
takes both signs, range [−14, 13] for N < 20000; `verify_u.py` §9b).
G's points η = 1/12 are the relaxed members (slack N/40 in V; all right ends in B) where S is
tiled without gaps. So the *shapes* are forced (Proposition R + the count 2/3); the *position
in the family* is a choice, made to gain slack. (The single slide escapes the bound N/16 only
by putting right ends inside S, i.e. by spending two elements of S on some triples.)

### 1.6 Equality from symmetry: the Thue–Morse principle (PAPER; TESTED `verify_u.py` §6, §10)

* A sign pattern on m consecutive cells with Σε = 0 and Σε·ℓ = 0 (a *doubly balanced*
  pattern: D invariant under value translations) exists iff **4 | m** (a subset of size m/2 of
  {0..m−1} with sum m(m−1)/4 needs m ≡ 0 mod 4; conversely concatenate + − − +). This is the
  common source of the three fours of the proof: the quad is the smallest coin, heights are
  measured mod 4, and the board is self-similar in base 16 = 2⁴. In particular a six is never
  a coin (its D always moves with its position on the number line; G's |D| = y + 11).
  B's clock is the same count: a tower filled by parallelograms has
  height = 4·(parallelograms) − (ghost corners) − 2·(cancelled pairs of corners), so a triple
  has charge −1, a five +1, a six ±2, and **every tower of odd height contains a ghost corner**.
* Let h_r(z) = ∏_(i<r) (1 − z^(2^i)) (Thue–Morse signs). A block of 2^r consecutive cells
  carrying an arithmetic progression in increasing order with these signs is
  x^c y^j h_r(x^d y), a tile for r ≥ 2, with D = d·h_r''(1): 4d for r = 2 (the AP quad) and
  **0 for r ≥ 3** (an AP octet in Thue–Morse order cancels itself).
* The same one level up: if a run of tiles has D affine in the index (every run of §1.5; G's
  sixes; fives whose pairs are taken along a run), four consecutive tiles oriented + − − +
  cancel exactly; a dependence of degree r is cancelled by Thue–Morse blocks of 2^(r+1) tiles.

So the bulk of the design is balanced *by symmetry*: runs cancel in pairs (constant D, §1.5)
or in fours, AP quads can be set to 0, and what is left to steer is a bounded number of tiles
(at most 3 per run, plus the closing quads). The greedy scale and the bank (G §7, C) are needed
only for this O(1) remainder — but they are needed (§2, F4).

### 1.7 Non-locality: why no coordinate system removes the intervals (PAPER; obstruction; TESTED `verify_u.py` §7)

Call the exponents above N/2 *top* elements (B ∪ V).

**Lemma N.** A zero-sum tile of odd size 2j + 1 in E(N) containing at most one element of S has
two top elements, on opposite sides, that differ by more than N/(4j). (Triples: more than N/4.)

*Proof.* Let P, Q be the two sides and match top elements of P with top elements of Q until one
side runs out. (i) No element of S: the sides have different sizes; the unmatched tops of the
larger side sum to more than N/2, so the matched differences (at most j of them) sum to more
than N/2. (ii) One element s ∈ S (N/4 < s ≤ N/2): there are 2j tops. If they split j + j, the
matched differences sum to ±s, of absolute value > N/4. Otherwise one side has at least two
more tops (their sum exceeds N), and the matched differences, at most j − 1 of them, sum to
more than N − N/2. (There is always a matched pair: a side without top elements would be
empty or the single element s, and could not balance the other side.) In every case some
matched pair differs by more than N/(4j). ∎
(Exhaustive check, N = 48, 64, 80, 96, sizes 3 and 5: minimal spans 13, 17, 21, 25 > N/4 and
8, 10, 12, 14 > N/8.)

**Theorem N (no local design).** In any tiling of E(N) with tiles of size ≤ 7 stacked on the
towers (so every tower of odd height contains an odd tile), at least **N/48 − O(log N)** odd
tiles contain two top elements more than N/12 apart; if every odd tile contains an element of S (all triples;
G's fives), at least N/24 − O(log N).

*Proof.* An odd tile whose top elements lie in a window of length N/12 has ≥ 2 elements of S
(Lemma N, j ≤ 3). There are ≥ m = N/12 − O(log N) odd tiles and |S| = N/8 + O(1), so at most
|S|/2 are of that kind: m − |S|/2 = N/48. If each of the others uses ≥ 1 element of S:
2·(local) + (non-local) ≤ |S| gives non-local ≥ 2m − |S| = N/24. ∎

Consequences. (1) No tiling is a bounded-range pattern on the ruler; in particular there is no
translation-covariant rule "tower x takes exponents near x and x/2" (it would need N/6 elements
of S, there are N/8). (2) A positive fraction of the triples must be long chords, and a run of
long chords is an affine map between macroscopic intervals: interval boundaries at fixed
fractions of N are unavoidable; coordinates can only make them natural (§1.5). (3) It is the
quantitative form of N1/T9c ("odd columns need two scales").

## 2. Candidate principles that fail, and exactly why

**F1. "Equality is a one-line divisibility."** True as a criterion (§1.3), empty as a
construction: the criterion is linear in the signed measure, while "the exponents are each
element of E once" is a permutation constraint. The algebra produces tiles, not tilings.

**F2. "The construction is a signed measure with vanishing moments made of Thue–Morse atoms."**
False as stated. The measure has vanishing 0th moment *per column* and vanishing mixed moment
globally; only the quads (and octets) are doubly balanced atoms. Three exact reasons:
(i) towers of height 3 force triples, and a triple is a parallelogram with a ghost corner —
its D is never 0 and never translation invariant in value (§1.1.4); (ii) doubly balanced
patterns exist only in sizes divisible by 4 (§1.6); (iii) quads alone cover at most 4/15 of the
demand (E, Framework M). What is true: every tile is a second difference in the exponent
coordinate; the coins are second differences in both coordinates.

**F3. "A self-similar local rule on the ruler" (Φ-fixed point, translation covariant).**
Impossible by Theorem N (S-budget N/6 > N/8). Φ-invariance alone only forces *runs* (D2's Run
Lemma): Φ maps a fold with centre c to a fold with centre 2c and a slide to a slide.

**F4. "Equality follows from a global involution."** No involution of {1..N} exchanges the two
sides: x ↦ N + 1 − x fixes no solution for n = 6, 7 and a sample at n = 8 (E), and inside the
frame mirroring a whole column is not a symmetry of the exponent set. The reflections that exist are local: the fold
is symmetric under x ↦ 2c − x (c = 7N/12: it exchanges s_i and b_i, nothing else in the
design); every quad is symmetric about its own centre; the chain O has no distinguished centre
for the design (the reflection about 5N/8 maps the fold's S₁ onto the free run R4). The correct
statement is §1.6: the bulk cancels by the mirror and Thue–Morse symmetries and a bounded
remainder is steered. A remainder cannot be avoided by symmetry alone: the number of tiles in
a run is not divisible by 4 in general, a six is never a coin, and the parity of Σ D must be
set by hand (one triple in another order, §1.1.4).

**F5. "Φ plus one symmetry determines the tiling."** Not uniquely. Φ + gap-freeness determine
the two shapes (Proposition R); the count 2/3 and "S without gaps" determine G's point; but the
family of §1.5 (and designs with sixes replaced by pairs of triples: demand N/10 triples,
capacity N/8 labels) are equally Φ-invariant. The run *lengths* are not Φ-covariant either
(G §9, D2: the counts follow the binary digits of N, §1.4).

**F6. "The same principle with other bases."** Lemma P holds for every ratio r, but a tower
design needs every base in a tower of height ≥ 3 with zero-sum groups of size ≥ 3, and the
cells of such towers have density (3r − 2)/r³: exactly 1/2 for r = 2 and 7/27 for r = 3 (E,
Framework R; in ruler terms Σ_(h≥3) h·(r−1)²/r^(h+1)). Half of the numbers must be bases, so
only r = 2 works, with zero slack — which is the source of the four residue classes (§1.4).

## 3. The proof in the best coordinates

### 3.1 Five sentences

1. Hang every number ≤ 2n in a tower x, x/2, x/4, … under a top x in (n, 2n]: towers of height
   ≥ 3 are the bases, the cells of the shorter towers are the exponents — exactly half and half.
2. In a tower, four (cell, exponent) pairs at the corners of a parallelogram — exponents
   A, A+a, A+b, A+a+b on cells j, j+p, j+q, j+p+q — cancel except for the factor 2^(aq+bp); a
   corner with exponent 0 costs nothing, which gives triples s + v = b.
3. So it suffices to cut the exponents into such tiles and stack them on the towers: one triple
   on a tower of height ≡ 3 (mod 4), a five or a six for heights ≡ 1, 2, quads elsewhere.
4. The triples come from two motions of the small odd numbers S, cut into thirds: a fold
   (c − r) + 2r = c + r for r in the first third, and a slide (r − δ) + (r + δ) = 2r for r in
   the last third; everything else is consecutive pairs, and two pairs with the same
   difference are a quad.
5. Each tile now leaves a power of two, 2^(±D), whose sign is reversed by turning the tile
   upside down: put the tiles on a scale one by one, always on the lighter side, and finish
   with the quads of four consecutive odd numbers, which are coins of value 0, ±6, ±8, ±10.

### 3.2 One page

*Board.* N = 2n. Every y ≤ N is x/2^i for a unique top x ∈ (N/2, N]; the tower under x has
v₂(x) + 1 cells. Bases: towers under multiples of 4. Exponents E: the other cells, i.e. the odd
numbers O in (N/4, N] (step 2; S = the part ≤ N/2) and V = 2S (step 4). |E| = n + d₀ − d₁.

*Step 1 (Lemma P).* (g2^j)^c (g2^(j+p+q))^(c+a+b) = (g2^(j+p))^(c+a) (g2^(j+q))^(c+b) 2^(aq+bp).

*Step 2 (frame).* Fill every tower with tiles (signed zero-sum sets on consecutive cells). Odd
primes cancel tower by tower. The power of 2 left is 2^(ΣD), D(tile) = Σ offset·sign·value,
independent of the tile's position; reversing a tile negates D. For parallelogram tiles
D = aq + bp: quads have D ∈ ±{2a+b, a+2b, 2a−b, 2b−a}, AP quads {0, ±3d, ±4d, ±5d}, triples
±{v−s, 2s+v, s+2v}.

*Step 3 (demand).* A tower of height h takes a head tile of size 0, 5, 6, 3 for
h ≡ 0, 1, 2, 3 (mod 4) and quads above it. By the lowest hexadecimal digit of the top there are
N/15 + N/60 = N/12 towers of odd height, N/60 of height ≡ 1, N/120 of height ≡ 2, each up to
¼log₂N + 2 (exact formula c_h = ⌊N/2^(h+1)⌋ + b_(h−1)).

*Step 4 (supply).* Cut S into thirds S₁ < S₂ < S₃ (a + c = m, the number of odd towers).
Fold: for r ∈ S₁ the triple (c₀ − r) + 2r = c₀ + r (v3.0: c₀ = 7N/12, so the left ends are S₁
itself, s + 2s̄ = b; v3.1: c₀ = 2N/3). Slide: for r ∈ S₃ the triple (r − δ) + (r + δ) = 2r
(v3.0: δ = N/12; v3.1: δ = N/6). Fives: N/60 fold triples with b
replaced by b + 4 and a pair (X, X+4) added. Sixes: N/120 windows of eight consecutive numbers
inside (2N/3, 5N/6] (a V-domino against two O-dominoes: 4 = 2 + 2). The rest of E is a union of
five to seven runs; cut them into consecutive pairs; two pairs with equal difference are a
quad. The inequalities that keep the pieces apart hold with margins ≥ N/40 (G §4).

*Step 5 (closure).* Runs of odd length leave single elements; pairs of singles are absorbed by
one more parallelogram {u, w | y, y′} taken from a long run (G §5; CL). **This step is the one
that is not yet a theorem.**

*Step 6 (balance).* Order the tiles by |D| and put each on the lighter side (mirror or not):
the imbalance never exceeds the next weight. The N/24 slide triples all weigh 2δ ≈ N/6; then
the ≈ N/25 quads of four consecutive odd numbers finish exactly (values 0, ±6, ±8, ±10 reach
every even number up to 10 per coin); one triple in another order fixes the parity.

*Step 7 (the four classes).* The cell 1 has level 0 and base 1: any exponent z may sit there
(n ≡ 0, 3 mod 4: z is the one exponent left over; its parity is forced). n ≡ 1: one base is
missing; a square p² becomes a base, (p²)^e = p^(2e). n ≡ 2: one base too many; the number 1
becomes an exponent inside the tile {1, v | v+1} (n ≡ 2 mod 8) or the top of column 1 becomes
the exponent of 1 (n ≡ 6 mod 8). Small n: certified (LEAN, master).

### 3.3 What a viewer has to accept on faith

1. The closure lemma (Step 5) — in v3.0 TESTED with a menu of variants; in v3.1 (G) a residue
   table mod 8, PAPER modulo G's listed gaps, TESTED n in [726, 20000] without search; CL has a
   draft (cl/CLOSURE.md) making every free run even. Not yet reviewed: the one mathematical gap.
2. That the ≈ 10 interval boundaries come in the right order (five linear inequalities with
   margins ≥ N/40 against count errors O(log N)); threshold N ≥ 6352 on paper.
3. The exact counts: that after the families the number of free elements is divisible by 4
   with the right parities per chain (cell count = exponent count, per class).
4. Which exponent is z, and that the square p² can be chosen in its free run (SQ's subject).
5. Small n by computer (already LEAN): n < 262 for v3.0, n < 726 for v3.1 as G states them.
Not on faith (each is a two-line computation a viewer can do): Lemma P and all D values; the
board and its counts; fold and slide; the greedy scale; the coin values.

### 3.4 The acceptance-test questions (adjustment §7)

* *Definitions a viewer would invent:* the tower under a top (keep halving); the parallelogram
  (try to cancel four terms); the mirror; the scale. With some help: "centre or radius in S".
* *Steps that still feel arbitrary:* fives made by shifting b by 4; the position of the six
  windows; the closure rules (v3.0: repairs and the h-shift; v3.1: an 8-row residue table; CL:
  three one-step slides); the choice of p².
* *Constants with structural explanations:* 1/4, 1/2 (towers of height 1, 2); 1/2 = base
  density (Σ h/2^(h+1)); 2/3 (odd towers) ⇒ thirds ⇒ 1/3, 5/12, 7/12, 2/3, 5/6, 11/12; 1/15,
  1/30, 1/60, 1/120 (hexadecimal digit) ⇒ 11/15, 53/60 (v3.0), 23/30 (v3.1); coin values 3, 4, 5 = 2b−a, 2a+b… at
  (a, b) = (1, 2); the four classes = two binary digits of n; N/6 = 2δ the slide's weight.
* *Reconstructible from a few diagrams:* four — the ruler board; a parallelogram in the
  (exponent, level) plane with its weight aq + bp; S cut in thirds with the fold and the slide;
  the scale with the coins.
* *Remembered a month later:* "numbers hang in towers of the ruler; parallelograms cancel up
  to a power of two; fold and slide make the triples; flip tiles on a scale."

## 4. The minimal conceptual core (question d)

Independent ideas, counted without hiding complexity behind names:

| # | idea | status | forced or chosen |
|---|---|---|---|
| 1 | towers; bases = height ≥ 3 | PAPER | forced under the column rule (F: T1); the column rule itself is a choice (it is the truncation c = 0 of E's quotient tower) |
| 2 | parallelogram lemma (tiles, D, mirror, coins) | LEAN | forced: the smallest coin is a quad, pattern + − − + (F: B2; §1.6) |
| 3 | head tile by height mod 4; counts by hexadecimal digit | PAPER | sizes 3, 5 forced (F5); six vs 3 + 3 is a choice; mod 4 forced by "quads are the free tile" |
| 4 | triples by fold and slide, S in thirds | PAPER | two orientations forced (F §11); gap-free shapes forced (Prop. R); position in the family chosen; non-locality forced (Thm N) |
| 5 | the rest = pairs of equal difference | PAPER | natural; it is idea 2 on the exponent axis |
| 6 | closure of the run ends | TESTED | technical; the only non-theorem |
| 7 | scale: greedy + coins + parity switch | LEAN per g/Bank.lean and exp/beauty-ln (not re-checked by me) | steering forced (T4, T11); the particular greedy is a choice |
| 8 | four classes: 1^z, square, the number 1, top of column 1 | PAPER | each forced (F: T2, T5, A2) |

So: four ideas (1, 2, 4, 7), one bookkeeping rule (3), one technical lemma (6), four forced
exceptions (8); idea 5 is idea 2 again. Layers (C) and (L) of the frame are no longer separate
theories: (C) is the hexadecimal count plus "one head tile", (L) is Lemma P plus the scale.
The irreducible part is layer (T).

## 5. Generality: predictions and tests (question e)

The moment view (§1.3) says what a design annihilates: a column design kills every function of
the form f(odd part) + c·(level) on the bases, paired with the exponents. If in addition *no
exponent is loose* (every base cell, the cell 1 included, lies in a zero-sum column), it also
kills the constant function. That predicts:

**P1 (dilates; PAPER + TESTED).** A solution with equal exponent sums on the two sides
(*balanced*) is a solution for every dilate: ∏(d·a)^(d·b) agree on the two sides for every
d ≥ 1, since ∏(da)^(dεe) = (∏a^(εe))^d · d^(dΣεe). Conversely for a prime d > 2n the solutions
for d·{1..2n} are exactly the balanced ones. Every column design without loose pieces is
balanced. Prediction for Tiling v3: balanced exactly in the class n ≡ 2 (mod 8) (the number 1
inside {1, v | v+1}; in every other class 1^z, 1^(2^t) or the square carries a loose exponent).
**Confirmed**: `predict.py` on G's builder, every n in [420, 1400]: all 122 values n ≡ 2
(mod 8) solve d·{1..2n} for d = 2, 3, 5, 6, 7, 1009 (exact prime-by-prime check); all 859
values in the other classes are unbalanced.

**P2 (balanced column designs; PAPER parity + TESTED existence).** With the cell 1 as an
ordinary cell of column 1, a balanced column design needs an even exponent sum: n ≡ 0, 3
(mod 8) on the standard board; n ≡ 2 (mod 8) with 1 as an exponent; n ≡ 6 (mod 8) with 2^t as
an exponent; never for n ≡ 4, 7 (mod 8) or n ≡ 1 (mod 4) without a non-column gadget.
Prediction: they exist in the admissible classes for all large n (the frame's proof applies
verbatim, with one loose piece fewer). TESTED (`frame_bal.py`, exact CP-SAT on the bare frame
model, each solution re-checked as integers for d = 1, 2, 3, 5, 7; `data/frame_bal.txt`):
designs found for n = 8, 16, 19 (standard board), n = 18 (1 as an exponent), n = 14, 22 (2^t as
an exponent); n = 10 infeasible (solver) and n = 11 infeasible (by hand: the only disjoint pairs
of triples leave five numbers that do not split 3 ‖ 2) — small-n effects; n = 24, 26, 27, 30,
32, 35: no answer within 100 s (the bare model is too slow; not evidence either way). So P2 is
confirmed only for n ≤ 22; for large n the evidence is P1.

**P3 (even numbers; PAPER sketch conditional on G's Theorem G3 + TESTED small n).** For
d = 2^j the loose pieces are harmless: the 2-adic equation becomes
Σ D + j·(signed loose exponents) = 0, one more fixed weight on the scale (of size ≤ 3jN/2,
inside the greedy hypothesis for N large). Prediction: {2, 4, …, 4n} has a power-product split
for every large n, by the same proof. TESTED in the general model (`variants.py`, no column assumption): solvable
for every n in 3..16 except n = 4 (UNSAT).

**P4 (other ratios; PAPER, negative).** No tower design with ratio r ≥ 3 (F6).

### 5.1 Data (general model, `variants.py`, exact CP-SAT, 45 s per instance; `data/variants.txt`)

| variant | SAT | UNSAT | unknown (time) |
|---|---|---|---|
| d = 2 (even numbers) | n = 3, 5–16 | n = 4 | – |
| d = 3 | n = 4–12, 14, 15 | n = 3 | 13, 16 |
| balanced (every dilate) | n = 6–10 | n = 3, 4, 5 | 11–15 |

Balanced solutions exist also in classes where no balanced column design can (n = 7, 9): e.g.
n = 7: 2¹²·4¹⁴·9¹⁰ = 3¹³·6⁷·8¹¹·1⁵ with 12 + 14 + 10 = 13 + 7 + 11 + 5; it uses the square 9
as a base — E's quotient-tower relation 9 = 3², the same gadget as the frame's class n ≡ 1.
**CONJ U1.** For every d ≥ 1 and every n ≥ 6 the set d·{1, …, 2n} has a power-product split;
equivalently (d prime > 2n) a balanced solution exists for every n ≥ 6. (TESTED n = 6..10.)

## 6. Verdict

**Is there a Tier A/S formulation here?** Not from unification alone. What unification
delivers (§1): one cancellation lemma instead of a list of identities and value tables; one
coordinate system in which the counts, the classes and Φ are immediate; an explanation of every
constant of Tiling v3; a proof that the two triple runs are the only gap-free shapes; and a
proof (Theorem N) that the remaining complexity — macroscopic interval structure in layer (T)
— is intrinsic to *any* tiling, not an artifact of the coordinates. The three-layer frame is
the natural one, and after §1 it is really *one* lemma (P) and *one* existence problem (cut E
into parallelograms with the demanded numbers of ghost corners).

What would make it Tier A: a closure theorem of the form "a union of boundedly many long runs
of the two chains, with the necessary parities, is a disjoint union of parallelograms" with a
proof a viewer could find (CL's target). Then the proof is: board, Lemma P, fold & slide,
closure, scale. Without it the candidate is Tier B.

**Scorecard** for "frame + Tiling v3, told in these coordinates" (weights of MISSION §3):

| criterion | weight | score | remark |
|---|---|---|---|
| conceptual simplicity | 25 | 16 | four ideas; closure and the fives/sixes still add weight |
| natural motivation | 20 | 14 | Lemma P, board, fold/slide, scale are discoverable; five/six/closure are not |
| uniformity | 15 | 10 | one rule for all towers; four classes; closure variants |
| visual interpretability | 15 | 12 | four diagrams carry it (§3.4) |
| exceptional cases | 10 | 5 | four classes, closure cases, threshold |
| independence from computation | 10 | 5 | closure TESTED (v3.1: rule-based, PAPER with gaps); small n by certificates |
| generality | 5 | 3 | dilates (P1–P3); ratio 2 only |
| **total** | 100 | **65** | Tier B (≈ 72–75, Tier A−, if closure becomes a short theorem) |

Elegance, confidence and formalization are separate: confidence in the unifying statements is
high (short proofs, all re-checked by `verify_u.py`); Lemma P and its special cases are LEAN
(`Parallelogram.lean`); the rest of this file is PAPER/TESTED as labelled.

## 7. Remarks for the other agents (ideas, not results)

* (G, CL) *Fives as bridges.* The five {s, v, u | b + g, w} absorbs two free singles u, w at
  **any** distance g = u − w, provided the shifted slot b + g is free (G uses only g = 4, with
  u, w adjacent). With ≈ N/60 fives available this might serve as a closure device that needs
  no host run as long as the gap; the parity bookkeeping (which slot is freed, which run it
  joins) is not done, and a first look shows it is not automatic. Untested.
* (G) The six is "one V-domino against two O-dominoes"; it need not be a window. Any free
  V-domino and any two free O-dominoes form a six, which decouples the sixes from the position
  2N/3. Likewise a five with shift 2 uses one O-domino.
* (G, H) The slide triples have D = ±2δ exactly and the fold triples D = ±2c in the order
  (s, v, b): both runs cancel in pairs, so the greedy only has to handle fives, sixes and
  closing quads.
* (H) The counting lemma can be replaced by the exact digit formula c_h = ⌊N/2^(h+1)⌋ + b_(h−1).
* (LN) Lemma P is kernel-checked in `u/Parallelogram.lean` (ℕ statements; the pattern − + + −
  is stated as LHS·r^(bp) = RHS·r^(aq)); it could replace the separate value tables of the
  block quad and of the triple orders.
