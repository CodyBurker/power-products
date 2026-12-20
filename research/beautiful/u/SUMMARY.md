# Agent U ("unifying structure") — SUMMARY (kept current)

Branch `exp/beauty-u`, directory `research/beautiful/u/`. Main file: **`UNIFY.md`**. Scripts:
`verify_u.py` (sections 1–11, ~10 s, ALL PASS), `predict.py`, `frame_bal.py`, `variants.py`;
Lean: `Parallelogram.lean`. Labels as in RULES.md.

## Question
Are doubling columns, zero-sum identities, arithmetic progressions, modular packing, reflection
symmetry, adjustable quadruples and power-of-two balancing instances of one principle?

## Answer
Two principles cover everything except the existence of the tiling:
the **parallelogram lemma** (all cancellation devices) and the **ruler board** (all counting
and self-similarity devices). The tiling itself (layer T) is irreducibly non-local.

## Strongest results

1. **Parallelogram lemma (LEAN `Parallelogram.lean`, propext only; PAPER UNIFY §1.1).**
   (g2^j)^c (g2^(j+p+q))^(c+a+b) = (g2^(j+p))^(c+a) (g2^(j+q))^(c+b) · 2^(aq+bp): four (cell,
   exponent) pairs at the corners of a parallelogram in the plane (exponent, level) cancel up to
   2^(polar form of exponent × level). A corner with exponent 0 is a ghost. Corollaries: every
   tile and its D; the 8 orders of a quad (D ∈ ±{2a+b, a+2b, 2a−b, 2b−a}); AP quad
   {0, ±3d, ±4d, ±5d}; the 3 orders of a triple (= parallelogram with a ghost corner, hence
   never balanced: T4); mirror = sign; self-cancelling = isotropic pair; the old LEAN identities
   `gp_ap_balanced`, `parallelogram_balanced`, `triple_balanced` are its isotropic cases.
2. **One identity (PAPER §1.2).** I2 is the identity; I3 (the six) is I2 with three pairs,
   "4 − 2 − 2" = −x^y(1−x)(1−x²)(1−x³); the triple is I2 with a corner at 0; the five is
   triple + (4 − 4); AP + AP = AP is linearity. Balanced-sign tile ⟺ (1−x)² | T(x).
3. **Polynomial criterion (PAPER §1.3).** If every column polynomial G_k(x, y) is a sum of atoms
   x^c y^j (1 − x^a y^p)(1 − x^b y^q) modulo ℤ[y], the products are equal iff Σ(aq + bp) = 0.
   Correct, but it does not construct anything (the permutation constraint is not algebraic).
4. **Ruler board (PAPER + TESTED §1.4).** Every y ≤ N is x/2^i with a unique top x ∈ (N/2, N];
   the tower under x has v₂(x) + 1 cells. Exact: #towers of height h = ⌊N/2^(h+1)⌋ + b_(h−1)(N);
   |E| = n + d₀ − d₁ (last two binary digits of n: the four classes); height mod 4 = lowest
   non-zero hexadecimal digit of the top ⇒ counts N/15, N/30, N/60, N/120 with error
   ≤ ¼log₂N + 2 (G's Lemma C3 with half the error); Φ is x ↦ 2x ± 2^(v₂(x)).
5. **Fold and slide; the constants (PAPER §1.5).** A triple is a chord of the odd chain whose
   centre or radius r lies in S, plus 2r. Proposition R: a gap-free run of triples is a slide
   {r−δ, r+δ | 2r} or a fold {c−r, c+r | 2r}. G's A-run is the fold, the C-run the slide, in
   both versions: v3.0 fold centre 7N/12 (S₁ folded onto itself), slide radius N/12; v3.1 fold
   centre 2N/3 (left ends S₂), slide radius N/6 (left ends S₁); labels always S₁ (fold) and S₃
   (slide) (TESTED `verify_u.py` §6, §11). Their invariants are their weights: D = ±2δ, ±2c.
   2/3 of the base towers are odd ⇒ S is cut into thirds ⇒ all interval fractions of Tiling
   v3.0 and v3.1. A family of designs behind it; one end point is the single slide
   (r − N/12) + (r + N/12) = 2r, r ∈ S, r > N/3 (all N/12 triples, zero slack: needs 3m ≤ 2|S|).
6. **Thue–Morse principle (PAPER §1.6).** Doubly balanced sign patterns exist iff 4 | size (the
   source of "4": quad, heights mod 4, base 16); AP octet in Thue–Morse order has D = 0; runs
   with affine D cancel in fours, runs with constant D in pairs: the bulk balances by symmetry,
   an O(1) remainder is steered.
7. **Non-locality theorem (PAPER, obstruction, §1.7).** An odd tile (size 2j+1) with ≤ 1 element
   of S has two top elements > N/(4j) apart. Hence every tiling has ≥ N/48 − O(log N) odd tiles
   spanning > N/12 (≥ N/24 if all odd tiles contain an S-element): no local or
   translation-covariant design; interval boundaries at fixed fractions are intrinsic.
8. **Generality (§5).** P1 (PAPER + TESTED): a column design without loose pieces solves every
   dilate d·{1..2n}; predicted and confirmed for G's Tiling v3 exactly in the class n ≡ 2
   (mod 8) (all 122 such n in [420, 1400]; all 859 others unbalanced). P2: balanced column
   designs need n ≡ 0, 2, 3, 6 (mod 8) (parity); found for n = 8, 14, 16, 18, 19, 22. P3: even
   numbers {2, …, 4n}: same proof with one more weight; general model: solvable n = 3..16
   except n = 4. Balanced solutions (general model): n = 6..10 yes, n = 3, 4, 5 no.
   CONJ U1: every dilate d·{1..2n} is solvable for n ≥ 6. Ratio r ≥ 3: no tower design (7/27).

## Exact obstructions / failed principles (UNIFY §2)
F1 divisibility criterion constructs nothing. F2 "moments + Thue–Morse atoms" fails: triples
are forced and have a ghost corner; doubly balanced sizes are multiples of 4; quads cover
≤ 4/15. F3 no local rule (Theorem N: S-budget N/6 > N/8). F4 no global involution; reflections
are local (fold: x ↦ 2c − x). F5 Φ + symmetry does not determine the tiling (one-parameter
family; run lengths follow the binary digits). F6 only ratio 2.

## Architecture I believe in, scored
Frame + Tiling v3, told as: ruler board → parallelogram lemma → head tile by hexadecimal digit
→ fold & slide + pairs → closure → scale. Four ideas, one bookkeeping rule, one technical lemma
(closure; the only non-theorem), four forced exceptions. Score 65/100 (16/25, 14/20, 10/15,
12/15, 5/10, 5/10, 3/5): Tier B; ≈ 72–75 (A−) if closure becomes a short theorem. The
three-layer frame is the natural one; after the unification it is one lemma and one existence
problem. No Tier S formulation found; Theorem N explains why a local one cannot exist.

## Open / next
* A closure theorem for unions of long runs (CL) is the Tier A gap.
* Ideas not tested: fives as bridges (five {s, v, u | b+g, w} absorbs two singles at any
  distance g); sixes from any V-domino + two O-dominoes (no window needed); the single-slide
  design when 3m ≤ 2|S|.
* P2 for large n (needs a builder without the loose pair), CONJ U1.
