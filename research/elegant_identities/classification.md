# Classification of universal power-product identities (E3)

Labels: LEAN (file `Identities.lean`, theorem named), PAPER (proved here), TESTED (`classify.py`).

## Setting

A *gadget* is a finite list of entries (a_i, e_i, ε_i): a position a_i ∈ ℤ^m, an exponent
e_i ≥ 1 and a side ε_i = ±1 (+1 = left). With free *generators* g = (g_1, …, g_m) and a free
*base* x it stands for the pairs (x·g^{a_i}, e_i), where g^a = ∏ g_j^{a_j}. Put f_i = ε_i e_i.
The gadget is *universal* if ∏_{ε=+} (x g^{a_i})^{e_i} = ∏_{ε=−} (x g^{a_i})^{e_i} for all x, g.
*Multi-class* gadgets have several free bases x_1, …, x_c (entry i belongs to class c(i)).

## Theorem 1 (criterion) — LEAN for m = 1 (iff) and m = 2 (sufficiency, multi-class)

A gadget is universal iff

    Σ_i f_i = 0      and      Σ_i f_i a_i = 0 ∈ ℤ^m

(for multi-class gadgets: Σ_{c(i)=c} f_i = 0 for every class c, and Σ_i f_i a_i = 0).

*Proof.* log of the quotient = (Σ f_i) log x + Σ_j (Σ_i f_i a_{ij}) log g_j, and log x, log g_j
are independent; conversely the instance x = 2, g_j = distinct primes already forces all
coefficients to vanish (unique factorisation). ∎

LEAN: `gp_universal_iff` (one generator; necessity from the single instance x = 2, r = 3 via
`two_three_inj`), `twoGen_design_balanced` (several classes, two generators; the class k = 1 is
free). Axioms: propext, Classical.choice, Quot.sound.

So the universal gadgets on a point configuration A = (a_1, …, a_k) are the integer points of the
lattice ker [1; A] with all coordinates nonzero, and the side pattern is sign(f).
**The solution space depends only on the affine class of A** (an affine change of positions
a ↦ Ta + b, T invertible, preserves ker [1; A]). For points spanning an affine space of
dimension d it has dimension k − d − 1; on a line (one generator, distinct positions) k − 2.

## Theorem 2 (sign theorem) — PAPER, TESTED (k ≤ 8)

A side pattern (P = left points, M = right points) carries a universal identity with all
e_i > 0 iff

    relint conv(P) ∩ relint conv(M) ≠ ∅

(more precisely: some point is a convex combination of P with all weights > 0 and of M with all
weights > 0).

*Proof.* f with f > 0 on P, f < 0 on M, Σ f = 0, Σ f a = 0: put λ = f|_P / Σ_P f and
μ = −f|_M / Σ_P f; then Σλ = Σμ = 1 and Σ λ a = Σ μ a. Conversely such λ, μ give f = (λ, −μ). ∎

**Corollary (one generator).** For distinct positions on a line, a side pattern carries a
universal identity iff the sides, read in increasing order of position, change at least twice.
Exactly 2^k − 2k of the 2^k patterns qualify (3 → 2, 4 → 8, 5 → 22, 6 → 52), *for every choice of
positions*.

*Proof.* Two intervals [min P, max P], [min M, max M] have intersecting relative interiors
(a one-point set is its own relative interior) iff they are not separated by a cut, i.e. iff the
sign sequence is not of the form + … + − … − or − … − + … + (≤ 1 change). Patterns with ≤ 1 change:
2 constant + 2(k − 1) with one change. ∎ (`classify.py`, 20 random position sets per k ≤ 8.)

This is a "Descartes rule of signs" for power products: **a universal identity on a geometric
progression has at least two side changes along the progression.**

For the 4-term GP (positions 0, 1, 2, 3) the chambers are, up to swapping the sides,

| pattern | family (exponents at positions 0, 1, 2, 3) | example | LEAN |
|---|---|---|---|
| (+,−,−,+) | (t+2d, t+3d, t, t+d) | GP–AP gadget, x³(r³x)² = (rx)⁴(r²x) | `chamber_pmmp` |
| (+,−,+,−) | (c, 2c+d, c+2d, d) | x·(r²x)³ = (rx)³·(r³x) | `chamber_pmpm` |
| (+,+,−,+) | (c, d, 3c+2d, 2c+d) | x·(rx)·(r³x)³ = (r²x)⁵ | `chamber_ppmp` |
| (+,−,+,+) | mirror image of (+,+,−,+) | (r³x)·(r²x)·x³ = (rx)⁵ | — |

(R6 of `research/elegant/results.md` listed three of the four patterns; the alternating chamber
(+,−,+,−) was missing.) Each family is the full open chamber (c, d > 0 or t, d > 0, plus the
open boundary rays): the kernel is 2-dimensional with basis (1,−2,1,0), (0,1,−2,1).

## Theorem 3 (decomposition into circuits) — PAPER

The *circuits* of [1; A] are the minimal affinely dependent subsets of the points: on a line all
3-subsets, giving the **triple identities**

    x^{βe} (x r^{α+β})^{αe} = (x r^α)^{(α+β)e}     (LEAN: `triple`);

in the plane the collinear triples and the 4-point Radon partitions (triangle + interior point,
or two crossing segments). By the conformal decomposition theorem for subspaces (every vector of
a subspace is a sum of sign-compatible elementary vectors; Rockafellar 1969), **every universal
identity is a positive rational combination of triple (resp. Radon) identities with compatible
sides.** On a line, the triple on i < j < l is compatible with pattern s iff s_i = s_l ≠ s_j.

Example: GP–AP = ((t+3d)/3)·(2,−3,0,1) + (t/3)·(1,0,−3,2).

Integer refinement (Graver basis): conformal decompositions need not have integer coefficients.
(3,−4,−1,2) (GP–AP with t = d = 1) is primitive: its only compatible circuits are the triples on
{0,1,3} and {0,2,3}, with coefficients 4/3 and 1/3. So the *integer* primitive families are the
Graver elements, a strictly larger finite set; on consecutive positions the lattice
ker [1; 0..k−1] ∩ ℤ^k is generated (as a group) by the shifts of (1,−2,1) (second differences).

Consequence for classification: **a universal k-gadget on a GP is a nonnegative combination of
the ≤ C(k,3) triple identities compatible with its side pattern; the families of affine
exponents are exactly the faces of the 2^k − 2k chambers** (each chamber is a simplicial or
polyhedral cone of dimension k − 2 spanned by its compatible triples).

## Theorem 4 (AP-exponent gadgets) — PAPER, TESTED

Call a gadget on consecutive positions 0, …, k−1 an *AP gadget* if its exponents are
t + σ(i)·d for a permutation σ and it is universal in x, r, t, d. By Theorem 1 this means

    Σ s_i = Σ s_i σ(i) = Σ s_i i = Σ s_i i σ(i) = 0,

a condition symmetric under exchanging positions and exponent ranks (i ↔ σ(i)): **AP gadgets
are self-dual** (the twisted GP–AP gadget is its own transpose). Necessary: k ≡ 0 (mod 4)
(Σ s = 0 forces k even with |P| = k/2, and Σ_{i∈P} i = k(k−1)/4 must be an integer).
k = 4: unique up to symmetry (the twisted GP–AP gadget). k = 8: 1016 solutions, 110 classes up
to the symmetry group of order 16 (reverse positions, reverse exponents, swap sides, transpose).
(`classify.py`.)

This is the identity-level form of obstruction N1: a single-scale (AP) exponent group on a
column of length L needs L ≡ 0 (mod 4); odd L is impossible with one scale.

## Lean summary (`Identities.lean`)

| theorem | content | axioms |
|---|---|---|
| `gp_universal_iff` | Theorem 1, m = 1, iff | propext, Classical.choice, Quot.sound |
| `two_three_inj` | 2^a 3^b = 2^c 3^d ⇒ a = c ∧ b = d | same |
| `chamber_pmmp`, `chamber_pmpm`, `chamber_ppmp` | the 4-term chambers | propext |
| `triple`, `parallelogram` | R6 identities as instances of the criterion | propext |
| `twoGen_design_balanced` | Theorem 1, several classes, two generators | propext, Classical.choice, Quot.sound |
| `twin_octet` | the twin octet (tiling.md) | propext |
| `solution_of_blocks` | balanced blocks covering 1..2n ⇒ `Solution n` (via `solution_of_items`) | propext, Quot.sound |
