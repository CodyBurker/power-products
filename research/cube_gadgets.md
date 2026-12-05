# Cube gadgets: a general balanced building block

_2026-12-05. Status: the identity is a short algebraic argument (below), checked numerically on
2000 random instances; Lean proof pending. The covering conjecture at the end is CONJECTURED._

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
