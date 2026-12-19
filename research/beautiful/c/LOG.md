# Agent C log — automatic power-of-two balance (MISSION §8)

Labels: LEAN / PAPER / TESTED (range, script) / CONJ / NEG / OPEN. Newest entry last.

## 2026-12-19 — start; read RULES, MISSION §1–5, §8, STATE, F's FOUNDATIONS.md (items 4, 6, H7)

Built on F's item 6 (D(H±) = 2D(G) ± δ under Assumption P: children keep the parent's
relative positions, any shift, any column). Independently re-checked (shadow.py, random tiles,
sizes 3–7, every split vector).

### C1 Twin lemma (PAPER, TESTED shadow.py): mirrored twins cancel the inherited part
Mirror(T) = T placed upside down (reverse vertical order); for a zero-sum tile
D(mirror T) = Σ(m−1−p)s x = −D(T) (same as flipping all signs, but it keeps the sides).
Under P: D(H₊) + D(mirror H₋) = 2δ, with δ = Σ p·t_p·d_p, t = s·ε.
**δ depends only on the shadow** (the 1/2 pattern d_p of the tile in vertical order) and the
choice of a zero-sum signing t of that pattern; it does not depend on the values x, on the
signs s, nor on D(G). Set A(pattern) = {Σ p t_p d_p : Σ t_p d_p = 0} (symmetric, F's σ(a,b)
signings).

### C2 Self-cancelling shadows (PAPER by enumeration, shadow.py table, m ≤ 6)
0 ∈ A(pattern) ("self-cancelling") for: triples only in the order odd–even–odd (1,2,1)
(the other two orders give δ = ±3); quads only of equal parity type (1,1,1,1) → A = {0,±2,±4}
and (2,2,2,2) → {0,±4,±8}; mixed quads (type (2,2)) NEVER (|δ| ≥ 1); fives only (1,2,2,2,1)
and (2,1,2,1,2) (type (2,3)); type-(4,1) fives never (min |δ| = 1 or 2); sixes: 13 of 32
shadows. Parity: δ ≡ Σ_{odd elements} p (mod 2) for every signing.
Heredity: children have the same shadow as the parent (d is inherited: F item 4; positions by P).
So "self-cancelling" is inherited forever along split chains.
