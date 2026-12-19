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

### C3 One map for numbers, bases and cells (PAPER, TESTED phi.py, all even N ≤ 3000)
Φ(m) = {2m − 2^v, 2m + 2^v}, v = v₂(m). It keeps v₂ and acts on odd parts by the binary tree
k ↦ 2k ± 1. On exponents (v ≤ 1) it is the split x ↦ 2x ± d(x); on base cells it sends the cell
(column k, height i) to the cells (2k − 1, i) and (2k + 1, i): **same height**, the two child
columns (column 1 → columns 1 and 3). Φ: [1, N] × {±} → [1, 2N] is injective, and its defects
are exactly one per bit transition of N (b = binary digits, b_{t+1} = 0):
 * lost child at height i ⟺ (bᵢ, bᵢ₋₁) = (1, 0): the top cell 2^i·⌊N/2^i⌋ of its column has
   the child 2^i(2⌊N/2^i⌋ + 1) > 2N;
 * orphan at height i ⟺ (bᵢ, bᵢ₋₁) = (0, 1): the cell 2^i(2⌈N/2^i⌉ − 1) ≤ 2N has no parent
   (it is the new top cell of a column).
Number of (orphan, lost) pairs = number of blocks of 1s in the binary expansion of N; the first
orphan is always the top cell 2^{t+1} of column 1. Base/exponent types are preserved for
N ≡ 0, 6 (mod 8) (two exceptions for N ≡ 2, 4: F's S1 boundary).
So the **cellwise doubling** (child of the exponent on cell (k, i) goes on cell (2k ± 1, i))
satisfies F's placement assumption P with zero shift and needs no translation argument; all
defects sit at the tops of the O(#1-blocks of N) transition columns.

### C4 NEG: "every tile self-cancelling" is impossible (PAPER count; assumption stated)
Assumption: every column (k ≥ 3, and column 1 or not) is a stack of zero-sum tiles of sizes 3,
4, 5 with 0 ∈ A(shadow). Then a triple holds 1 exponent ≡ 2 (mod 4), a quad 0 or 4, a five 3
(only type (2,3) fives self-cancel). Minimal number of ≡2 exponents in a column of length L:
0, 3, 2, 1 for L ≡ 0, 1, 2, 3 (mod 4) (minimise t + 3f subject to f − t ≡ L mod 4). With
K_L ≈ N/2^{L+1} columns of length L the demand is ≈ N·(1/16 + 3/64 + 2/128 + 1/256)·16/15
= 33N/240, but there are only N/8 = 30N/240 exponents ≡ 2 (mod 4). Infeasible for large N
(first seen in twin_double.py at N = 256: demand 36 > 32). NOT a failure of twin cancellation:
it only says that some tiles must have δ ≠ 0.

### C5 The right invariant: even tiles (PAPER)
Call a tile *even* if D(T) is even, i.e. an even number of its odd entries sit at odd heights
(translation invariant because a zero-sum tile has an even number of odd entries). Facts:
 * every δ ∈ A(shadow) has the parity of the tile (δ ≡ Σ_{odd entries} p), so for even tiles all
   twin contributions 2δ are ≡ 0 (mod 4), and so are the co-oriented ones 4D(G);
 * evenness is hereditary (children: same shadow, same heights);
 * a triple is even iff it is ordered odd–even–odd (then δ = 0 is forced: self-cancelling);
   a quad is even iff its odd entries sit at heights {0,2}, {1,3}, all, or none; a type-(4,1)
   five is even iff its even entry is at height 0, 2 or 4;
 * demand of ≡2 exponents under evenness: 0, 1, 2, 1 for L ≡ 0..3 → 25N/240 < 30N/240: fine.
Consequence (PAPER): **if every tile at N is even, then after the cellwise doubling with
mirrored twins, D(2N) ≡ Σ_{re-tiled tiles} D(T) (mod 4), whatever D(N) was**; the twin part
is a sum of free terms ±2δ_G (δ_G ∈ A(G), choose ε and which twin is mirrored).

### C6 The reservoir (PAPER)
Every mirrored twin pair of a one-parity quad offers 2δ ∈ {0, ±4, ±8} (odd) / {0, ±8, ±16}
(even), freely and without changing the next generation (children's shadows do not depend on
ε). Columns of length 4 alone give ≈ N/32 such pairs; so the twin part reaches every multiple
of 4 in [−N/4, N/4] (complete sequence of 4s and 8s; the 0 option kills the count-parity
issue). The 2-adic balance at 2N therefore holds iff the re-tiled tiles can be ordered with
Σ D(T) ≡ 0 (mod 4) and |Σ D(T)| ≤ N/4 (roughly). No coins, levels, absorber or switch.

## 2026-12-20 — twin_double experiment, then switch to O3 (orchestrator, round 2)

twin_double.py (cellwise doubling with mirrored twins, CP-SAT re-tiling of the transition
columns): N = 64 (seed design with D = −500, i.e. NOT balanced) → 128: twin part 0, columns 1
and 3 re-tiled with D = 0 by themselves → D(128) = 0 (TESTED, one run). 128 → 256 failed in
the packing (the children of column 1 are all odd, the new lengths 9, 7 need ≡2 exponents,
which are all locked in their own columns under the self-cancelling / even rules): a layer-(C)/(T)
issue, not a 2-adic one. Stopped on the orchestrator's instruction (C4 + F's T11 close the
self-cancelling programme).

O3 → BALANCE.md (PAPER, TESTED balance.py): ladder lemma (one AP quad per scale suffices,
reach 10(2^J − 1)); greedy lemma (three forms); parity via one triple; PAPER bound
|D| < 3N/4 for every tile of size 3–5 in E(N) with an explicit order; ladder window
3N/40 + 1 ≤ 2^J ≤ N/4 always non-empty; replication (rungs double, bottom re-cut, chain ends
avoided, +2 step inert); alternatives (Thue–Morse, spread form, twin reservoir) and the
recommendation: layer (L) is memoryless — re-solved each generation by the greedy.
