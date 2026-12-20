# TILING — Design L-lite in the three-layer frame (Agent G, round 2, 2026-12-19)

Labels: PAPER (proved here), LEAN (`Bank.lean`, this directory; or cited), TESTED (`tiling.py`,
`lite.py`, `ineq.py`, `counts.py`; ranges in §9). Frame: `SYNTHESIS_1.md` §1 (orchestrator) —
(T) tiles, (C) packing, (L) balance, three independent layers.

## 0. Theorem and the shape of the proof

**Theorem G.** For every n with N = 2n ≥ 6352 the integers 1..2n can be paired as in the
conjecture. (PAPER below, given the cited binary reduction and the Count of Design L; TESTED, §9.)

Four short parts:
1. *One counting lemma* (§2): every count that occurs is its density up to ½log₂N + 2.
2. *Tiles* (§3): five families, each one identity; disjointness = five linear inequalities in the
   counts, each with a margin of order N (§4).
3. *Packing* (§5): a column of height L takes one tile chosen by L mod 4, then quads; column 1
   takes what is left.
4. *Balance* (§6): mirror greedily, fix parity with one triple, absorb the rest with odd
   arithmetic-progression quads (LEAN core).

## 1. Setting (PAPER, from earlier work)

Bases: x ≤ N with odd part ≤ N/4, in columns k·2^i (k odd ≤ N/4, level i, height L_k).
Exponents E = S ⊔ U with **S = odd numbers in (N/4, N/2] = [σ, τ]** and
**U = {x ∈ (N/2, N] : 4 ∤ x}**; U = V ⊔ B, V = 2S (the x ≡ 2 mod 4), B = odd. So E is two
progressions: **O = odd numbers in (N/4, N]** (step 2) and **V** (step 4). (T1: the base set is
forced, because a column with ≤ 2 cells cannot have zero signed sum.)

*Frame lemma* (cited: `BinaryDesign/Compose.lean`; `research/elegant/Binary.lean`
`column_design_balanced`): if every column k ≥ 3 has signed exponent sum 0 and
Σ level · signed exponent = 0 over all cells, the products are equal. Column 1 has no sum
condition; the cell 1 has level 0.

*V is the currency* (Agent E, K1–K2; PAPER): a zero-sum tile has an even number of odd elements,
so a tile of odd size contains an odd number (≥ 1) of elements of V, and a triple exactly one.
Every triple also contains an element of S (types s+v = b, s+b = v, s+s′ = v).

*Residues* (Count, Design L PROOF.md §6, PAPER): |E| = n − δ, δ = 0, −1, +1, 0 for
n ≡ 0, 1, 2, 3 (mod 4). n ≡ 2 (ζ = 1): the number 1 is an exponent (it goes to column 1).
n ≡ 1 (ε = 1): (p²)^e = p^(2e): p² becomes a base with exponent e and the cell p takes 2e on the
other side; p = the largest odd number with p² ≤ 5N/8, e = σ + 2a. Then cells = exponents.

## 2. The counting lemma (PAPER; TESTED `counts.py`)

K_L = #{odd k ≥ 3 of height L} = #{odd k ∈ (N/2^L, N/2^(L−1)], k ≥ 3}. The number of odd
integers in (u, 2u] lies in [u/2 − 1, u/2 + 1] (Design L, Lemma 1), so |K_L − N/2^(L+1)| ≤ 1,
plus one unit at the height containing k = 1. Summing over the ≤ log₂N heights of one residue
class and adding the geometric tail (≤ 1):

**Lemma C.** m = #{odd heights}, F = #{heights ≡ 1 (mod 4)}, H = #{heights ≡ 2 (mod 4)} (columns
k ≥ 3; column p with its shortened height) satisfy

    |m − N/12|,  |F − N/60|,  |H − N/120|  ≤  ½ log₂N + 2.

(Σ_{L odd ≥ 3} 2^−(L+1) = 1/12, Σ_{L ≡ 1, ≥ 5} = 1/60, Σ_{L ≡ 2, ≥ 6} = 1/120.) |S| = (τ−σ)/2 + 1
is exact. TESTED: the error is ≤ 0.31·log₂N for every even N ∈ [64, 20000] and for
N = 20002 + 99998t ≤ 2·10⁶.

## 3. The tiles (layer T; every identity is one line)

Parameters (no free choice): **c = |S| − m − ε**, **a = m − c**, x₀ = 2σ + 4a + 4ε.

| tile | identity | elements | number |
|---|---|---|---|
| A-triple | s + v = b | s_i = σ+2i, v_i = 2σ+4(a−1−i), b_i = s_i + v_i | F ≤ i < a |
| C-triple | s + b = v | s′_j = σ+2a+2ε+2j, b′_j = τ+2+2j, v′_j = s′_j + b′_j | j < c |
| five | s + v + (x+2) = (b+2) + x | A-slot i < F with b_i + 2, plus any free odd domino (x, x+2) | F |
| six | (y+1)+(y+2)+(y+6) = y+(y+4)+(y+5) | the six exponents of the window [y, y+7], y = x₀−1+8j | H |
| quad | A + (B+d) = (A+d) + B | two dominoes of one chain | the rest |

* The C-run is an AP of triples because s′_j + b′_j = 2τ − 4(c−1−j); this identity is exactly
  a + ε + 2c = |S|, the definition of c.
* A five is a triple ⊕ a quad sharing b: {s, v | b} + {b, x+2 | b+2, x}.
* S is used bottom-up: A-run, e, C-run; the top c elements of S are free.
* *Quads from the rest*: in each chain O, V take the free elements in increasing order, cut every
  maximal run of consecutive chain elements into dominoes from the left (an odd run leaves one
  single), take the five dominoes, and pair the remaining consecutive dominoes into quads (one
  domino may be left). Inside a run a quad is an AP quad {x, x+3d | x+d, x+2d}. Singles, the
  left-over dominoes and the exponent 1 form the *junk* J.

## 4. Disjointness: the chains (PAPER)

The tiles occupy, in increasing order (an interval [lo, hi] means all chain elements in it):

* S: [σ, σ+2a−2] A | {σ+2a} e (ε) | [σ+2a+2ε, τ−2c] C | [τ−2c+2, τ] free. Exact by the choice of c.
* V: [2σ, 2σ+4a−4] A | {2σ+4a} 2e (ε) | [x₀, x₀+8H−4] sixes | [x₀+8H, 2τ−4c] free |
  [2τ−4c+4, 2τ] C.
* B: [τ+2, τ+2c] C | [τ+2c+2, x₀−3] free (contains p² if ε) | [x₀−1, x₀+8H−3] sixes |
  [x₀+8H−1, 3σ+2a−4] free | [3σ+2a−2, 3σ+4a−2F−4] A | {3σ+4a−2F−2} free (the hole) |
  [3σ+4a−2F, 3σ+4a−2] fives | [3σ+4a, N−1] free.

These lists are well formed iff

| | inequality | density form (Lemma C) | margin |
|---|---|---|---|
| (V) | m + 2H + ε ≤ \|S\| | 1/12 + 1/60 ≤ 1/8 | N/40 |
| (O1) | τ + 2c ≤ x₀ − 3; for ε = 1, τ + 2c + 2 ≤ p² ≤ x₀ − 3 | window (7N/12, 2N/3) ∋ 5N/8 | N/24 each side |
| (O2) | 2a + 8H + 4ε + 1 ≤ σ | 1/12 + 1/15 ≤ 1/4 | N/10 |
| (O3) | 4a ≤ N + 1 − 3σ | 1/6 ≤ 1/4 | N/12 |
| (F) | F ≤ a | 1/60 ≤ 1/24 | N/40 |

(V) is the V-currency: one V per triple and per five, two per six, one for 2e: a + c + 2H + ε ≤
|V| = |S|. Parities: x₀ ≡ 2 (mod 4), so each window starts at y ≡ 1 (mod 4) and contains exactly
y, y+1, y+2, y+4, y+5, y+6 of E.

## 5. Packing (layer C; PAPER)

A column k ≥ 3 of height L takes the tile of size 0, 5, 6, 3 for L ≡ 0, 1, 2, 3 (mod 4), then
quads. The numbers match by construction: (a − F) + c = m − F triples, F fives, H sixes.
Column 1 takes J and the quads not used elsewhere. That the quads suffice and column 1 is filled
exactly is the Count (cells = exponents; Design L Lemma 3): (cells of column 1) − |J| =
4·(surplus quads) ≥ 0, which needs **(J)** |J| ≤ L₁ − ζ: J has at most one single per run (≤ 6
in O including the hole, 1 in V), one domino per chain and the 1, so |J| ≤ 12 ≤ L₁ − 1 for
N ≥ 4096.

(In B's language the inventory is (threes, fives, sixes) = (m − F, F, H): one point, no polytope,
because the families are generated with exactly these lengths.)

## 6. Balance (layer L; LEAN core in `Bank.lean`)

The *size* of a placed tile is Σ offset · signed value; it does not depend on where the tile sits.
* **AP quads are adjustable coins** (`blockQuad_sizes`, LEAN): {x, x+6 | x+2, x+4} has size 0, 6,
  8 or 10 by internal order (sign by mirroring). The *bank* = all odd AP quads; K of them.
* **Bank lemma** (`bank`, LEAN): K ≥ 2 coins reach every even t with |t| ≤ 10K.
* **Greedy lemma** (`greedy`, LEAN): items d₁ ≥ d₂ ≥ …, each ≤ B + (sum of the later ones): signs
  exist with |Σ ± dᵢ| ≤ B.
* **Parity** (PAPER): the parity of the total does not depend on the signs; an A-triple ordered
  (s, b, v) has size v − s (odd), ordered (b, v, s) size 2s + v (even): switch one if needed.
* **Hypotheses** (PAPER): with fixed orders, A-triple v − s ≤ N, C-triple exactly 4c (order
  (s′, v′, b′)), five, six, quad ≤ N, junk cell at level i: i·x ≤ (L₁−1)N. Items ≤ 10K satisfy the
  greedy hypothesis trivially; a larger item exceeds 4c, so all c C-triples come later, and it
  suffices that **(Bk)** K ≥ 2, 4c ≤ 10K and **(Lv)** (L₁−1)N ≤ 4c².
  K ≥ (free odd − 2F − 35)/4 with free odd = |O| − 2(a + c) − 2F − 4H − 2ε ≈ 17N/120, so
  K ≈ 7N/240 and 10K ≈ 0.29N ≥ 4c ≈ N/6.
Then the greedy residual is even and of absolute value ≤ 10K; the bank cancels it.

*Relation to Agent C's balance lemma* (BALANCE.md on exp/beauty-c): C's black box needs every item
to have an order with |D| < 3N/4 and a ladder of AP quads of steps 2, …, 2^J ≥ 3N/40. Here column 1
holds loose junk cells of size up to (L₁−1)N, which violates the first hypothesis; the bridge
(c C-triples of equal size 4c) replaces the upper rungs of the ladder. Both routes need only the
step-2 rung from the tiling's ordinary quads. If column 1 were tiled too, C's lemma would apply
with a ladder carved from the free odd runs.

## 7. Constants and where they come from

| constant | origin |
|---|---|
| N/4, N/2 | the forced base set (T1) |
| 1/12, 1/60, 1/120, 1/8 | densities of odd, ≡ 1, ≡ 2 (mod 4) heights, and of S (= V) |
| c = \|S\| − m − ε | S used exactly (no choice) |
| 5N/8 for p² | middle of the free window (7N/12, 2N/3); any odd square in it works |
| 0, 6, 8, 10 | the four balanced orders of an AP quad of step 2 |
| ½ log₂N + 2 | counting error |
| N₀ = 6352 | `ineq.py`: last even N ≤ 2·10⁵ at which a corner of the error box of Lemma C violates an inequality: (O1p) 6350, (J) 4094, (Bk) 2402, (Lv) 1836, all others ≤ 906 |

Proof of the threshold (PAPER + finite check): each inequality is linear in (m, F, H) with a
margin ≥ N/40 at the densities and coefficient sum ≤ 30 on the errors, so it holds when
N/40 ≥ 30(½log₂N + 2) + O(1), e.g. for N ≥ 2·10⁵ (5000 > 330; (Lv) is quadratic); `ineq.py` checks every even N in
[100, 2·10⁵] at all corners.

## 8. What is still special (honest list)

The hole (artifact of the fives' shift by 2), the square gadget (forced by T2/R3), the exponent 1
(cheapest forced base→exponent move), one parity switch (needed for about half of all n, TESTED),
the two orientations of the triple identity (forced: one orientation holds ≤ N/16 triples), the
six (S-scarcity, SUMMARY §2).

## 9. TESTED

`tiling.py` (exact check: 1..2n used once, every prime balanced; `--big`: also the products modulo
five large primes): every n in [2598, 16000] and sampled n up to 524290, 0 failures; the failures
for 764 ≤ n < 2598 are all n ≡ 1 (mod 4) with p² below the window (the paper bound for the
window starts at n = 3176). `lite.py --v2` (same design with p² ≤ 21N/32): every n in [830, 25000].
