# Tiling [1, N] (N = 2n) by universal gadgets (E3)

Labels: LEAN / PAPER / TESTED / CONJ as in `LOG.md`. Classification: `classification.md`.

A *gadget tiling* partitions [1, N] into gadgets: in each, the bases are cells k·g^{a_i} of one or
a few *classes* (k = the part of the number coprime to the generator primes S) and the exponents
are other numbers of [1, N]. If every gadget is universal (Theorem 1 of `classification.md`),
the tiling is a solution with no global bookkeeping at all (LEAN: `solution_of_blocks`). With
non-universal gadgets one needs the per-class zero sums (Z) plus |S| global balances (D)
(LEAN: `twoGen_design_balanced`, and `column_design_balanced` of research/elegant for S = {2}).

## 1. Obstructions

**T1 (PAPER). The binary scheme admits no tiling by single-class universal gadgets.**
For S = {2} and n ≡ 0, 3 (mod 4) every cell of every column of length L ≥ 3 must be a base
(R3). A column of length 3 holds positions 0, 1, 2 (consecutive), and by the criterion its only
universal identities are multiples of (1, −2, 1): exponents (e, 2e, e), not distinct. ∎
Remedy (PAPER): two L = 3 columns x, y with triples of 2-defects +d and −d form one universal
2-class gadget (criterion with classes x, y), so the global balance (D) of the binary design can
be made local by pairing the ±4 triples of R4. This removes (D) but not the odd columns.

**T2 (PAPER). Single-scale groups.** A zero-sum exponent group inside a window of ratio < 2 has
|P| = |M| (N1). For AP exponents on consecutive positions universality forces k ≡ 0 (mod 4)
(`classification.md`, Theorem 4). So designs whose class pieces have odd size need exponents at two
scales; designs with only quads (size 4) need one scale.

**T3 (TESTED). Quad capacity.** Suppose every class contributes its bases in groups of exactly 4
(any 4 cells of the class). The largest possible base density (over the classes k ⊥ S, k ≥ 2)
is φ_S ∫ 4⌊Ψ_S(c)/4⌋ dc / c² (φ_S = density of the integers coprime to S, Ψ_S(c) = number of
S-smooth s ≤ c), numerically (`capacity_density.py` for S = {2,3}; `capacity_quads.py`, direct
count at N = 10⁵, for all rows):

| S | quads (any 4 cells) | parallelogram quads (s₁s₄ = s₂s₃) | potential bases (class ≥ 3 cells) |
|---|---|---|---|
| {2} | 0.2667 | — | 0.4998 |
| {2,3} | **0.5556** | **0.4009** | 0.7212 |
| {2,3,5} | 0.6296 | — | 0.7747 |

Consequences.
* S = {2} cannot work with quads; the binary design survives only by using groups of every
  size L (and is then exactly critical, R3).
* With S = {2,3}, square gadgets on multiplicative parallelograms (the master proof's gadget
  type) reach only 0.40 < 1/2: **3-smooth tiles are too few for parallelogram (square) gadgets**;
  this is why the master construction needs 7-smooth tiles and a 4-dimensional defect.
* With S = {2,3} and *arbitrary* 4-subsets of a class the capacity is 0.5556 > 1/2 (margin N/18).
  Non-parallelogram quads have a defect, but it can be cancelled locally (§2).

(The parallelogram numbers: TESTED by exact cover for Ψ ≤ 22: a 3-smooth set Σ(c) = {2^i3^j ≤ c}
of size Ψ ≥ 5 is covered by disjoint parallelograms in exactly 4⌊(Ψ−1)/4⌋ cells, 0 for Ψ ≤ 4.)

## 2. The twin quad design (S = {2,3}): a universal tiling up to O(Ψ(N)) cells

Write every b ≤ N as b = k·s with s 3-smooth and k ⊥ 6. Either k = 1 (*class 1*: the 3-smooth
numbers) or k ∈ {6m − 1, 6m + 1} for a unique m ≥ 1 (*twin pair m*). Put c_m = ⌊N/(6m+1)⌋;
both classes of the pair contain the cells k·s for s ∈ Σ(c_m) (the *common indices*), and the
class 6m − 1 possibly one or more extra cells (6m−1)s ≤ N < (6m+1)s (*orphans*).

**Bases.** For m ≤ m* take as bases, in both classes of the pair, the cells with the
4⌊Ψ(c_m)/4⌋ smallest common indices; nothing for m > m*. With m* ≈ 0.0347 N this gives exactly
n bases up to a deficit < 8 (TESTED N ≤ 10⁶, `twin_design.py`), because the quad capacity is
0.5556 > 1/2. The index quads are parallelograms where possible (4⌊(Ψ−1)/4⌋ cells), the last quad
of a pair with Ψ ≡ 0 (mod 4) is an arbitrary 4-set.

**Exponents.** For a 3-smooth index s, the exponent cells of index s are s·K_s where K_s is a
*top segment of the integers ⊥ 6* ({k ⊥ 6 : 6μ_s + 1 < k ≤ N/s}), because the base pairs using s
form an initial interval m ≤ μ_s. Any 4 consecutive integers ⊥ 6 form an additive quadruple
(gaps (2,4,2) or (4,2,4)), and 8 consecutive ones are Q ∪ (Q + 12) with Q such a quadruple.
So K_s is cut from the bottom into *octets* s·(Q ∪ (Q + 12)).

**Gadgets.** Both are universal (criterion, several classes; LEAN for the first):
* *twin octet* (`twin_octet`, LEAN): twin classes x = 6m−1, y = 6m+1 on a parallelogram quad
  s₁s₄ = s₂s₃; exponent octet with dominoes (uᵢ, uᵢ + δ), u₁ + u₄ = u₂ + u₃, δ = 12s:

      (x s₁)^{u₁}(x s₄)^{u₄}(y s₂)^{u₂+δ}(y s₃)^{u₃+δ} = (x s₂)^{u₂}(x s₃)^{u₃}(y s₁)^{u₁+δ}(y s₄)^{u₄+δ}.

  (The defects of the two classes are ±δ·(p₂+p₃−p₁−p₄) in exponent-of-(2,3) coordinates and
  cancel because the quad is a parallelogram.)
* *double twin* (PAPER): for a non-parallelogram quad the twin unit has defect ±δ·w,
  w = p₂ + p₃ − p₁ − p₄ ≠ 0, the sign chosen by which twin gets the shifted copy Q + δ. Two twin
  pairs with the same quad and octets with the same δ, oriented oppositely, form a universal
  16-pair gadget (four free classes). Twin pairs with the same Ψ(c_m) have identical quads, so
  consecutive pairs can be matched.

**What is left (TESTED, `twin_design.py`).** Exponent cells not in octets (|K_s| mod 8 per index),
class 1, and the count fix:

| N | class 1 (Ψ(N)) | Σ_s (|K_s| mod 8) | Σ_s (|K_s| mod 4) | base deficit |
|---|---|---|---|---|
| 1 000 | 40 | 64 | 32 | 4 |
| 10 000 | 67 | 101 | 57 | 0 |
| 100 000 | 101 | 171 | 87 | 0 |

All of these are O(Ψ(N)) = O(log² N) cells. Everything else is tiled by universal gadgets.

Compared with the binary design: two primes instead of one, but **every group is a quad (one
scale), every gadget is universal (no global (D)), the multipliers k ⊥ 6 come in perfect twin
pairs, and the base rule is one line** ("the 4⌊Ψ/4⌋ smallest indices of the twin pairs m ≤ m*").
The odd-column problem of the binary design (N1, R7's 5- and 7-groups, ratio-3/2 exchanges)
does not occur.

## 3. The remaining obstruction and the missing ingredient

The O(Ψ(N)) exceptional cells come from three sources that a uniform (N-independent) rule cannot
avoid:
1. **Residues of K_s.** |K_s| is fixed by N/s and μ_s; for octets we need |K_s| ≡ 0 (mod 8), and
   the base rows force the μ_s to come in blocks of four equal values (row sums ≡ 0 mod 4), so the
   residues cannot all be chosen to vanish.
2. **Class 1.** The 3-smooth numbers have no free multiplier; as bases they only carry a
   defect (i e, j e), as exponents they must join a column (k = 1 is the bottom of the
   6-coprime integers: {1, 5, 7, 11} is an additive quadruple).
3. **The count** n − (bases of the regular part) and the twin-pair parity of the 16-gadgets.

Class 1 is the natural absorber: its cells are bases with *no* zero-sum condition, so they can
take any leftover exponents (Ψ(N) ≥ Σ_s (|K_s| mod 4) in the table, with half-octets s·Q as
extra single-class quads). The price is a **2-dimensional global balance** of the defects
(i e, j e) of class 1 and of the half-octets. Fine adjustments exist inside the regular part:
swapping two exponents of the same side inside a twin octet keeps every class sum and changes the
defect by (u_a − u_b)(p_a − p_b), with steps at every scale s. Turning this into a proof is
exactly a 2-D absorber lemma (workstream E5). So:

**Answer to the tiling question (current state).** A universal tiling theorem holds for all but
O(log² N) cells (twin quad design, structure PAPER, counts TESTED). A complete universal tiling
needs one extra ingredient: an absorber for O(log² N) cells with a 2-dimensional defect balance;
class 1 (the 3-smooth numbers, a free class) plus exponent swaps inside octets is the candidate.
No proof yet that this absorber always closes (CONJ).
