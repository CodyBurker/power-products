# Agent B — the packing layer: charges mod 4, five inequalities, a self-sustaining reserve

> **Round 2 (2026-12-20): see EXACT.md.** The frame cannot discard odd tiles (Agent H, gap 1.3):
> §5 items 2–3 below ("dissolve", "4-tiles are free") are SUPERSEDED. EXACT.md gives the exact,
> self-contained Theorem E (clock settings z_i; surplus odd tiles go in as 3+5 pairs, never
> dissolved), an explicit window, and the exact reserve Theorem R for the recursion.

Status labels per statement. Scripts in this directory; ranges in LOG.md.

Setting. Columns are given by their heights L ≥ 3 (a multiset M). Tiles have sizes 3, 4, 5.
A *packing* fills every column exactly with tiles. For an inventory we write
p = #3-tiles, q = #5-tiles; the 4-tiles are whatever is left (they are the abundant,
re-cuttable resource: STATE H2, Agent F H8). For the binary design, M = M(N) = heights
⌊log2(N/k)⌋ + 1 of the odd k with 3 ≤ k ≤ N/4 (column 1 apart).

## 1. Charges (PAPER, one line)

Give each tile the **charge** size − 4: a 3-tile has charge −1, a 4-tile 0, a 5-tile +1.

**Lemma 1 (one column).** A column of height L can be filled by a threes, c fives and some
fours iff 3a + 5c ≤ L and c − a ≡ L (mod 4).

*Proof.* The fours must fill L − 3a − 5c ≥ 0 cells, and L − 3a − 5c ≡ L + a − c (mod 4). ∎

So a tall column "sees" only the net charge of its odd tiles, modulo 4. Everything below is
bookkeeping of this one fact.

## 2. The packing theorem (PAPER; TESTED against exact DP)

Let n_r = #{columns with L ≡ r (mod 4)}, and the *forced* counts
f₃ = #{L ∈ {3, 7, 11}} + 2·#{L = 6}, f₅ = #{L = 5}, n₆ = #{L = 6}.

**Theorem 2.** Let p, q ≥ 0 with q − p ≡ ΣL (mod 4). The columns of M can be filled with
fours, at most p threes and at most q fives, the unused odd tiles having total charge
≡ 0 (mod 4), if and only if

    (1) p ≥ f₃                       (forced threes)
    (2) q ≥ f₅                       (forced fives)
    (3) p + q   ≥ n₁ + 2n₂ + n₃      (number of odd tiles)
    (4) 3p + q  ≥ n₁ + 2n₂ + 3n₃ + 4n₆
    (5) p + 3q  ≥ 3n₁ + 2n₂ + n₃

(The "unused" odd tiles are what the arithmetic dissolves into 4-tiles at the next level, §5;
their total charge is automatically ≡ 0 by the congruence.)

*Necessity.* Take one column, with a threes and c fives; by Lemma 1, c − a ≡ L = r (mod 4).
(3): a + c ≡ r (mod 2), and for r = 2 we have c ≠ a, so a + c ≥ |c − a| ≥ 2; hence
a + c ≥ (0, 1, 2, 1)[r]. (4): 3a + c ≡ c − a ≡ r and 3a + c ≥ 0, so 3a + c ≥ r; for L = 6 the
only filling is 3 + 3, giving 6 = r + 4. (5): a + 3c ≡ −r, so a + 3c ≥ (−r mod 4).
(1): L ∈ {3, 7, 11} has r = 3, so a ≥ 1 or c ≥ 3, and c ≥ 3 needs L ≥ 15; L = 6 needs 3 + 3.
(2): L = 5 has r = 1, so c ≥ 1 or a ≥ 3, and a ≥ 3 needs L ≥ 9. Sum over the columns. ∎

*Sufficiency — "cheapest exchange first".* Every column chooses one *minimal option*
(odd tiles of the right charge; Lemma 1 completes it with fours):

| L mod 4 | options | the second option fits iff |
|---|---|---|
| 0 | nothing | – |
| 1 | {5} or {3,3,3} | L ≥ 9 |
| 2 | {3,3} or {5,5} | L ≥ 10 |
| 3 | {3} or {5,5,5} | L ≥ 15 |

Columns with only one option are exactly L ∈ {3, 5, 6, 7, 11} (and r = 0): they use (f₃, f₅).
Let x₁, x₂, x₃ be the numbers of the other (two-option) columns with r = 1, 2, 3. Start with
every r = 1 column on {5}, every r = 2 column on {5,5}, every r = 3 column on {5,5,5}, and
switch columns one at a time, cheapest first:

* r = 3 columns {5,5,5} → {3}: step (+1, −3) in (threes, fives), x₃ times;
* r = 2 columns {5,5} → {3,3}: step (+2, −2), x₂ times;
* r = 1 columns {5} → {3,3,3}: step (+3, −1), x₁ times.

The visited points (P_t, Q_t) form a convex lattice path from (f₃, f₅ + x₁ + 2x₂ + 3x₃) to
(f₃ + 3x₁ + 2x₂ + x₃, f₅) whose three straight pieces lie exactly on the boundary lines of (4),
(3) and (5) (direct check: e.g. the start satisfies 3P + Q = 3f₃ + f₅ + x₁ + 2x₂ + 3x₃ =
n₁ + 2n₂ + 3n₃ + 4n₆). Let t be the last index with P_t ≤ p (exists by (1)). If t is the end,
Q_t = f₅ ≤ q by (2). Otherwise P_t ≤ p < P_{t+1} and the step t → t+1 lies on one piece:
- piece (+1, −3): p = P_t, and (4) gives q ≥ Q_t;
- piece (+2, −2): p ∈ {P_t, P_t + 1}; (3) gives q ≥ Q_t − (p − P_t); if p = P_t + 1 the
  congruence q − p ≡ Q_t − P_t (mod 4) rules out q ∈ {Q_t − 1, Q_t}, so q ≥ Q_t + 1;
- piece (+3, −1): p ≤ P_t + 2, and (5) gives q ≥ Q_t − (p − P_t)/3 > Q_t − 1.
In every case (P_t, Q_t) ≤ (p, q): pack with that option choice and leave the rest unused.
The unused charge is (q − Q_t) − (p − P_t) ≡ ΣL − ΣL ≡ 0. ∎

TESTED (`frontier.py`, `sweep_frontier.py`): for every even N in [8, 8000] the upward closure of the exact feasible set (computed by DP) equals the set cut out by
(1)–(5) and the congruence; the closed forms of the right-hand sides were checked against brute
force for L ≤ 200 (`margin.py`).

*Picture for the explainer.* The feasible region in the (threes, fives) plane is the region above
a convex staircase with three slopes −3, −1, −1/3: the three ways of buying fives with threes
(555 ↔ 3, 55 ↔ 33, 5 ↔ 333), used cheapest first. Short columns are rigid (they pin the corner
(f₃, f₅)); each column ≡ 1, 2, 3 (mod 4) contributes one segment.

**Exact version (TESTED, cited theorem).** Without discarding, the exactly packable inventories
are precisely the lattice points (in the coset c − a ≡ ΣL mod 4) of the Minkowski sum of the
column polygons conv(D_L) (`region.py`, `sweep_frontier.py`: every even N ≤ 8000). This is the
2-dimensional lattice-polygon Minkowski property (Haase–Nill–Paffenholz–Santos, *Lattice points
in Minkowski sums*, 2008, for lattice polygons; not re-proved here). Edge directions of all
conv(D_L) are the seven elementary exchanges 3333↔444, 5555↔44444, 35↔44,
334↔55, 333↔45, 3444↔555, 33333↔555 (`polygons.py`).

## 3. Doubling: the demand moves by second differences of a 4-periodic function (PAPER)

Write G_u(M) for the right-hand side of inequality u (u = (1,0), (0,1), (1,1), (3,1), (1,3)),
G_u = Σ_columns g_u(L), where g_u is 4-periodic in L except at L ≤ 11 (closed forms in
`margin.py`; put g_u(L) = 0 for L ≤ 2).

By H1 (verified independently: `columns.py`; Agent F FOUNDATIONS S3) the height multiset at 2N
is twice that at N, corrected for each set bit j of N by (j+1, j+1) → (j, j+2), the top bit t
giving one extra column of height t. Hence, exactly,

    e_u(N) := G_u(M(2N)) − 2·G_u(M(N)) = Σ_{set bits j < t} Δ²g_u(j+1) + g_u(t),
    Δ²g(L) = g(L−1) + g(L+1) − 2g(L).

(TESTED for every even N ≤ 3000; PAPER: it is H1 summed against g_u.) And M(2N + 2) = M(2N)
(Agent F; TESTED N ≤ 4096), so both transitions have the same demand.

For large L the second differences are, by L mod 4 = 0, 1, 2, 3:
(1,1): (+2, 0, −2, 0); (3,1): (+4, 0, 0, −4); (1,3): (+4, −4, 0, 0); (1,0), (0,1): 0.
**Conservation law:** the second differences of a 4-periodic function sum to 0 over a period, so
the correction a fixed bit pattern causes cancels over every 4 consecutive doublings (its bits
move up one place per doubling). For N ≥ 128, |e_u(N)| ≤ 4·popcount(N) + 3 and the positive part
comes only from bits j ≡ 3 (mod 4) (plus the top term and finitely many small-L exceptions).

## 4. The reserve theorem (PAPER)

For an inventory v = (p, q) at N define its **reserve** μ_u(v) = u·v − G_u(M(N)); Theorem 2 says
v is usable iff all five reserves are ≥ 0 (and the congruence holds).

**Theorem 3.** Suppose the arithmetic turns an inventory v at N into 2v + δ at N' ∈ {2N, 2N+2}
with |u·δ| ≤ K·(u₁ + u₂) (a bounded boundary cost) and the right total. Then
μ_u(N') ≥ 2μ_u(N) − e_u(N) − K(u₁+u₂). Consequently, if μ_u(N) ≥ R(N) := 4·ℓ(N) + 4K + 7 for all
u (ℓ = number of binary digits), then μ_u(N') ≥ R(N'), and the inventory is usable at every
descendant of N.

*Proof.* μ_u(N') = u·(2v + δ) − G_u(N') = 2μ_u(N) − (G_u(N') − 2G_u(N)) + u·δ. Then
2R(N) − (4ℓ + 3) − 4K = 4ℓ + 4K + 11 = R(N') since ℓ(N') = ℓ(N) + 1. ∎

So **relative errors are summable**: μ/N converges along every digit sequence, and the
admissible region (reserve ≥ O(log N)) is preserved forever. TESTED, much sharper than the
bound: starting from the inventory of maximal reserve at N₀ (`reserve.py`), every digit
sequence of length 9 keeps all reserves ≥ 0 for every even N₀ ∈ [988, 2048] (K = 0); all failing
N₀ are ≤ 986 (`chains.py`). The maximal reserve a design at N can carry grows like N/260
(cap = 2, 7, 15, 31, 63 at N = 2^10..2^14), against a need of O(log N).

## 5. The interface with the arithmetic (what the tiles must supply)

The geometry needs from the arithmetic exactly:
1. **Odd tiles double:** after a split step the inventory is 2v + δ, δ bounded (S1/S2; Agent F:
   N ≢ 0 mod 8 and N → 2N+2 cost O(1) boundary elements; type conservation keeps every child's
   size and type).
2. **Odd tiles may be dissolved, never created:** surplus odd tiles of even total size (pairs of
   parent odd tiles) become 4-tiles at the next level (H2: a union of whole zero-sum tiles of even
   total size has an even number of elements of each type d, so its children pair into quads).
   Theorem 2 is stated in exactly this "at most p, at most q" form. A surplus of odd charge-0
   that is not a union of parent pairs (e.g. one child 3 and one child 5) is placed as one
   neutral pair 3+5 in place of 4+4.
3. **4-tiles are free** (any number needed to complete columns).
4. **A base design with a reserve** μ_u ≥ R(N₀) in all five functionals (in practice much less:
   about the maximal reserve, §4). This is the one genuine demand on the base: the base design
   must use 3+5 instead of 4+4 in a few dozen tall columns.

What the geometry does NOT need: any local exchange, any knowledge of which column a tile came
from (translation invariance), or anything about the exponents beyond their sizes. Column 1
(free singles) only absorbs the mod-4 bookkeeping of its own children (top-bit correction) and
costs O(1) per step; it is part of the arithmetic's δ.

NOT covered (other agents): the 2-adic balance D (Agent C), the arithmetic of the boundary
elements for N ≢ 0 (mod 8) and of 2N+1, 2N+2 (Agents D/G), the base designs.
