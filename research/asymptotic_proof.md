# Power Products for all large n: construction M1 and its proof

Status: PROOF DRAFT (2026-12-05), independently audited (`research/scratch/m1/AUDIT.md`: 4 BUG,
4 GAP, 6 NIT, all fixed in this text), written for formalization (milestone M1 of
`research/plan_full_lean.md` §5). It supersedes `research/proof_draft.md` for large n. There is
no per-n computation and no interval check: every counting condition is a linear main term
against a polylogarithmic demand, so it holds for all A ≥ A₀ with an explicit A₀ (§6).
Prototype: `research/scratch/m1/construct_m1.py`. It uses the optional refinement of §3.1 (R),
and it gives solutions accepted by the independent checker `scripts/verify.py` for every n tested
(n = 300000…531033 with step 7001 and 400001…400034 consecutively, parity-swap cases included; logs `research/scratch/m1/sweep_*.log`).

Compared with `proof_draft.md`, M1 needs none of the following:
* Lemma D (T0 ratios);
* the E1 counting (15 per period);
* parity pairing of singletons;
* isolation of row holes;
* Lemma N, Lemma W, D'Hondt and the (Zb)/(Z1)/(Z3) bookkeeping.

What remains is local greedy choices, Lemma H, Lemma C, and exact cancellation.

## 0. Notation and facts already in Lean

* N = 2n. *Rough* means coprime to 210, *smooth* means 7-smooth. ρ_0 = 1 < ρ_1 < … are the rough
  numbers. Φ(x) = #{rough k ≤ x}, Ψ(x) = #{smooth s ≤ x}.
  * `Rough.lean`: |35Φ(x) − 8x| ≤ 53.
  * `RoughSeq.lean`: ρ_{i+48} = ρ_i + 210; ρ_{i+1} − ρ_i ∈ {2, 4, 6, 8, 10}.
* Tiling (`Tiling.lean`): every smooth s lies in exactly one tile τ(s) = (t1 < t2 < t3 < t4),
  with t1·t4 = t2·t3 and t4 ≤ 6·t1. Write m_s := max τ(s).
* Gadget (τ, k), k rough: cells t_i·k. Every x ≥ 1 is a cell of exactly one gadget,
  (τ(sv x), rough x) (`Gadget.lean`). Its max cell is cellMax x = m_{sv x}·rough(x); cellMax x ≤ 6x.
* Core (`Core.lean`): for r = n mod 4, a balanced set of c_r pairs. Its numbers are the cells C_r
  of the first t_r fixed tiles with k = 1 (all ≤ 20) and the top numbers N − d, d < j_r ≤ 10.
  Here 4 | n − c_r.
* Bases (`Base.lean`): G := (n − c_r)/4 and A := selA(r, G), the least A with G non-core gadgets
  of max ≤ A. Then baseSet(r, A) has exactly 4G cells.
* Type of a gadget: (u, v) = (t2 − t1, t3 − t1) ∈ ℤ⁴ (exponent vectors over 2, 3, 5, 7). The
  basis e1 = (1,0,0,0), e2 = (0,1,0,0), d5 = (−2,0,1,0), d7 = (0,2,0,−1) is unimodular, and
  ≡ the standard basis mod 2. The *AB types* are those of the tiles {1,2,3,6} and all T0 tiles
  (e1, e2), {4,5,8,10} (d5, e1) and {7,9,14,18} (d7, e1). Every other type is *non-AB*.

**Gadget identity** (`Square.lean`, `Design.lean`). Give a gadget (τ, k) the exponent square
{x, x+p, x+q, x+p+q} with an orientation (P, Q) ∈ {(±p, ±q), (±q, ±p)}: corner exponents x₀,
x₀+P, x₀+Q, x₀+P+Q on cells t1, t2, t3, t4, with t1, t4 on the left and t2, t3 on the right.
The k-parts cancel, and the smooth defect (left minus right) is P·v + Q·u. **If the bases
partition into gadgets, E partitions into squares, and the defects sum to 0, the result is a
solution** (`solution_of_items`).

## 1. Bases and the parity swap

B₀ := baseSet(r, A); E₀ := [1, N] \ (B₀ ∪ C_r ∪ {N − d : d < j_r}). Then |E₀| = 4G.

Every square has an even number of odd elements, since x + (x+p+q) = (x+p) + (x+q). So E must
have an even number of odd elements. If #odd(E₀) is odd, apply the **parity swap**:
* g_G is the gadget with max cell A.
* π(τ) := #odd cells of τ mod 2. This is the parity of #odd cells of (τ, k), as k is odd.
  π({1,2,3,6}) = 0 and π({4,5,8,10}) = 1.
* g′ is the gadget (τ′, k′) with τ′ ∈ {{1,2,3,6}, {4,5,8,10}}, π(τ′) ≠ π(g_G), k′ > 1, and
  least max cell A′ > A.
* B := B₀ \ cells(g_G) ∪ cells(g′).

The rough numbers have gaps ≤ 10, so A′ ≤ A + 100. Set A* := A′ (A* := A if there is no swap).

**Lemma B.** |B| = 4G and #odd(E) is even, where E := [1, N] \ (B ∪ C_r ∪ top). Moreover:
* (B1) (A, N − j_r] ⊂ E ∪ {A′}, so I := (A*, N − j_r] ⊂ E and (A, A*) ⊂ E.
* (B2) For x ≤ A with x = s·ρ_i (s = sv x): x ∈ E ⇔ i ∈ J_s, where, apart from swap changes,
  J_s = [Φ(A/m_s), Φ(A/s)) (`nonbase_iff_index`). The swap adds to J_s the index
  Φ(A/m_s) − 1 for the ≤ 4 cells of g_G (adjacent below the interval, or the singleton class
  {A}). It deletes ≤ 3 indices (cells of g′ below A).
* (B3) Every x ∈ E with x ≤ A satisfies x ≥ A/6, because cellMax x ≤ 6x.
* (B4) |I| ≥ N − A − 110 ≥ 0.0474·A − 2000 (`gadgetCount_linear` with the 132 tiles of top
  ≤ 10⁵: 8G ≥ (64/35)·0.572832·A − 1844).

*Proof.* (B1): base cells other than A′ are ≤ A. (B2): x ∈ B₀ ⇔ cellMax x ≤ A, and
cellMax(sρ_i) = m_s·ρ_i. (B3), (B4): as stated. ∎

## 2. Classes and runs

For smooth s ≥ 2, the *class* s is E ∩ s·{rough}, with indices J_s ⊂ [0, Φ(A)). J_s is an
interval, extended by ≤ 1 index below and minus ≤ 3 single indices over all s. So the maximal
runs of consecutive indices in all J_s number **≤ Ψ(A) + 3**. The rough class (s = 1) is
R := E ∩ [1, A] ∩ rough. Ideally R = rough ∩ (A/6, A]. The swap adds ≤ 1 element just below
(A/6, A] and deletes ≤ 1, call it k_del.

## 3. The exponent partition (E)

### 3.1 Chunk squares (classes s ≥ 2)

Cut each run [i₀, i₁) from the bottom into chunks of 96 indices. A chunk [c, c+96) gives the 24
squares

  Q(s, i) = {sρ_i, sρ_{i+1}, sρ_{i+48}, sρ_{i+49}}, i = c, c+2, …, c+46,

of shape (p, q) = (s·g_i, 210 s), with g_i = ρ_{i+1} − ρ_i ∈ {2, 4, 6, 8, 10}. These are squares
because ρ_{i+48} = ρ_i + 210, and p < q. The chunks of a run are disjoint, and the squares of a
chunk partition it. The remaining ≤ 95 indices of each run give the **singletons** S. Together with
the elements of (A, A*) ⊂ E (≤ 99):

  |S| ≤ 95·(Ψ(A) + 3) + 99 =: s₀(A).

Class squares of one class have ≤ 5 shapes, so there are **≤ 5Ψ(A) class shapes**.

*(R) Optional refinement (lowers A₀; used by the prototype).* In each run, pair the leftover
indices consecutively. Group all these pairs globally by difference and join them two by two into
squares (two disjoint pairs (a, a+d), (b, b+d) with a < b form the square (a, d, b − a)). This
leaves ≤ 1 pair per difference and ≤ 1 element per run. These squares join the absorber (§4).
Then |S| ≤ 2Ψ(A/2) + Ψ(A) + 102 (leftover differences are even smooth numbers < A), as in
Lemma S of `proof_draft.md`. The ≤ 24(Ψ(A) + 3) (R) squares go into 𝒬_W (audit GAP 4).

### 3.2 Singletons: a near rough cell and a partner pair on top

Let D̄ := ⌊|I|/8⌋. Process e ∈ S in increasing order. Choose a rough cell o(e) ∈ R, unused so far
and ≠ k_del, with 7 ≤ o(e) − e ≤ D̄ if e ≤ A − D̄, and with 7 ≤ e − o(e) ≤ D̄ otherwise.

*Existence.* By (B3) the window, cut at A (e may exceed A by ≤ 99), lies in (A/6 + 6, A]. Every
rough number there is in R, except k_del. The cut window has ≥ D̄ − 98 integers (audit BUG 3), so
by `Rough.lean` it holds ≥ (8/35)(D̄ − 106) − 106/35 rough numbers. ≤ |S| of them are used, and 1
is k_del. **Condition (S1):** (8/35)(D̄ − 106) − 4 > s₀(A).

Here D̄ ≤ 5A/12, so e − D̄ > A/6 in the second case. The pair {e, o(e)} has difference D_e ∈ [7, D̄]. It is completed in §3.4 by a partner pair
(t, t + D_e) ⊂ I into the square {min, max, t, t + D_e}.

### 3.3 Rows of the rough class

Let O := {o(e)} ∪ {k_del}. In each residue class mod 210 (48 *rows*), pair the remaining cells
of R \ O consecutively from the bottom. Two consecutive remaining cells of a row differ by 210·m,
where m − 1 is the number of cells of O between them. So
* the differences take ≤ |O| + 1 distinct values;
* every pair with m ≥ 2 contains a cell of O between its elements.

Group the row pairs by difference, sort each group, and join it two by two into squares (two
disjoint same-difference pairs always form a square). This leaves ≤ |O| + 1 *leftover row pairs*
(y, y + 210m) with m ≤ |O| + 1. The top cell of each row of odd remaining length is a **T cell**:
|T| ≤ 48. Every row of R reaches (A − 210, A] in the ideal set, so T ⊂ (A − 210(|O| + 2), A].

**Counting** (§4 needs it): the number of 210-pairs (m = 1) is ≥ (|R| − 48 − 3|O|)/2. So the
number of *210-squares* (shape (210, Δ)) is ≥ (|R| − 48 − 3|O|)/4 − |O| − 2.

### 3.4 The top interval

Split I = (A*, N − j_r] into I_low = (A*, h*] and I_top = (h*, N − j_r], where |I_top| = 4b is
the largest multiple of 4 that is ≤ |I|/4. I_top is cut into b blocks {x, x+1, x+2, x+3} (shape
(1, 2)). All *holes* are placed in I_low, inside [A* + 4, h* − 3], pairwise ≥ 7 apart:
* (i) for each T cell y, a triple a < b < c, c = a + b − y: square {y, a, b, c};
* (ii) for each singleton pair and each leftover row pair (difference D ≤ D̂ := max(D̄,
  210(|O| + 1))), a pair (t, t + D): square {y, y + D, t, t + D}.

Do (i) first, greedily from the bottom, then (ii). Let h₀ := 3|T| + 2(|S| + |O| + 1) be the
total number of holes.
* *(ii) exists:* each existing hole forbids ≤ 26 values of t. **Condition (I1):**
  |I_low| − 6 − D̂ > 26·h₀.
* *(i) exists:* choose a ∈ [A* + 7, A* + 7 + 13h₀] free (each hole forbids ≤ 13 values), so
  a − y ≥ 7. Then choose b ∈ [a + 7, a + 7 + 26h₀] such that b and c = b + (a − y) are free (each
  hole forbids ≤ 13 values of b and ≤ 13 of c; there are 26h₀ + 1 candidates). Spacing: c − b =
  a − y ≥ 7. Since c − A* = (b − a) + (a − A*) + (a − y) and a − y = (a − A*) + (A* − y),
  c − A* ≤ (7 + 26h₀) + 2(7 + 13h₀) + 100 + 210(|O| + 2) = 121 + 52h₀ + 210(|O| + 2)
  (audit BUG 1: the earlier text dropped one (a − A*) term).
  **Condition (I2):** 210(|O| + 2) + 52h₀ + 124 ≤ |I_low|.

Then **Lemma H** (`Holes.lean`, `holes_lemma`) partitions I_low minus the holes into squares.
Its hypotheses: the holes are spaced and placed as required. The count is ≡ 0 mod 4 and the
number of odd elements is even, because E, every square so far and I_top have these properties.
Lemma H gives ≤ ⌊3h₀/2⌋ squares that are not blocks (a hole can give a local square and a
straddle square; audit BUG 2) and blocks otherwise. The Lean `holes_lemma` must be strengthened
to say this (audit GAP 3): `L = blocks ++ M` with `M.length ≤ 3 * hs.length / 2`.

**Lemma E.** Under (S1), (I1) and (I2), E is the disjoint union of:
* the chunk squares (shapes (s·g, 210 s));
* the blocks of I_top and of Lemma H;
* the *irregular* squares:
  * the row squares;
  * ≤ |S| + |O| + 1 partner squares;
  * |T| ≤ 48 triple squares;
  * ≤ ⌊3h₀/2⌋ non-block Lemma H squares;
  * the (R) squares (≤ 24(Ψ(A) + 3)).

The number of irregular squares other than row squares and (R) squares is
≤ (|S| + |O| + 1) + |T| + 3h₀/2 ≤ 2h₀ ≤ 3h₀ + 50, because h₀ = 3|T| + 2(|S| + |O| + 1).

## 4. Balance (Z): exact cancellation plus an absorber

**Lemma Z (abstract).** Let 𝒢 be gadgets with types and 𝒬 squares with shapes, |𝒢| = |𝒬|.
Every coefficient is < N. Let K := ⌈N/210⌉ + 2. Partition 𝒬 = 𝒬_pair ⊔ 𝒬_W, where:
* every shape occurs an even number of times in 𝒬_pair;
* 𝒬_W contains ≥ 660 blocks and ≥ 4K squares with a coefficient 210, and
  |𝒬_W| ≥ 660 + 4K + 2 (audit NIT 2; holds via the row squares).

Let c_τ := #gadgets of type τ. Suppose:
* (Z1) some non-AB type τ* with u + v of odd weight mod 2 has c_{τ*} ≥ 2;
* (Z2) c_{(d5,e1)} ≥ 222 + K, c_{(d7,e1)} ≥ 222 + K, c_{(e1,e2)} ≥ 222 + 2K;
* (Z3) |𝒬_W| + 4 ≤ c_{(e1,e2)} + c_{(d5,e1)} + c_{(d7,e1)};
* (Z4) 𝒬_pair contains ≥ |X| + 1 ≤ 47 blocks (for X, §4 step 1, and a parity block).

Then there is a bijection 𝒢 → 𝒬 and orientations with total defect 0.

*Construction.*
1. *X (singles):* one gadget of each non-AB type with odd count. If none of these has a type of
   odd weight, add two gadgets of τ*. There are 48 tile types, 45 non-AB, so |X| ≤ 47. Each gets a block from 𝒬_pair, with
   orientation (1, 2) or (2, 1) and signs +.
2. *Pairs:* the remaining non-AB gadgets come in same-type pairs. Choose W ⊂ AB gadgets with
   |W| = |𝒬_W| (+1 block moved in from 𝒬_pair if the parities require it) and
   c_τ − |W ∩ τ| even for each AB type. This is possible by (Z2), (Z3) and parity counting:
   |𝒬| ≡ |𝒢| gives the matching parities. The remaining AB gadgets also come in same-type pairs.
   Pair the remaining squares of 𝒬_pair by equal shape. Match square pairs with gadget pairs
   arbitrarily (the counts agree). A gadget pair (g₁, g₂) of type (u, v) with a square pair of
   shape (p, q) gets orientations (p, q) and (−p, −q): the defects cancel exactly.
3. *Absorber W:* each W gadget of type (b₁, b₂) receives one square of 𝒬_W.
   * 220 blocks per AB type, alternating which direction gets the 1.
   * K squares with coefficient 210 directed to d5 (on (d5, e1)), K to d7 (on (d7, e1)),
     K to e2 and K to e1 (on (e1, e2)).
   * All other 𝒬_W squares arbitrarily.

   Each basis direction b now has a multiset C_b of coefficients, each to be signed
   independently. C_b holds ≥ 210 values in {1, 2} including a 1, ≥ K values 210, and all values
   < N. So Σ_{c ≤ 210} c ≥ 210K ≥ N + 420 > max C_b, and by **Lemma C** (`complete_of_blocks`,
   P = 210) C_b is *complete*.
4. *Signs:* the X defects sum to a vector R with |coord_b R| ≤ 48·2·Σ|coord(u)| + … ≤ 10⁴ < ΣC_b.
   The total is zero iff each C_b is signed to t_b := −coord_b(R). By `Complete.exists_signed_sum`
   this is possible iff t_b ≡ ΣC_b (mod 2) for all four b.
5. *Parity:* flipping one block on an AB gadget of type (b₁, b₂) changes the parity of ΣC_{b₁}
   and of ΣC_{b₂}. The three AB types give the even-weight subspace of F₂⁴. Flipping the block
   of an X gadget of odd-weight type changes t by u − v, of odd weight (audit NIT 3). Together these span F₂⁴, so
   ≤ 4 flips achieve the parity. A flip keeps ≥ 109 ones in every direction, so Lemma C still
   applies. ∎

*Application.* Here:
* 𝒬_W is all irregular squares, one chunk square of each class shape of odd multiplicity
  (≤ 5Ψ(A)), and 660–661 blocks;
* 𝒬_pair is all other chunk squares and blocks.

The coefficient-210 squares are the row 210-squares.

## 5. Conditions (all for the given n, with A = selA(r, G))

With s₀ = s₀(A), |O| ≤ s₀ + 1, h₀ ≤ 3·48 + 4s₀ + 4. **Upper bound on N** (audit GAP 1):
4G = |B₀| ≤ A, so N = 2c_r + 8G ≤ 2A + 26 (sharper: N ≤ 1.0484A + O(Ψ)); it is used for
K = ⌈N/210⌉ + 2, for D̄ ≤ 5A/12, and for converting A₀ into a bound on n.
* (S1) (8/35)(⌊|I|/8⌋ − 106) − 4 > s₀;
* (I1) |I|·(3/4) − 6 − max(|I|/8, 210(s₀ + 2)) > 26h₀ (with |I_low| ≥ 3|I|/4);
* (I2) 210(s₀ + 3) + 52h₀ + 124 ≤ 3|I|/4;
* (Z2), (Z3), (Z4), (210-count) with
  * c_{(e1,e2)} ≥ Φ(A/6) − 1 (tile {1,2,3,6}·k and the T0 gadgets), c_{(d5,e1)} ≥ Φ(A/10) − 2,
    c_{(d7,e1)} ≥ Φ(A/18) − 2 (k = 1 is core; the swap may remove g_G; audit BUG 4);
  * |𝒬_W| ≤ #row squares + 3h₀ + 50 + 5Ψ(A) + 661 (+ 24(Ψ + 3) with (R)), where
    #row squares ≤ (Φ(A) − Φ(A/6) + 2)/4;
  * 210-squares ≥ (Φ(A) − Φ(A/6) − 50 − 3(s₀ + 1))/4 − s₀ − 3 ≥ 4K;
  * blocks ≥ |I|/16 − 1 ≥ 661 + 50 + 47.
* (Z1): the tile {21, 24, 28, 32} (type ((3,0,0,−1), (2,−1,0,0)), u + v of odd weight) has
  ≥ Φ(A/32) − 1 ≥ 2 gadgets.

The main terms are:
* c_{AB} ≈ (8/35)(1/6 + 1/10 + 1/18)A = 0.07365A;
* #row squares ≈ (8/35)(5/6)A/4 = 0.04762A;
* 4K ≈ 0.01997A;
* |I| ≈ 0.0474A.

Everything else is O(Ψ(A)) = O(log⁴ A). Margins: (Z3) 0.026A; (Z2) d7 needs 0.005A of 0.0127A;
(210-count) 0.0476A against 0.020A.

## 6. Threshold

Use Ψ(A) ≤ (⌊log₂A⌋+1)(⌊log₃A⌋+1)(⌊log₅A⌋+1)(⌊log₇A⌋+1) (exponent box). With this bound, the
conditions of §5 hold for every A in [2.45·10¹¹, 2.45·10¹¹·1.01⁴⁰⁰⁰]. With refinement (R) they
hold for every A in [3.6·10⁹, 3.6·10⁹·1.01⁴⁰⁰⁰] (`research/scratch/m1/threshold.py`, after the
audit fixes). Each interval [L, 1.01L] is checked with the supplies, which are monotone lower
bounds, taken at L and the demands (Ψ, K, row squares) taken at 1.01L, so every A in the range
is covered, not only grid points (audit GAP 2). K uses N ≤ 2A + 26. Above that range they hold
because each demand is O(log⁴ A) against a linear main term. In terms of n, N ≈ 1.048A, so
n ≳ 1.3·10¹¹ (simple) or 1.9·10⁹ (with (R)). The binding conditions are (I1) and (I2): the top
interval must hold ≈ 4·95·Ψ(A) holes spaced 7 apart.

For the formal proof any explicit A₀ will do. Lean needs:
(a) the box bound on Ψ;
(b) the elementary inequality (L+1)⁴·C ≤ A for A ≥ A₀ with L = ⌊log₂ A⌋, by induction on doubling;
(c) the Φ bounds.

## 7. Formalization map (Lean, `PowerProducts/`)

| Piece | Status |
|---|---|
| Φ bounds, ρ periodicity and gaps | PROVEN (`Rough`, `RoughSeq`) |
| tiling, gadgets, cellMax ≤ 6x, unique decomposition | PROVEN (`Tiling`, `Gadget`) |
| base selection, \|baseSet\| = 4G, class membership | PROVEN (`Base`, `Classes`) |
| core balanced | PROVEN (`Core`) |
| gadget identity, design → solution | PROVEN (`Square`, `Design`) |
| G(A) ≥ linear (B4) | PROVEN (`gadgetCount_linear`) |
| Lemma H (existence), Lemma C, signed sums | PROVEN (`Holes`, `Complete`, `Signs`) |
| Lemma H with ≤ ⌊3h/2⌋ non-block squares (audit GAP 3) | to do |
| gadget orientations, absorber (§4 step 3–4) | PROVEN (`Orient`, `Absorb`) |
| pairing, grouping by difference | PROVEN (`Pairing`) |
| chunk squares, shift invariance of shapes | PROVEN (`Chunks`) |
| box bound for Ψ, polylog ≤ linear | PROVEN (`Psi`) |
| same-difference pairs → squares | PROVEN (`Squares`) |
| parity swap (B), A′ ≤ A + 100 | to do |
| runs (§3.1), \|S\| bound, #runs ≤ Ψ + 3 | to do |
| near rough cell (S1), rows (§3.3), top interval (§3.4) | to do |
| Lemma Z: selection of W and X, pairing by shape, parity flips (§4 steps 1, 2, 5) | to do |
| threshold inequalities (§5, §6) and assembly `power_products_large` | to do |
