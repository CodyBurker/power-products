# ONE_PAGE.md — the proof strategy on one page (Agent N)

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.**
Status tags: [LEAN name] = kernel-checked (exp/beauty-ln, exp/slide-lean; `LEAN_MAP.md`);
[CAND] = paper argument (CL, G, SQ) not yet in Lean; [TESTED] = my `scripts/build.py`.

**Theorem.** For n ≥ 3 the numbers 1..2n can be paired as (base, exponent) and the powers put on
two sides with equal products. Write N = 2n.

**1. Board.** Every x ≤ N is 2^j·m, m odd: the cell at *level* j of the *column* m. Columns with
≥ 3 cells (m ≤ N/4) are the **bases**; all other numbers are the **exponents**: the odd numbers
O ⊂ (N/4, N] and V = {x ≡ 2 mod 4, x > N/2}. Put S = O ∩ (N/4, N/2] = {σ, …, τ}; then V = 2S.
Count: #bases − n = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4) [`card_bases_mod4`].

**2. Frame.** Give every base a signed exponent ±e (sign = side). If the signed exponents of each
column m ≥ 3 sum to 0, the odd part of the product is 1; the power of 2 is 2^T,
T = Σ level·(signed exponent). A **tile** = a signed zero-sum set on consecutive cells of one
column; its **torque** D = Σ (offset in the tile)·(signed exponent) does not depend on where
the tile sits, and turning the tile over negates D. So: *a partition of the exponents into tiles
that stack exactly on the columns, with Σ D = 0, is a solution* [`solution_of_tiling`,
`wsum_shift`, `solution_of_columns`]. The cell 1 (level 0, base 1) may hold any exponent.

**3. Tiles.** Triple {s, v ‖ b}, s + v = b: D = ±(v − s) with b in the middle, ±(2s + v),
±(s + 2v) otherwise; never 0. Quad = two pairs {A, A+δ}, {B, B+δ} (*dominoes* of equal length):
D = ±(A − B + 2δ); for four consecutive odd numbers (a **coin**) the eight orders give
D ∈ {0, ±6, ±8, ±10} [`apOrders_D`]. Five = triple with b pushed up by 4, paid by a domino of
length 4: {s, v, x+4 ‖ b+4, x}. Six = a domino of length 4 against two of length 2:
{w+4, x, y ‖ w, x+2, y+2}. (All are "dominoes whose signed lengths add to 0", the triple having
one end at 0; U's parallelogram lemma [`parallelogram_defect`, agent's report].)

**4. Demand.** A column of usable height L takes a head tile of size 0, 5, 6, 3 for
L ≡ 0, 1, 2, 3 (mod 4), then quads [`packing`, `solution_of_inventory`]. Let m, F, H be the
numbers of columns with L odd, ≡ 1, ≡ 2 (mod 4): m ≈ N/12, F ≈ N/60, H ≈ N/120 up to O(log N)
[CAND, Lemma C3]. Needed: m − F triples, F fives, H sixes; the rest quads.

**5. Supply of triples: a fold and a slide.** Each triple needs one element 2r of V (r ∈ S) and
two odd numbers x < y with y − x = 2r (then r < 3N/8) or x + y = 2r (then r > 3N/8 if y > N/2):
each kind can use only half of V, |S|/2 ≈ N/16 < m, so both occur. With ε = [n ≡ 1 mod 4],
ι = [n ≡ 2 mod 8], m′ = m − ι, choose h ∈ {0, 1} with c := |S| − m′ − ε − h − 2ι ≡ ε (mod 2),
a := m′ − c (so a ≈ c ≈ |S|/3):

* **fold** (i < a): s_i = σ + 2i, v_i = 2·s_{a−1−i}, b_i = s_i + v_i (s_i + b_i is constant);
  the first F of them are the fives (b_i + 4);
* **slide** (j < c): b′_j = τ + 2 + 2h + 2j, v′_j = 2τ − 4ι − 4(c − 1 − j), s′_j = v′_j − b′_j
  (b′_j − s′_j is constant: the two odd numbers are v′_j/2 ∓ δ);
* **sixes**: H consecutive windows of 8 integers, starting at y₀ ∈ {x₀ − 1, x₀ − 3},
  y₀ ≡ b_{a−1} (mod 4), x₀ = 2σ + 4a + 4ε (the two forms of the 4 = 2 + 2 identity in a window).

S is used as: the first third for the fold (elements *and* labels), the second third as the
slide's left ends, the last third as the slide's centres (labels only — as numbers they stay
free). [CAND; TESTED]

**6. Closure.** The unused exponents form five runs of O and one run W of V. A run of even
length is cut into dominoes; evenly many dominoes of one length pair into quads; two consecutive
O-dominoes can be re-cut into two pairs of difference 4 for the fives [`closure_runs`,
`pairUp_spec`]. If the number of O-dominoes is odd, the bottom V-domino {w, w+4} and the O-pair
with the same midpoint form one "window" quad (forced: [`typeLaw`], [`windowQuad_ssum`]).
*Every run is even* [CAND, CL Thm 4]: (h) fixes the run of the slide's centres; the choice of y₀
(t) fixes the run below the fold's b-block; their neighbour follows by a count; the top run of
each track has the parity of the number of exponents that cannot be tiled, and that leftover is
its top element z (N − 1, or the top of W), placed on the cell 1 [`Piece.loose_valid`].

**7. The count ±1.** n ≡ 1 (mod 4): one base short; p = the largest odd number with p² ≤ n;
(p²)^e = p^(2e) with e = σ + 2a makes p² a base [`Piece.square_valid`]; p² is a hole in the run
of the slide's centres (made odd by (h)); if both sides of the hole are odd, its neighbours
{p² − 2, p² + 2} are a pair of difference 4 [CAND, SQ]. n ≡ 2 (mod 8): 1 is an exponent in the
triple 1 + (N − 2) = (N − 1). n ≡ 6 (mod 8): the top power of two is the exponent of 1.

**8. Balance.** If Σ D is odd, put one fold triple in the order with D = 2s + v. Turn the tiles
other than the coins over one by one, largest |D| first, always against the running sum; the
residue is even and at most 10·(number of coins); the coins realise it exactly
[`greedy`, `bank`, `balance_blocks`]. Needed: ≥ 2 coins and "each |D| ≤ 10K + (sum of the
smaller ones)", true with room because the c slide triples all have the same D ≈ N/6 [CAND].

**9. Room.** Steps 5–8 need the blocks to lie in the stated order: finitely many linear
inequalities with margins ≥ N/40 against count errors O(log N), and N/12 against 2.9√N for the
square [CAND: N ≥ 2000 (CL); Lean target n ≥ 4096]. Small n: existing certificates
[`power_products_proven`]. [TESTED: the rules of 5–8, with no search, give an exact solution for
every n ∈ [438, 8000] and already for n = 39; see `EXAMPLE.md`.]
