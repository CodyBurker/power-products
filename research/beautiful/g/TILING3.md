# TILING v3.1 — every column is a stack of tiles, and the closure is a rule (Agent G, round 3, 2026-12-20)

Labels: PAPER (argued here), LEAN (`Bank.lean` here, or cited), TESTED (`tiling3.py`; ranges in
§10), CONJ. Self-contained apart from two cited black boxes (§1: frame lemma; §7: bank and
greedy lemmas, LEAN). It does not use Design L's Count; the counting lemma is §2.
Version history (v3.0 with a search, the 21 failures, the h-shift) is in §11.

## 0. Statement, five sentences, shape

**Theorem G3.1.** For every n ≥ 726, the numbers 1..2n are paired as in the conjecture by the
construction below, in which *every* column, column 1 included, is a stack of zero-sum tiles,
and *every* choice is a rule (no search, no fallback).

* PAPER: layers T (families §4, closure §5), C (packing §6), L (balance §7). The closure (§5) is
  a residue table mod 8 whose entries are computed from explicit length formulas (§5.2), plus
  geometric obligations with margins ≥ N/60 (§5.4). Paper threshold: §5.4.
* TESTED (`tiling3.py`, which *checks* every obligation and never repairs): every n in
  [726, 20000] (§10). For n < 726 the theorem is already certified (master,
  `power_products_proven`).

**Five sentences.** (1) Every number up to 2n whose odd part is at most n/2 is a base; the
others (the odd numbers above n/2 and the numbers ≡ 2 mod 4 above n) are exponents, and they
form two arithmetic chains, O of step 2 and V of step 4. (2) Writing each base column k, 2k, 4k, …
as a stack of zero-sum tiles makes the odd primes balance automatically, and the prime 2 balances
when a weighted sum Σ D vanishes, which a greedy mirroring plus a bank of adjustable
arithmetic-progression quads achieves. (3) The tiles come from three identities — AP + AP = AP
(triples), equal differences (quads, fives) and the 8-window (sixes) — and each family is an
interval of a chain, laid out so the A-run ends exactly at 2n − 1. (4) What is left is five
runs (P, Q1, Q2, a domino, W), and the parity and residue class of each run depend only on
n mod 8 (because the number of odd column heights has the parity of the number of cells). (5) A
table indexed by n mod 8 says where z, the square, the number 1 and at most two "midpoint" quads
go, after which every run is even and splits into dominoes that pair into quads.

Proof in four steps, one per layer:

1. **Count** (§2): every count that occurs is its density up to ½log₂N + 3.
2. **Tiles** (§3–5): three identities; families are intervals of the two chains; the free set
   closes by the residue table.
3. **Pack** (§6): a column of height L takes one tile chosen by L mod 4, then quads.
4. **Balance** (§7): parity switch, greedy mirroring, step-2 bank (LEAN core).

## 1. Setting (PAPER)

N = 2n. **Bases**: x ≤ N whose odd part k is ≤ N/4. They form columns k·2^i (k odd, level i);
column k has height L_k = ⌊log₂(N/k)⌋ + 1 ≥ 3. **Exponents**: E = S ⊔ V ⊔ B with
S = odd numbers in (N/4, N/2] = [σ, τ], V = 2S (the x ≡ 2 mod 4 in (N/2, N]), B = odd numbers in
(N/2, N]. So E is **two chains**: O = S ∪ B (odd numbers in (N/4, N], step 2) and V (step 4).
Everything else (a multiple of 4 above N/2, or a number ≤ N/4) is a base. A set of consecutive
elements of one chain is a *run*.

**Frame lemma** (cited: `BinaryDesign/Compose.lean`; `research/elegant/Binary.lean`
`column_design_balanced`). Give every base x a signed exponent ±e. If every column k ≥ 3 has
signed sum 0 and Σ_x v₂(x)·(signed exponent of x) = 0, the two products are equal.

A *tile* is a set of exponents with a sign pattern of sum 0, put on consecutive cells of one
column. A column that is a stack of tiles has sum 0, and the *size* of a placed tile,
D = Σ (offset in tile)·(signed value), does not depend on where the tile sits in its column
(because Σ signed values = 0). So the second condition is Σ D = 0 (layer L).

**The cell 1 and the four residue classes** (counting: cells vs exponents, PAPER; F's T5/A2/A3).

| n mod 8 | cell 1 (level 0, weight 0) | column 1 to tile | special |
|---|---|---|---|
| 0, 3 | 1^z, z ∈ V | levels 1..t | — |
| 4, 7 | 1^z, z ∈ O | levels 1..t | — |
| 1, 5 | 1^z (parity by count) | levels 1..t | square: (p²)^σ = p^(2σ) |
| 2 | 1 is not a base: **1 is an exponent** in the triple {1, b ‖ b+1} | levels 1..t | — |
| 6 | 1^(2^t): the top cell 2^t becomes the exponent of 1 | levels 1..t−1 | — |

Here t = ⌊log₂N⌋. Why: #bases − n = 0, −1, +1, 0, i.e. **#bases − #exponents = 0, −2, +2, 0** for
n ≡ 0, 1, 2, 3 (mod 4) (corrected 2026-12-20 after Agent LN; the earlier text said "#bases − #exponents
= 0, −1, +1, 0"; PROOF.md Lemma 1.3). n ≡ 1: one
base short, the square p² (an exponent) becomes a base with exponent σ, and the cell p takes 2σ
on the other side ((p²)^σ = p^(2σ)), at level 0 of column p, which keeps height L_p − 1.
n ≡ 2: one base too many, so one base becomes an exponent; that it can be the number 1 inside a
tile needs an odd number of odd exponents, true iff n ≡ 2 (mod 8) (F, A2); for n ≡ 6 (mod 8)
the top of column 1 is used instead (F's fix), and it sits on the cell 1, whose weight is 0.
Every zero-sum tile has an even number of odd elements, so when z exists its parity is forced:
z is odd iff n ≡ 4, 7 (mod 8) (F, T5); for n ≡ 1 the count decides (both occur).

## 2. The counting lemma (PAPER; TESTED `counts.py`)

Columns of height L are the odd k ∈ (N/2^L, N/2^(L−1)]; an interval (u, 2u] holds u/2 ± 1 odd
integers, so K_L = N/2^(L+1) ± 1. Let m, F, H be the numbers of columns (**all** columns: column 1
with its height t or t−1, column p with height L_p − 1) whose height is odd, ≡ 1, ≡ 2 (mod 4).

**Lemma C3.** |m − N/12|, |F − N/60|, |H − N/120| ≤ ½log₂N + 3.

Proof. Σ_{L odd ≥ 3} 2^−(L+1) = 1/12, Σ_{L ≡ 1 (4), L ≥ 5} = 1/60, Σ_{L ≡ 2 (4), L ≥ 6} = 1/120.
Each residue class has ≤ ½log₂N + 1 heights below log₂N, each with error ≤ 1, plus the geometric
tail (≤ 1); column 1 and column p change one count by ≤ 1 each. ∎
(|S| = (τ − σ)/2 + 1 is exact; |S| = N/8 + O(1).)

## 3. The three identities

| # | identity | tiles |
|---|---|---|
| I1 | **AP + AP = AP**: if s_i, v_i are arithmetic progressions, so is s_i + v_i | A-triple s + v = b, C-triple s′ + b′ = v′ (runs of triples) |
| I2 | **equal differences**: A + (B + d) = (A + d) + B | quad = two pairs with the same difference; five = triple ⊕ quad sharing b; every closing quad of §5 |
| I3 | **the window**: the six exponents of an 8-window [y, y+7] ⊂ (N/2, N] (y odd) split 3 ‖ 3 | six: (y+1)+(y+2)+(y+6) = y+(y+4)+(y+5) for y ≡ 1 (mod 4); y+(y+4)+(y+7) = (y+2)+(y+3)+(y+6) for y ≡ 3 |

(A by-product of I2/I3 worth recording: above N/2, E is exactly the integers ≢ 0 mod 4, so every
window [w, w+4] with w ≡ 2 (mod 4) is the quad w + (w+4) = (w+1) + (w+3), and every 16-window
[16k+1, 16k+16] splits into three quads {2,3‖5,6}, {10,11‖13,14}, {1,15‖7,9} (+16k). The
window quad of §5.4 is exactly this 5-window quad, or its 7-window cousin.)

## 4. The families and the interval picture (PAPER)

**Parameters** (no free choice). ε = [n ≡ 1 mod 4], ι = [n ≡ 2 mod 8], m′ = m − ι;
s₀ = σ + 2ε, w₀ = 2σ + 4ε (the square takes σ and 2σ, the bottoms of S and V);
**c = (4m′ + s₀ + w₀ − N − 3)/2** (an integer: s₀ + w₀ − N − 3 is even), **a = m′ − c**.
The formula for c is the statement *"the A-run ends exactly at N − 1"* (b₀ = N − 1 below).

| family | elements | how many |
|---|---|---|
| C-triples (I1) | s′_j = s₀ + 2j, v′_j = 2τ − 4(c−1−j), b′_j = v′_j − s′_j | j < c |
| A-triples (I1) | s_i = s₀ + 2c + 2i, v_i = w₀ + 4(a−1−i), b_i = s_i + v_i = N − 1 − 2i | i < a − F |
| fives (I1 ⊕ I2) | {s_i, v_i, x ‖ b_i − 4, x + 4}, (x, x+4) a free difference-4 pair (§5.5) | a − F ≤ i < a |
| sixes (I3) | the windows [y₀ + 8j, y₀ + 8j + 7], y₀ = 2τ − 4c − 8H + 3 − 2[T = 3] | j < H |
| square (ε) | (p²)^σ = p^(2σ); p² = the largest odd square ≤ 3N/4 | 1 |

The six *type* T ∈ {1, 3} (window start y ≡ T mod 4; both forms of I3) is fixed by the residue
table of §5. Both types put the 2H V-elements of the sixes at [2τ − 4c − 8H + 4, 2τ − 4c],
directly below the C-run's v′; the type moves the O-part of the six block by one place.

**The interval picture** (figure-ready; leading order, error O(log N); exact ends in the last
column). Densities m′ ≈ N/12, F ≈ N/60, H ≈ N/120, |S| ≈ N/8 give c ≈ a ≈ N/24, 8H ≈ N/15.

| chain | interval (× N) | feeds | exact ends |
|---|---|---|---|
| S | [1/4, 1/3] | C-run s′ | s₀ … s₀ + 2c − 2 |
| S | [1/3, 5/12] | A-run s | s₀ + 2c … s₀ + 2m′ − 2 |
| S ∪ B | [5/12, 7/12] | **free P** (crosses N/2) | s₀ + 2m′ … β − 2 |
| B | [7/12, 2/3] | C-run b′ | β = 2τ − 4c + 4 − s₀ … β + 2c − 2 |
| B | [2/3, 23/30] | **free Q1** | β + 2c … y₀ − 2 |
| B | [23/30, 5/6] | sixes | y₀ … y₀ + 8H − 2 |
| B | [5/6, 11/12] | **free Q2** | y₀ + 8H … N − 5 − 2a |
| B | [11/12, 1] | A-run b (fives at the bottom, shifted by −4) and the free domino {b_{a−F}, b_{a−F+1}} | N − 3 − 2a … N − 1 |
| V | [1/2, 2/3] | A-run v | w₀ … w₀ + 4a − 4 |
| V | [2/3, 23/30] | **free W** | w₀ + 4a … 2τ − 4c − 8H |
| V | [23/30, 5/6] | sixes | 2τ − 4c − 8H + 4 … 2τ − 4c |
| V | [5/6, 1] | C-run v′ | 2τ − 4c + 4 … 2τ |

Read as a picture: **the A-run maps S[1/3, 5/12] × V[1/2, 2/3] onto the top B[11/12, 1]**
(s ascending, v descending, b = s + v descending to the last odd number); **the C-run maps
S[1/4, 1/3] × V[5/6, 1] onto B[7/12, 2/3]** (b′ = v′ − s′); the sixes take the window block
[23/30, 5/6] of both chains; the gaps are P, Q1, Q2 (in O) and W (in V), and Q1 and W lie over the
same interval [2/3, 23/30].

Disjointness and fit are the inequalities "each listed interval is non-empty and in order":
0 ≤ c, F < a, |P|, |Q1|, |Q2|, |W| ≥ 2 (lengths below), all with margins ≥ N/40 at the densities,
so Lemma C3 gives them for N beyond a few thousand; `tiling3.py` checks them at every n.

## 5. Closing the free set by a rule (PAPER; TESTED)

**5.1 What closes.** An even run is cut into dominoes {x, x+d} (d = 2 in O, 4 in V). Two pairs
with the same difference form a quad (I2). So the free set closes as soon as (a) every run is
even and (b) the number of O-dominoes is even. Two consecutive O-dominoes {x, x+2}, {x+4, x+6}
re-cut as the difference-4 pairs {x, x+4}, {x+2, x+6}; this keeps (b).

**5.2 The lengths are explicit.** From §4 (using b₀ = N − 1):

    |P|  = τ + 2 − 2c − s₀ − m′
    |Q1| = (s₀ − 1)/2 − c − 4H − [T = 3]
    |Q2| = (N − 2τ − 6)/2 + 2c − a + [T = 3]
    |W|  = (2τ − w₀)/4 + 1 − m′ − 2H
    the domino {b_{a−F}, b_{a−F+1}}: 2.

Their parities involve H only with even coefficients, c through c mod 2 = ((4m′ + s₀ + w₀ − N − 3)/2)
mod 2, and m′ mod 2. **Key fact:** m ≡ Σ (heights) = #tiled cells = #tiled exponents (mod 2),
and #tiled exponents = |E| + ι − [z exists] − 3ε with |E| = 2|S| + ⌊n/2⌋ — a function of n mod 8
together with σ, τ, s₀, w₀ mod 8. So **every parity and every bottom residue is a function of
n mod 8.** The table (bottom residue mod 4 for O-runs, mod 8 for W; parity 0/1), for T = 1 | T = 3:

| n mod 8 | P | Q1 (T=1) | Q2 (T=1) | Q1 (T=3) | Q2 (T=3) | W |
|---|---|---|---|---|---|---|
| 0 | 3, odd | 1, even | 1, odd | 1, odd | 3, even | 6, odd |
| 1 | 3, even | 3, odd | 1, odd | 3, even | 3, even | 6, even |
| 2 | 1, odd | 1, even | 1, even | 1, odd | 3, odd | 6, odd |
| 3 | 3, even | 3, odd | 1, odd | 3, even | 3, even | 6, odd |
| 4 | 1, odd | 1, even | 1, even | 1, odd | 3, odd | 6, even |
| 5 | 1, even | 3, odd | 1, even | 3, even | 3, odd | 6, odd |
| 6 | 3, odd | 1, even | 1, odd | 1, odd | 3, even | 6, even |
| 7 | 1, even | 3, odd | 1, even | 3, even | 3, odd | 6, even |

(Before p² is removed. Verified at every n tested, and it is what `tiling3.py` asserts through
its obligations; the derivation is the mechanical evaluation of the four formulas per class.)

**5.3 The rule** (each line is one tile or one choice; "top" = largest element; even offset =
even distance from the run's bottom, counted in chain steps).

| n mod 8 | T | z (on cell 1) | other closing tiles |
|---|---|---|---|
| 0 | 3 | top of W | P-host quad into Q1 |
| 1 | 1 | top of Q2 | square p² ∈ Q1 + neighbour quad |
| 2 | 1 | — (1 is an exponent) | 1-triple {1, b ‖ b+1}, then P-host quad into Q1 above b |
| 3 | 3 | top of W | — |
| 4 | 1 | top of P | — |
| 5 | 1 | top of W | square p² ∈ Q1 + neighbour quad |
| 6 | 3 | — (1^(2^t)) | P-host quad into Q1 |
| 7 | 1 | top of Q1 | — |

The three closing gadgets, all I2 (two pairs with a common midpoint or a common length):

* **Neighbour quad of the square** (ε): p² ≡ 1 (mod 8) sits in Q1, whose bottom is ≡ 3 (mod 4),
  so p² is at an *odd* offset of the odd run Q1; remove p² (it is a base) and the quad
  (p² − 2) + (y + 4) = (p² + 2) + y with {y, y+4} the bottom V-domino of W. The pieces of Q1
  have lengths k − 1 and |Q1| − 2 − k, both even (k odd, |Q1| odd).
* **1-triple** (ι): b = the least element of Q1 with b ≡ 5 (mod 8) and b + 1 ∈ W; then b is at an
  even offset of Q1 (bottom ≡ 1 mod 4) and b + 1 at an even offset of W (bottom ≡ 6 mod 8). Q1
  splits into an even piece below b and an *odd* piece above it, whose bottom b + 2 is ≡ 3 (mod 4);
  W becomes even.
* **P-host quad** (P odd and one odd target run T whose bottom class is opposite to P's):
  u = bottom of P, y′ = top of P, y = y′ − 2d with d the least odd number such that
  w = 2y′ − 2d − u ≤ top of T; the quad is u + w = y + y′. Then u and y′ are the ends of P and
  y is at an even offset of P − {u} (so P stays a union of even runs), and w ≡ −u (mod 4) is at
  an even offset of T (the table guarantees the class), so T becomes even. Geometrically
  2y′ − u ≈ (7/6 − 5/12)N = 3N/4, inside Q1 = [2/3, 23/30]·N.

After the rule every run is even (TESTED as an obligation at every n; PAPER from the table).

**5.4 The domino parity and the window quad.** If the O-runs now hold ≡ 2 (mod 4) elements, take
the least x at an even offset of an O-run meeting W such that either x ≡ 7 (mod 8) and
{x, x+2 ‖ x−1, x+3} (the 5-window quad: x + (x+2) = (x−1) + (x+3)) or x ≡ 5 (mod 8) and
{x, x+6 ‖ x+1, x+5} (the 7-window quad) has its V-pair at offsets (even, odd) of W. Removing it
keeps every run even and fixes (b). This is the only place where an OO‖VV quad is needed, and it
is forced: in every quad of four odd numbers the number of elements ≡ 1 (mod 4) is even, a quad
o + o′ = v + v′ has exactly one, and o + v = o′ + v′ has zero or two (orchestrator's remark,
verified), so the parity of #{free x ≡ 1 mod 4} counts the OO‖VV quads modulo 2.

*Geometric obligations* (all with margins at the densities): p² ∈ (bottom, top) of Q1 —
the largest odd square ≤ 3N/4 lies in (3N/4 − 2√(3N), 3N/4] ⊂ (2N/3, 23N/30) (margin N/60 at the
top, N/12 − O(√N) at the bottom); b exists (Q1 and W both start at 2N/3 + O(log N)); the P-host
w lands in T (2y′ − u ≈ 3N/4 < top of Q1 ≈ 23N/30, and bottom of T < 3N/4 − N/60); the window
quad exists (Q1 ∩ W has length ≈ N/10). **Paper threshold:** the binding margin is N/60 against
an error O(√N + log N); the TESTED threshold of the exact rule is n = 726 (the last failure,
n = 725 ≡ 5, is "p² not inside Q1"; all other obligations hold from n = 191).

**5.5 Dominoes, fives, quads.** Every run is now even: cut into dominoes. The F fives take
difference-4 pairs: the V-dominoes of W first, then re-cut O 4-blocks from the top down
(≈ N/80 + plenty ≥ F ≈ N/60). The remaining pairs of each difference are even in number (by
5.4 and the cell count) and are paired in increasing order into quads.

## 6. Packing (layer C; PAPER)

A column of height L (column 1 included) takes the head tile of size 0, 5, 6, 3 for
L ≡ 0, 1, 2, 3 (mod 4), then quads (heights are ≥ 3; L = 5, 6 are a single five or six). The
numbers match by construction: (a − F) + c + ι = m − F triples (the 1-triple is a triple), F fives, H sixes. The quads fill
the rest exactly because cells = exponents (§1 table) and every free element is in a pair.
There is no column-1 exception and no junk.

## 7. Balance (layer L; LEAN core `Bank.lean`)

* **Coins** (`blockQuad_sizes`, LEAN): the AP quad {x, x+6 ‖ x+2, x+4} has size 0, 6, 8, 10 by
  internal order (sign by mirroring). The *bank* = the K AP quads made of two consecutive
  O-dominoes of one run.
* **Bank lemma** (`bank`, LEAN): K ≥ 2 coins reach every even t with |t| ≤ 10K.
* **Greedy lemma** (`greedy`, LEAN): items d₁ ≥ d₂ ≥ … with each ≤ B + (sum of the later ones):
  signs exist with |Σ ± dᵢ| ≤ B.
* **Parity** (PAPER): the parity of Σ D does not depend on signs or orders of even tiles; an
  A-triple ordered (s, b, v) has size v − s (odd), ordered (b, v, s) size 2s + v (even): switch
  one if needed.
* **Hypotheses** (PAPER). Every tile has a fixed order with |D| ≤ 3N (quad of pairs (A, A+δ),
  (B, B+δ): |A − B + 2δ|; triples ≤ N; every C-triple has the same size
  κ = b′ − s′ = 2τ − 4c + 4 − 2s₀ ≈ N/3 in the order (s′, v′, b′); six: |y + 11|; five ≤ 2N).
  Items ≤ 10K satisfy the greedy hypothesis trivially. A larger item comes after all c C-triples
  (κ ≤ 10K), whose sum is cκ ≥ 3N. So it suffices that **K ≥ 2, κ ≤ 10K, cκ ≥ 3N**: at the
  densities the free O-runs hold ≈ (1/12 + 1/20 + 1/24)N ≈ 0.175N elements, K ≈ N/23,
  10K ≈ 0.43N ≥ κ ≈ N/3, and cκ ≈ N²/72 ≥ 3N for N ≥ 216. (`tiling3.py` checks the
  hypothesis at every n.)

*With C's balance lemma instead* (BALANCE.md, exp/beauty-c, black box): it needs an order with
|D| < 3N/4 for every non-ladder tile. C checked this for every tile of size 3, 4, 5; the six
has y + 11 ≤ 0.733N + 11 < 3N/4 (margin ≈ N/60). But a closing quad of §5
(the P-host quad, whose pairs are N/4 apart) may not; so here the own bank + greedy (LEAN) is the simpler black
box. Column 1 no longer carries anything loose, which was C's obstruction in round 2.

**7.1 Agent R's points C1–C3 (r/C_BALANCE.md), answered for this design.**

* *Column heights each class presents to the packing rule* (L_k = ⌊log₂(N/k)⌋ + 1):

  | n mod 8 | column 1 | column p (ε) | other columns |
  |---|---|---|---|
  | 0, 3, 4, 7 | t (levels 1..t; cell 1 holds z) | — | L_k |
  | 1, 5 | t (cell 1 holds z) | L_p − 1 (levels 1..L_p − 1; cell p holds 2σ) | L_k |
  | 2 | t (cells 2..2^t; 1 is an exponent) | — | L_k |
  | 6 | t − 1 (levels 1..t−1; 2^t is the exponent of the cell 1) | — | L_k |

  All are ≥ 3 for N ≥ 16 (L_p − 1 ≥ 3 since p ≤ √N ≤ N/16). m, F, H count exactly these heights.
* *C1 (tiles outside E, fixed pieces).* Every exponent outside the tiles sits at **weight 0**:
  z, 2^t and σ on the cells 1 and p² (odd, level 0), 2σ on the cell p (level 0). So the fixed
  pieces contribute exactly 0 to Σ D; there is nothing to mirror and nothing to bound. (The
  square here is the two-cell gadget (p²)^σ = p^(2σ), both cells odd; the 3–5-cell square pieces
  of D2 do not occur.) The only tile containing the number 1 is {1, b ‖ b+1} (n ≡ 2 mod 8), with
  |D| ≤ N; my greedy hypothesis allows items up to 3N, so it needs no change.
* *C2 (ladder size).* Not used: the balance layer is the step-2 bank (`bank`, LEAN: K ≥ 2
  coins reach every even |t| ≤ 10K) after the greedy (`greedy`, LEAN), and the parity switch is
  done **before** the greedy (a reorder of one A-triple, size ≤ N), so the switched triple is an
  ordinary greedy item and the residual is ≤ 10K. No higher rungs, no 3N/2 requirement.
* *C3 (who supplies the rungs).* The coins are not reserved: in every even O-run the dominoes are
  consecutive, and two consecutive O-dominoes {x, x+2}, {x+4, x+6} *are* the AP quad
  {x, x+6 ‖ x+2, x+4}. The free-set closure (§5) pairs pairs of equal difference in increasing
  order, so inside each O-run consecutive dominoes are paired; the coins are these quads.
  K ≥ Σ_runs ⌊#dominoes/2⌋ − (re-cuts for the fives) − O(1) ≈ N/23, and
  the rest of the picture is untouched (the coins are part of the closure, not taken from it).
  Requirements (§7): K ≥ 2, κ ≤ 10K, cκ ≥ 3N. `tiling3.py` checks the
  greedy hypothesis and the bank reach for every n it builds (it raises otherwise).

## 8. Removed relative to TILING.md (round 2)

| removed | why it is gone |
|---|---|
| junk J in column 1 (singles, left-over dominoes, the exponent 1) | column 1 is an ordinary column; §5 closes the free set |
| (J) \|J\| ≤ 12 ≤ L₁ − 1 | no junk |
| (Lv) (L₁ − 1)N ≤ 4c² and the level bound (L₁ − 1)·N | no loose cell at a high level; every item ≤ 3N |
| the bridge (C-run as absorber of column-1 junk) | the C-run is only the second triple orientation (forced, F §11) |
| the hole (single b_{F−1}) | fives shift by 4: the gap is a domino |
| the exponent 1 as junk (n ≡ 2) | n ≡ 2 (8): 1 inside {1, b ‖ b+1}; n ≡ 6 (8): 1^(2^t) |
| (Bk) as a separate inequality | the greedy hypothesis, checked from the densities (§7) |
| "c = \|S\| − m − ε" and the free S-top run R1 | c is now "the A-run ends at N − 1"; S-top and B-bottom free parts merge into one run P |
| p² ≤ 5N/8 (a constant chosen for a window) | p² ≤ 3N/4: the square sits in the run Q1 over which W also lies |

Added (honest): z's rule and the residue table §5.3 (8 rows), three closing gadgets (neighbour
quad, P-host quad, window quad; all I2) and the six type T (both forms of I3).

## 9. Φ: is the design at 2N the Φ-image of the design at N?

Φ([a, b]) = [2a − d, 2b + d] doubles a run. **At the level of the interval picture, yes:** every
boundary of §4 is (density)·N + O(log N) with densities 1/4, 1/3, 5/12, 1/2, 7/12, 2/3, 23/30,
5/6, 11/12, 1, so Φ maps the picture at N onto the picture at 2N. **Exactly, no**, for a
structural reason:

* Doubling raises every column's height by one (k·2^i ↦ k·2^(i+1), plus the new cell k), so the
  head tile of a column cycles **quads → five → six → triple → quads** (L mod 4: 0 → 1 → 2 → 3).
  The counts transform as m(2N) = (#columns at N) − m(N) + #{new columns of height 3}, not as
  2m(N); F(2N) = #{L ≡ 0 at N}, H(2N) = F(N) (+ O(1)).
* Hence every interior boundary at 2N differs from Φ(boundary at N) by O(log N), and these
  discrepancies are not constant in N (they are the fluctuations of Lemma C3).
* The residue table of §5 does not commute with Φ either: n ↦ 2n sends every class to 0, 2, 4, 6
  (mod 8), so the odd classes' gadgets (square, z in O) never arise from a doubling.
* What *is* exact: the end b₀ = N − 1 and the merge of P across N/2 are scale-free rules, and
  H(2N) = F(N) + O(1) (the six block at 2N is fed by the five columns at N).

## 10. TESTED (`tiling3.py`, exact: 1..2n used once, every prime exponent balanced)

`tiling3.py` (v3.1, no search) checks each obligation of §4–§7 and fails loudly; nothing is
re-tried.

* every n in [3, 3000]: failures exactly at n ≤ 725 (data/tiling3_3_3000.txt): 50 × "p² not at an
  odd offset inside Q1" (n ≡ 1, 5, last 725), 30 × "a > F", 19 × "P-host lands" (last 190), and
  small-n items (heights, K ≥ 2, families overlapping, window quad); none above 725;
* every n in [3001, 20000]: 0 failures, all residues mod 8 (data/tiling3_3001_20000.txt, last line
  "range 3001..20000 step 1: failures 0").

v3.0 (`tiling3_search.py`, with the search menu of §11): every n in [262, 20000], 0 failures
(data/tiling3search_*.txt); in [3001, 20000] the base design closed every n (no variant used).

## 11. History: v3.0, the 21 failures, and why they are gone

v3.0 (commit bb02613) closed the free set by a small search (z choices, pairings of odd runs,
sum/difference repairs, one swap) and fell back on variants (other p², other v). The owner's
reviewer reproduced 21 failures in that snapshot's sweep (n = 7541 … 9013, all n ≡ 5 mod 8).
Diagnosis (n = 8197, 8501): in v3.0's layout the free run R1 = S-top had length c =
|S| − m − ε, odd for these n; R1 lies alone in (5N/12, N/2], its sums with every other odd run
miss every host window and its differences exceed every span, so no repair existed and every
square variant failed. **All 21 were cured by the h-shift** (commit f4000d1: C-run b′ shifted by
h ∈ {0,1} making c even, hence R1 even), not by the search: the v3.0 re-sweep of [3001, 20000]
used the base design at every n. The square rule p² ≤ N/2 (reported to cure them as well) presumably
works because p² then lies in R1 and absorbs its odd element (checked for n = 8197, 8501 only). v3.1 removes the cause altogether: P is
one run across N/2, its parity is known from the table, and every perturbation has a fixed place.

## 12. Accounting: every exceptional rule, and the gaps

| rule | why it exists | forced? |
|---|---|---|
| cell 1 carries z (n ≢ 2 mod 4) | cells − exponents = 0 (n ≡ 0, 3), and n ≡ 1 after the square | count (F T5 for the parity of z) |
| square (p²)^σ = p^(2σ) (n ≡ 1 mod 4) | one base short | forced (F T2/R3); the place p² ∈ Q1 is chosen |
| 1 is an exponent (n ≡ 2 mod 8) / 1^(2^t) (n ≡ 6 mod 8) | one base too many | forced (F A2 for the split by n mod 8) |
| six type T | toggles Q1/Q2 parity | a choice by table |
| z's run, P-host quad, neighbour quad, 1-triple position | make all runs even | the table; the parities are forced by n mod 8 |
| window quad | domino parity (#x ≡ 1 mod 4 invariant) | forced when the O count is ≡ 2 mod 4 |
| parity switch (one A-triple reordered) | Σ D mod 2 | forced for about half of all n |
| fives shifted by −4 | fives at the bottom of the A-b block | the domino they leave is harmless |

**Gaps (honest).** (G1) The table of §5.2 is stated with its formulas but its eight rows are not
written out symbol by symbol here; it is the mechanical part. (G2) The geometric obligations of
§5.4 are argued at density level; an explicit N₀ (like round 2's `ineq.py` corner check) is not
yet computed for the v3.1 inequalities. (G3) The frame lemma and Lemma C3 are cited/argued as in
round 2. (G4) The worked small example is the output of `tiling3.py -v` (no hand example yet).

**Status after owner's adjustment 3 (2026-12-20).** v3.1 is the *fallback*; the primary
construction is CL's slide design, proved completely in `PROOF.md` (n ≥ 4096, blueprint for
Lean). Superseded by PROOF.md: (G1) — the parity table is replaced by CL's Theorem 4 (PROOF.md
Theorem 5.1), proved symbol by symbol; (G2) — explicit N₀ with integer inequalities and margins
(PROOF.md §4, `bounds.py`); (G3) — Lemma C3 is now LEAN (LC `Slide/Count.lean`) and the frame is
LEAN (LN). (G4) stays open for both designs (a hand-worked small example). If v3.1 were revived,
(G1) and (G2) would have to be redone for its own layout (the residue table §5.2, the P-host quad
reach, p² ≤ 3N/4 in Q1), and its P-host quad would need its own |D| bound (pairs N/4 apart,
|D| ≤ N + 8 still holds for any quad, so only the reach is genuinely open).
