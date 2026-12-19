# Agent A — the tile-propagation theorem (hand proofs)

Labels: PAPER = complete hand proof below; TESTED = computation (range and script stated).

## 0. The tile model

N even, t = ⌊log2 N⌋, bits N = Σ b_j 2^j. Every odd k ≤ N heads a column k, 2k, 4k, … of height
L(k) = ⌊log2(N/k)⌋ + 1. Columns of height 1, 2 are exponent cells, of height ≥ 3 base cells,
k = 1 is column 1 (height t + 1). An *atom* is a zero-sum signed group of exponents; it is placed
on consecutive cells of one base column; its 2-adic contribution does not depend on where it sits
(translation invariance), and in a column k ≥ 3 it contributes k^0 = 1. So atoms can be moved
between columns freely without touching the arithmetic. A *packing* of N assigns to each base
column k ≥ 3 a multiset of atoms of sizes 3, 4, 5 of total size L(k). Column 1 is not packed.
Doubling (Split.lean `group_split`, LEAN): every atom has two children of the same size, so a
packing of N yields the *doubled* packing: two copies of every column content.

Count vectors: H(N)[L] = number of odd k ≤ N of height L.

## 1. Height law (PAPER; TESTED for all even N ≤ 65536 by `heights.py`)

**Lemma H.** H(2N) = 2H(N) + Σ_{j : b_j = 1} (e_j − 2e_{j+1} + e_{j+2}), and
H(N + 2) = H(N) + e_1 + e_{v+1} − e_v with v = v2(N + 2). In particular H(2N + 2) = H(2N) + e_2:
the odd transition n → 2n + 1 changes no base column.

*Proof.* c_{≥L}(N) := #{odd k ≤ N/2^{L−1}} = ⌊N/2^L + 1/2⌋. Write y = N/2^L; the binary digits
of y just after the point are b_{L−1}, b_{L−2}. Then ⌊y + 1/2⌋ = ⌊y⌋ + b_{L−1} and
⌊2y + 1/2⌋ = 2⌊y⌋ + b_{L−1} + b_{L−2}, so c_{≥L}(2N) − 2c_{≥L}(N) = b_{L−2} − b_{L−1}; taking
differences in L gives the doubling formula. For N → N + 2: the column of k gains a cell iff
some k·2^i ∈ (N, N + 2], i.e. k·2^i = N + 2 (i = v, k = odd(N + 2)) or k = N + 1 (new column of
height 1). ∎

One rule for every set bit j: *two columns of height j+1 become one of height j and one of
height j+2.* Bits 0–2 act on exponent cells (the exponent/base boundary), bits 3..t−1 on base
columns, bit t on the two copies of column 1 (they become column 1 of 2N, height t+2, and one new
base column of height t).

Fact (PAPER): if b_j = 1 and 1 ≤ j < t then N has a column of height j+1 (C_{j+1}(N) =
⌈M/2⌉ + 1 − (M mod 2) ≥ 1 with M = ⌊N/2^{j+1}⌋ ≥ 1). The top heights are
C_t = b_{t−1}, C_{t−1} = 1 + b_{t−2}, C_{t−2} = 2 + b_{t−1} + b_{t−3} ≥ 2.
The top bits b_{t−1}, b_{t−2} never change along N → 2N, 2N + 2 (bits are appended at the bottom).

## 2. Local moves

A column is **good** if it contains atoms of two consecutive sizes (3,4 or 4,5).

**Lemma 1 (copy swap).** If A is good, the two copies of A become columns of heights |A| − 1 and
|A| + 1 by exchanging an atom a+1 of one copy with an atom a of the other. No other column and no
arithmetic is touched. ∎

**Lemma 2 (switches).** A column of height 8 is {4,4} or {3,5}; of height 9 is {4,5} or {3,3,3}.
Flipping an 8-switch moves the vector u = (+1,−2,+1) (counts of 3,4,5 released) in or out of the
free pool; a 9-switch moves w = (+3,−1,−1). u and w generate the whole lattice of size-preserving
inventory changes {(x,y,z) ∈ Z³ : 3x + 4y + 5z = 0}. *Proof:* (x,y,z) ↦ (y,z) maps that lattice
onto {y ≡ z mod 3} (index 3 in Z²); u ↦ (−2,1), w ↦ (−1,−1), determinant 3. ∎

**Lemma 3 (the rigid heights).** Columns of height 3, 4, 5, 6, 7 are forced: {3}, {4}, {5},
{3,3}, {3,4}. Their digit corrections:
* h=4: {4},{4} → {3},{5}: needs u; realized by one 8-flip {3,5} → {4,4};
* h=5: {5},{5} → {4},{3,3}: needs w − u; one 8-flip {4,4} → {3,5} and one 9-flip {3,3,3} → {4,5};
* h=6: {3,3},{3,3} → {5},{3,4}: needs −w; one 9-flip {4,5} → {3,3,3};
* h=7: {3,4},{3,4} → {3,3},{4,4}: direct (Lemma 1);
* h=8: {4,4} + {3,5} → {3,4} + {4,5}: direct (two different switch columns);
* h=9: {4,5},{4,5} → {4,4},{5,5}: direct.
Corrections at h = 4, 5, 6 cannot be done inside the two copies (they contain no atom of the
needed size), so each needs outside material; the three needs u, w − u, −w **sum to zero**: one
binary digit climbing through heights 4, 5, 6 borrows and returns the same odd atoms. ∎

## 3. Theorem A (tile propagation) — PAPER

**Interfaces (what the arithmetic must supply).**
(S) atoms double (LEAN: `group_split`); moved atoms keep their contribution (translation invariance).
(F) Fresh column: the children of column 1 provide, besides column 1 of 2N, atoms of total size t
    forming a column F that is *rainbow* (contains 3, 4 and 5). In the model: x = (−t) mod 4
    three-atoms (copies of "seed" atoms kept in column 1) and 4-atoms (two same-type sibling pairs,
    H2), after which one 8-flip {3,5} → {4,4} exchanges two 4s of F for a 3 and a 5; F is rainbow
    as soon as t − 3x ≥ 12, e.g. for every t ≥ 21 (for 15 ≤ t ≤ 20 column 1 must deliver some
    other rainbow composition, e.g. with a pilot 5-atom).
(Bd) Boundary: bit 1 of N delivers one new {3} column; bit 2 turns two {3} columns into one {4}
    column (these change the number of base cells; they belong to the exponent/base boundary).

**Invariant Inv(N).** (B) at least 3 columns 8:{3,5}, 2 columns 8:{4,4}, 3 columns 9:{4,5}, 1
column 9:{3,3,3}. (M) for every 10 ≤ h ≤ t − 2 at least two good columns of height h.
(T) the columns of heights t − 1, t are good, and each is *robust* except possibly the older
column of height t − 1; robust means good and (≥ 2 threes, or a 3 and a 5, or a 5 and ≥ 2 fours).
(Rainbow ⇒ robust.)

**Theorem A.** If t ≥ 15 (heights 4..9 lie below t − 2, and rainbow columns of heights t, t+1
exist: a rainbow height must be 12 or ≥ 15), Inv(N), (F) and (Bd) hold, then
the doubled packing can be rearranged, using only copy swaps, the feed move below and at most five
switch flips, into a packing of 2N (equivalently of 2N + 2) satisfying Inv(2N).

*The moves.* Body bits j ≤ t − 3 (heights h = j + 1 ≤ t − 2): Lemma 3 for h ≤ 9, Lemma 1 on a good
column for 10 ≤ h ≤ t − 2 (exists by (M)). Top (bits t − 2, t − 1, t), with A the column of
height t (present iff b_{t−1} = 1) and B the columns of height t − 1:
* **Feed** (b_{t−1} = 1): one copy A1 of A gives a 4 to F and takes a 3 (A is good so contains
  a 4; F contains a 3): A1 has height t − 1 (goes to the body), F' = F − 3 + 4 has height t + 1,
  the other copy A2 = A stays at height t. If b_{t−1} = 0, F is placed at height t.
* **B-swap** (b_{t−2} = 1): Lemma 1 on the *youngest* B (the one most recently fresh), choosing
  a ∈ {3,4} so that the upgraded copy Bup (height t) is good — possible because that B is robust:
  ≥2 threes or a 3 and a 5 → a = 3; a 5 and ≥ 2 fours → a = 4. Bdown (height t − 2) goes to the
  body. The other B (if b_{t−2} = 1) or the single B (if b_{t−2} = 0): both copies go to the body
  at height t − 1.

*Proof of Inv(2N).* Heights: every set bit got exactly its move (Lemma H). (B): per generation
the outflows are ≤ 3 ({3,5}: h=4, h=8, the flip of (F)), ≤ 2 ({4,4}: h=5, h=8), ≤ 3 ({4,5}: h=6,
two at h=9), ≤ 1 ({3,3,3}: h=5); a count c ≥ c_min becomes ≥ 2c − out ≥ c_min. (M) at 2N: a body
height h ≤ t − 2 loses at most the two columns of its own digit, so keeps ≥ 2·2 − 2 = 2 good
columns; the new middle height t − 1 receives the two copies of a good top column (the unchosen
B). (T) at 2N: the top columns of 2N are F' (b_{t−1} = 1; F' ⊇ {4,5} with ≥ 2 fours, robust) or F
(rainbow), A2 = A (robust by (T): it was the fresh F' of the previous generation), and Bup (good).
Bup is the older column of its height, and at the next generation the younger one (A2 or the new
F) is the one chosen for a B-swap, so Bup only has to be good. ∎

**Cost.** Per generation at most five switch flips, independently of N; everything else is a
copy swap or the feed. The bank (B) is a constant number of columns, which doubling replenishes.

## 4. Negative results (NEG; assumptions stated)

N-A1 (pair-local moves cannot sustain the top). *Assumption:* the column of height t + 1 of 2N is
always a copy of the column of height t of N with one atom changed by ±1 (copy swaps, possibly
with switch flips elsewhere). If b_{t−1} = 1 this column must grow by one each generation while
its number m of atoms never changes; height ≤ 5m, so the process stops after ≤ 5m − h generations.
Minimal observed case (`chain.py` without feeding): N0 = 1536 = 3·2^9, the unique tallest column
becomes {5,5,5} at height 15 after five generations. The cure is Theorem A's feed: the climbing
role passes every generation to the fresh column from column 1.

N-A2 (odd atoms are conserved). *Assumption:* new atoms at 2N are only (i) children of atoms of N
or (ii) unions of complete sibling pairs (dominoes {2x − d, 2x + d}) of column-1 singles. A sibling
pair used with opposite signs contributes ±2 (x odd) or ±4 (x ≡ 2 mod 4), so type (ii) atoms have
even size (4 = two equal-type pairs, 6 = two odd + one even pair). Hence the numbers of 3-atoms and
5-atoms exactly double, and when t is odd the fresh column F needs an odd atom that column 1 must
already hold (a "pilot" atom whose two copies are split between F and column 1).

N-A3 (no canonical packing). If every column of height h were packed by a fixed multiset c(h),
the odd-atom counts would force c₃, c₅ to have zero second difference at every height a digit can
hit, but c₃(3) − 2c₃(4) + c₃(5) = 1. So packings must carry state (history); Theorem A carries it
in the bank (B) and the top lineage (T).

Alphabet. {3,4,5} is forced (heights 3, 4, 5 force themselves; {3,4} cannot pack height 5).
Allowing 6-atoms (from two odd + one even sibling pair of column 1) relaxes only the parity
problem of (F) (t even needs no odd seed); it does not help the body.
