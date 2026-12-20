# K6 INITIAL — the coin grid: state after the first pass (Agent K, 2026-12-20 ≈ 05:45 UTC)

Written before reading any other adjustment-6 agent's work (independent findings).

Status words: **LEAN** (kernel-checked, axioms ⊆ {propext, Classical.choice, Quot.sound}),
**CAND** (paper argument), **TESTED** (computation with an evidence record). Nothing below is an
end-to-end Lean proof; the frame it plugs into (`solution_of_columns`, LN) is LEAN.

## 0. Result in five lines

1. The lead's identities hold and are **LEAN** (`k6/lean/Foursome.lean`): the foursome principle
   (a zero-sum block moved along slopes of signed sum 0 stays a tile, and four consecutive members
   cancel with + − − +), the three coin identities, and the pair forms (triples and sixes cancel
   already in pairs).
2. The open part of the lead (counts mod 4, ragged tops, class pieces) has **one uniform answer
   for all sixteen classes n mod 16**, with no search: a loose exponent by a parity rule, d ≤ 3
   "trims" (q²)^e = q^(2e) at the bottoms of both ladders, at most one "bottom six" of torque 0,
   two head trades, and one piece 4² for n ≡ 2 (mod 4). **TESTED**: exact solutions for every
   n ∈ [1442, 9000] and for 3516 of the 4093 values n ≤ 4095; smallest n = 112.
3. What disappears against Free Sixes: the second triple family and the split a / c, all leftover
   management (runs, parities h / t, dominoes, re-cuts, window quad, hole pair), the greedy
   balance, the bank as a capacity statement and the parity switch, the 1-triple and 1^(2^t).
4. What appears: trims (a use of the square identity with multiplicity |O| mod 4), the bottom
   six, two head trades, one alignment bit (Δ mod 16), and a two-coin payment of the constant 4
   in the class n ≡ 2 (mod 4). The room is tighter (smallest margin ≈ N/120 instead of N/40), so
   the threshold of the rules is higher (1442 tested; baseline 438).
5. Honest verdict so far: **a real simplification of balance and leftovers, paid by a seam of
   residue rules of about the same number as the exceptions it removes** (tally in
   `CANDIDATE_COINS.md`, in preparation). Not a relabelling: balance and closure become
   identities (LEAN, ≈ 20 lines) instead of algorithms with capacity hypotheses.

## 1. Task 1 — the identities (LEAN)

`k6/lean/Foursome.lean`, checked alone in the built audit tree (`lake env lean`), output in
`k6/lean/Foursome.check.txt`, no sorry, 18 `#print axioms` lines, all ⊆ the three standard axioms.

| statement | content |
|---|---|
| `foursome` | b zero-sum, slopes c with signed sum 0 ⟹ every `lin b c i` is a tile and D₀ − D₁ − D₂ + D₃ = 0 |
| `foursome_at` | the same for members i, i+d, i+2d, i+3d |
| `pair_const` | if the slopes have torque 0, D is constant: two members cancel with + − |
| `tri_ssum`, `tri_D`, `tri_pair`, `tri_four` | x + y = w, order (x, w, y): D = y − x; a slide cancels in pairs |
| `five_ssum`, `five_D`, `five_four`, `five_lin` | a + b + c = d + w (2 + 2 + 2 = 2 + 4): four fives cancel with + − − + |
| `six_ssum`, `six_D`, `six_pair`, `six_four` | V-domino against two O-dominoes; one V-coin + two O-coins = a pair that cancels |
| `coin0_D` | the coin in the order of torque 0 |
| `six0_ssum`, `six0_D` | **bottom six**: the coin {x, …, x+6} with 2x, 2x+4 is a six of torque 0 |
| `trim_valid` | (q²)^e = q^(2e) is a valid piece of excess 0 (`Piece.square`) for every q |
| `fourSq_valid`, `purse` | 4² is a piece of excess 4; two coins in the orders 6 and −10 pay it |
| `mid_pair`, `five_tilt` | two further exact molecules (not used by the builder) |

Frame requirements on a tile, checked against `LN/TileFrame.lean`, `LN/Columns.lean`: a block is
any list of signed exponents on consecutive cells of one column with `ssum = 0`; its torque is
`wsum 0`; `solution_of_columns` needs per column a list of blocks that fits, the multiset identity
`hnum`, `ssum = 0` for each block, valid pieces, and `Σ wsum 0 + Σ excess = 0` exactly. No parity
of positions, no order constraint. So a foursome is "torque-free" in exactly the frame's sense.
The greedy/bank hypotheses (`hg`, `hK`, `hpar`, `IsAPQuad`) of `solution_of_inventory` are **not
needed**: the coin grid proves `hbal` directly.

Extra facts found on the way (all exact, by `k6/scripts/molecule.py`, a design-time search that is
exact in the anchor τ, and confirmed in Lean where listed):
* a five has **no** order of constant torque along any slopes (±2, ±4): fives need fours;
* a six has a constant-torque order when the V-domino goes up by 8 and the O-dominoes go down
  by 4 (`six_pair`): sixes need only pairs; triples of one slide need only pairs;
* a single six has torque 0 exactly when its V-domino is the doubles of two neighbours of its coin
  at the right place (`six0`); a single five never has torque 0, but five + one tilted coin does
  (`five_tilt`).

## 2. Task 2 — the complete construction (CAND; TESTED)

Positions: O = {σ + 2i}, V = {2σ + 4u} (V = 2S). All runs below are runs of consecutive members.

**Seam (the same lines for every n).**
* n ≡ 1 (4): p = the largest odd number with p² ≤ 0.9·N; p² leaves O and becomes a base
  (the baseline's square, but placed in a free zone, no hole pair).
  n ≡ 2 (4): the number 2 becomes the exponent of the cell 4 (4² = 2⁴: excess 4).
* **Loose exponent** z = the top of V on the cell 1, iff |O| − |S| is odd (that is, iff n ≢ 0 mod 4).
  For n ≡ 0 (4) the cell 1 is an ordinary cell of column 1.
* **Trims**: d = |O| mod 4 (after the lines above; d ≥ 1 for n ≡ 1 mod 4, so 4 instead of 0).
  For i < d: (qᵢ²)^(σ+2i) = qᵢ^(2σ+4i), q = 3, 5, 7 (first q = p for n ≡ 1 mod 4). Both ladders
  lose their d lowest members; the cells q, q² are the bottoms of their columns.
* **Bottom six**: if now |V| ≡ 2 (mod 4): the lowest O-coin {x, …, x+6} with 2x, 2x+4, torque 0.
  (|V| is even here in every class.)

**Trades** (heads of columns): b = (−F₀) mod 4 columns of usable height ≡ 0 (4), ≥ 8, take
3 + 5 instead of 4 + 4; a = (H₀ − [bottom six]) mod 2 columns of height ≡ 2 (4) take 3 + 3 instead
of 6. Then F ≡ 0 (4), H ≡ 0 (2) and T ≡ 0 (4) follows from the count
(T − F − 2H ≡ |O_t| + |V_t| mod 4).

**Families** (a₀, b₀ = lowest free members of O, V; b₀ − 2a₀ ∈ {0, −8}):
* triples xᵢ + yᵢ = wᵢ, xᵢ = a₀ + 2i, yᵢ = xᵢ + Δ, wᵢ = 2a₀ + Δ + 4i, i < T, where Δ is the least
  number ≥ 2T with Δ ≡ b₀ − 2a₀ (mod 16) (so Δ ∈ {2T, 2T + 8}); order (x, w, y), D = Δ for all;
  signs + − + − …
* fives aᵢ + bᵢ + cᵢ = dᵢ + wᵢ, i < F: with E = a₀ + Δ + 2T (first O above the triples) and
  ω = 2a₀ + Δ + 4T (first V above the triples): a = E + 2i, b = E + 2F + 2i, c = E + 4F + 2i,
  w = ω + 4i, d = a + b + c − w (a run that starts Δ above the end of the c-run);
  signs + − − + + − − + …
* sixes in pairs: the j-th free V-coin from the bottom {w, …, w+12} with the two top free
  O-coins X, Y: six(w, X+4, Y+4), six(w+8, X, Y); signs + −.
* everything else: every maximal free run has length ≡ 0 (4) and is cut into coins, each in its
  order of torque 0 (for n ≡ 2 mod 4: two coins in the orders 6 and −10).

**Why it closes (CAND).** All runs have lengths ≡ 0 (4) (T, F ≡ 0 mod 4; the sixes take whole
coins), they start at distances ≡ 0 (mod 4 positions) from the bottoms by the choice of Δ, and the
pieces remove d members from both bottoms, p² (whose position is ≡ |O| − 1 mod 4 from the bottom
because p² ≡ 1 mod 8: the part above it is a multiple of 4 in every class), and the top of V.
Torque: `tri_pair`, `five_four`, `six_pair`, `six0_D`, `coin0_D`, `purse`.

**Evidence record (TESTED).** Implementation `k6/scripts/coins.py` at commit 792f4a6 + the
robustness fix of the commit that adds this file (no search, no fallback: a violated obligation
raises `Fail`); range n = 3 … 9000; verification: Agent N's `verify` (1..2n each once;
prime-by-prime equality of the two products), plus big-integer products for n ≤ 400 in single
runs; failures: 577, all ≤ 1441, by reason: trades (too few columns of height ≥ 8, last 956),
fives (V-room, last 1066), trims (small columns; and p = 49 colliding with 7² for 7 values
1345 … 1441, class 1), columns with < 3 usable cells (≤ 193), single small cases; output
`k6/data/sweep_3_9000.txt`, completion line "completed". Smallest n with a solution by the rules:
112 (= 16·7: no piece at all); 3516 of 4093 values n ≤ 4095.

## 3. Residue analysis: what forces what (CAND, elementary; consistent with the sweep)

Let O_t, V_t be the tiled members of the ladders, T, F, H the numbers of triples, fives, sixes,
all quads being coins of one ladder.
* (R1) |O_t| ≡ 2T (mod 4), |V_t| ≡ T + F + 2H (mod 4) (a triple takes 2 + 1, a five 4 + 1, a six
  4 + 2 members).
* (R2) Local cancellation needs T even (pairs), F ≡ 0 (4) (a five has no constant-torque order),
  H even or one six at a zero-torque position.
* (R3) The U-run of the triples starts (2a₀ + Δ − b₀)/4 members above the bottom of V; both gaps
  (in O between the two runs, in V below the U-run) are multiples of 4 only if
  T ≡ 2·(offset of the two bottoms) (mod 4). With equal offsets: T ≡ 0 (4). A single V-member
  removed at the bottom makes the offset odd; with (R1), (R2) that is contradictory.
  **So a single V can only leave at the top, and only the loose exponent can do that**
  (everything near the top of S is inside the triple runs, because 2T > |S|).
* (R4) (|O|, |S|) ≡ (−g, g), (1−g, g+1), (1−g, g), (2−g, g+1) (mod 4) for n = 4j + r,
  r = 0, 1, 2, 3, g = j mod 4: all sixteen pairs occur, one per class n mod 16.
* (R5) T₀, F₀, H₀ mod 4 are not periodic in n (they count columns by height): hence trades, not
  a class table.

Consequences: the generators (1, 1) = trim, (0, 1) = loose top of V, (4, 2) = bottom six reach
every class; the loose exponent is forced whenever |O| − |S| is odd; therefore in the class
n ≡ 2 (mod 4) the cell 1 cannot hold 2^t (the baseline's 1^(2^t)) and 1 cannot be an exponent
(no cell 1): the base that changes role is 2, and 4² is not balanced. **This is the one place
where exactness is lost: a constant excess 4, paid by two coins.**

## 4. Negative results and obstacles (precise)

* N1. Sixes cannot all be made of two triples: T + 2H = N/15 + N/60 = N/12 = 2|S|/3 in the
  limit, exactly the capacity of one slide (A, B, U: 3T/2 ≤ |S|). Error terms O(log N) of both
  signs. The free six stays.
* N2. V-room: the slide leaves two free parts of V, [0, Δ/4) below (≈ T/2 = N/30) and ≈ N/40
  above; fives must be above (their d-run would leave O otherwise), sixes below. Margins N/120
  (fives) and N/60 (sixes); no assignment has smallest margin > N/80. The baseline's margins are
  ≥ N/40. Threshold of the rules: 1442 tested (1067 without the p = 49 collision).
* N3. Trades need three columns of usable height ≡ 0 (4), ≥ 8: N ≳ 1900.
* N4. Class n ≡ 2 (mod 4): no exact gadget found (searched: 1-triple against tilted coins,
  2-triple {2, o ‖ o+2} against tilted coins, 1 or 2 on cells of column 1 with three ladder
  members at tops and bottoms). The excess 4 of 4² is the smallest inexact piece found.
* N5. The fold type with whole coins (a_i + v_{3−i} = b_{3−i}) ties the V-grid to σ mod 4; not used.
* N6. Column 1 as a place for arbitrary leftovers (an exponent e on the cell 2^j costs only the
  torque j·e, no zero sum) was considered and set aside in this pass: the torques are of order N
  and the coin grid has no large bank; only zero-torque uses were kept (4^e = 2^(2e) is the trim
  with q = 2).

## 5. Next

`CANDIDATE_COINS.md` (comparison list, tally by N's method, discovery story, worked example
n = 112 or the smallest n with all devices, Lean plan); try to remove the p = 49 collision and to
lower the threshold; look once more for an exact piece in the class n ≡ 2 (mod 4).
