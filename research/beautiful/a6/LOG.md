# A6 LOG — Agent A (adjustment 6): conservation-preserving construction

Branch `exp/adj6-a-conserve`. Status words: LEAN / CAND / TESTED. Times UTC, 2026-12-20.

## 04:37–05:00 Reading + first paper round (all CAND until tested)

Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, N's ONE_PAGE / PATH_FREE_SIXES, OBSTRUCTIONS, DISCOVERIES.

Ideas found on paper, in the order they appeared:

1. **A block of triples is a triple of blocks.** Three runs X, Y (odd) and W (track V) of the same
   length k whose *centres* are zero-sum (c(X) + c(Y) = c(W), or c(X) + c(W) = c(Y)) split into k
   triples. k = 2: an "aligned six" = two triples; k = 4: three coins = 4 triples = 2 sixes =
   3 quads = (5, 4, 3). So 6 → 3 + 3, 6 + 4 → 5 + 5 (swap the two v's of adjacent triples and pay
   the misalignment ±2 with two dominoes) are coverage-preserving local exchanges.
   But: "every gap is even" is exactly "all blocks are aligned to one domino grid" — this
   rephrases gap management, it does not remove it.

2. **Antipodal pairing (the main lead).** Let O' = the odd exponents to be tiled, an even number
   2P of consecutive odd numbers o_0 < … < o_{2P−1}. Pair them from the outside in:
   {o_i, o_{2P−1−i}}. All pairs have the same sum C; the differences are 4P−2, 4P−6, …, 6, 2:
   **every number ≡ 2 (mod 4) up to the maximum, exactly once**. Track V consists of numbers
   ≡ 2 (mod 4). So every v ∈ V with v ≤ D0 := o_{2P−1} − o_0 meets exactly one antipodal pair
   with difference v: a triple {x, v ‖ C − x}. And *any two* other pairs form a quad (equal sums).
   The odd track never has to be cut into runs: no gaps, no gap parities on O.
   The phase condition "the differences are ≡ 2 mod 4" is the same as "|O'| is even", which is the
   forced parity law (every tile has an even number of odd exponents).

3. **Flip-and-double.** V = 2·S. In any tile, an element y ∈ S may be moved to the other side
   while 2y is added on its old side: (+y) → (−y, +2y). The signed sum is unchanged and the size
   grows by one. So quad → five → six by spending the "tokens" 2y of its small elements.
   Five = {x, x̄, y ‖ ȳ, 2y}; six = {2x, x̄, y ‖ x, ȳ, 2y}; coin + one flip = five.

4. Parity: with tiles triple (1 pair + 1 V), Q (2 pairs), X = free six (2 adjacent pairs +
   V-domino) and flips, the cell count gives |O'| − 2a' + |V left| ≡ 0 (mod 4) automatically;
   so the only possible defect is "one pair and one V-domino left over" (one bit).

Next: exact computation of the counts (a vs number of 3-columns, parity classes), then a builder
with exact verification.
