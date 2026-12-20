# A6 INITIAL — Agent A, conservation-preserving construction (first report)

> Snapshot of ≈ 05:17 UTC. Superseded by `CANDIDATE_ANTIPODE.md`, `PROOF_SKETCH.md` and
> `data/EVIDENCE.md` (sweep to 20000 complete; release rule replaced by a parity law; sevens variant).

2026-12-20, ≈ 05:20 UTC. Branch `exp/adj6-a-conserve`. Independent work: nothing of b6, c6, d6, k6,
orch, ds or PAIRED_FIVES was read. Status words: LEAN / CAND / TESTED.

## 1. The question and the answer in one paragraph

*Can we begin with a complete, easily understood partition of the exponents and reach the required
configuration by local exchanges that conserve coverage, distinctness and zero sums?*

Yes, in the following sense (CAND + TESTED, nothing in Lean yet). The complete partition is:
**pair the odd exponents from the outside in** (smallest with largest, and so on: *antipodes*).
All pairs have the same sum C, so *any two pairs are a quad*: the odd track is tiled by quads
before anything is designed, and it never has to be cut into runs. Two local moves turn quads
into the other tiles:

* **Diagonal.** The differences of the antipodal pairs are 4P−2, …, 10, 6, 2: every number
  ≡ 2 (mod 4) up to the largest, each exactly once. The even exponents are numbers ≡ 2 (mod 4).
  So an even exponent v ≤ D0 is the difference of exactly one pair {x, x̄}, and
  x + v = x̄ is a **triple**. About N/16 triples, as many as there are columns of height 3
  (up to −2 … +1 by n mod 8).
* **Flip-and-double.** V = 2·S: every small odd exponent x (x ≤ N/2) has its double 2x in stock.
  In any tile, x may change sides if 2x is added on its old side: (+x) → (−x, +2x). The sum is
  conserved, the size grows by 1. In terms of pieces: a pair {x, x̄} has sum C, and so has the
  *loaded pair* {2x, x̄ ‖ x}. **Two pieces of sum C on opposite sides are a tile**:
  pair − pair = quad, loaded − pair = **five**, loaded − loaded = **six**.

What is left of leftover management: one parity bit on the odd side (the number of pairs outside
triples must be even; if not, the outermost diagonal triple is left open) and nothing on the even
side (the unused doubles are one run whose length is automatically ≡ 0 mod 4, by the cell count).
Missing triples (columns of height 7, and the −2 … +1 above) are *minimal triples*
{r−2, r+2 ‖ 2r} with an "echo" quad; this is the least natural part (§4).

## 2. Evidence (TESTED)

`scripts/antipode.py` builds the solution by rules only (no search, no fallback; a violated
obligation raises `Fail`) and checks it against the original statement with Agent N's exact
verifier (`scripts/build_n.py`, `verify`: permutation of 1..2n, prime-by-prime equality;
single runs also as Python big integers).

Evidence record (first sweep; the final record will be in `data/` with the candidate file):
implementation `scripts/antipode.py` at the commit of this file; range 3 ≤ n ≤ 3000 complete
(extension to 20000 running); search/fallback: none; verification: `verify` (exact);
result: **every n with 622 ≤ n ≤ 3000 passes; below 622 there are 187 failures** (classes
0, 4, 7: last failure ≤ 127; classes 2, 3, 6: ≤ 190; square classes 1, 5: ≤ 621), smallest
passing n = 128. Failures are all "no room" at small n (not enough small elements with a free
double; the square outside the flip zone). The baseline Free Sixes: 104 failures, last 437,
smallest passing n = 39 — so the *range* is not better; the gain claimed is conceptual (§3).

## 3. What this removes, compared with Free Sixes (preliminary; full comparison in CANDIDATE file)

Removed: the two triple families with their split a/c and the bit h; the interval layout of
track O (14 blocks) and its four gap parities; fives from stretched fold triples and the pairs
of difference 4 they need; the re-cut; the window quad and its two forms; the hole pair and its
two cases; the 16-class count behind "the pairs come out even".

Kept: the frame (columns, torque, stack, balance by greedy + bank + parity switch), the count
gadgets by n mod 8 (square, 1-triple, 1^(2^t), loose exponent; the loose rule becomes "the top
odd exponent leaves if the odd track is odd"), the column counts F, H with O(log N) errors,
certificates below a threshold.

Introduced: antipodal pair / piece of sum C; the diagonal; flip-and-double; the minimal triple
with its echo quad (a mixed quad: two odd numbers 4 apart against a V-domino); one release bit.

## 4. Precise weak points / open obligations

1. **Triples beyond the diagonal.** The diagonal gives a ≈ N/16 triples; needed are
   c3 + T7 (heights 3 and ≡ 3 mod 4), so about N/240 + O(1) more. They are made as a chain of
   minimal triples {r−2, r+2 ‖ 2r}; each breaks two antipodal pairs and its two widows
   (4 apart) are paid by a V-domino. This is a second triple source (not a consequence of the
   two moves) and costs 3 doubles per triple. A piece-language "seven" would remove it; I have a
   proof that pieces of sum C alone cannot do it (three pieces never cancel; sizes 4, 5, 6 only).
2. **Class table.** (a − c3, released, extra minimal triples) = (0,0,0), (0,0,0), (−1,1,2),
   (−1,1,2), (0,1,1), (1,1,0), (−1,0,1), (−1,0,1) for n ≡ 0..7 (mod 8) (TESTED 700..2400).
   It is produced by one rule ("as many as the count and the parity demand"), but the reader
   meets a table. Open: a formulation in which the release bit disappears.
3. **Small n.** The rules need n ≥ 622 (TESTED), because flips and minimal triples compete for
   the upper half of S. Smallest faithful example n = 128 (baseline: 39).
4. **Nothing is LEAN.** Next: the foundational identities (antipodal differences, piece
   lemma, flip lemma, the tile forms with their torques) in a short Lean file on top of
   `LN/TileFrame.lean`.

## 5. Negative results and observations (CAND, with assumptions)

* N-A6-1. "Every gap is even" is *equivalent* to "all family blocks are aligned to one domino
  grid": phrasing the baseline as exchanges on a domino tiling removes nothing.
* N-A6-2. A block of triples is a triple of blocks (three runs with zero-sum centres); six =
  two adjacent triples re-cut; 6 + 4 → 5 + 5 by swapping the two v. True and conservation-
  preserving, but the supply of triples from *local* cells is exactly critical: every triple
  contains an element of S, |S| ≈ N/8, the multiplicative family {r, 2r, 3r} (r ≤ N/3) and the
  minimal family {r−2, r+2 ‖ 2r} (r > N/3) together give |S|/2 + N/48 = N/12 + O(1) against a
  demand N/12 ± O(log N). (Assumption: fives are made from triples.) The diagonal is the fold
  with the maximal number of triples N/16 and leaves room.
* N-A6-3. In the antipodal world every tile is a zero-sum set of numbers ≡ 2 (mod 4)
  (differences of pairs, weight 2, and even exponents, weight 1) plus pairs in "sum mode";
  an odd tile needs an odd number of differences *and* an odd number of even exponents. A five
  made of differences only costs 3 even exponents; with that price the budget of V is exceeded
  (2N/15 > N/8). Flip-and-double is what makes fives and sixes affordable (1 and 2 doubles).
* N-A6-4. The square: its hole and the hole of e = p² − 4 leave two widows 4 apart; the
  doubles 2p² − 4, 2p² are a V-domino: one mixed quad, one form, no case distinction
  (baseline: hole pair with two cases).

## 6. Plan

Lean file of identities; `CANDIDATE_ANTIPODE.md` with the comparison list of adjustment 6 §3,
the tally and the discovery story; final sweep record; then attack weak point 1 (a natural
seven or a second diagonal) and the general counting lemma a − c3.
