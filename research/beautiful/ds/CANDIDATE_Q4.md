# CANDIDATE_Q4 — every column has four cells (Agent DS, adjustment 6 §3 comparison)

Status words: **LEAN** = compiled by Lean in this branch; **TESTED** = exact end-to-end check
(permutation of 1..2n and prime-by-prime equality, no search, no fallback); **CAND** = argument
on paper only. Nothing here is established as a proof: only the identities and three example
solutions are LEAN.

Found independently of `orch/`, `a6`…`k6` and `PAIRED_FIVES.md` (not read).

## 0. In five sentences

1. Write the numbers 3, 5, 7, … ≤ N/4 as column roots c and give every column **four** cells:
   c, 2c, 4c and 8c — or, when 8c is larger than N, **3c** instead. These cells and a few powers
   of two are the bases; every other number is an exponent, and the exponents form three runs:
   odd numbers, numbers ≡ 2 (mod 4), multiples of 16.
2. Take four consecutive members a < b < c′ < d of a run (a *window*; a + d = b + c′). On
   c, 2c, 4c, 8c it gives c^a (8c)^d = (2c)^b (4c)^c′ · 2^k with k fixed by the gaps:
   **for four consecutive odd numbers every column is wrong by exactly 256**, whatever c and
   whatever the exponents. Half of the columns go on each side.
3. On c, 2c, 3c, 4c the same window gives (3c)^a (4c)^d = c^b (2c)^c′ · 6^a · 2^k. Four such
   columns on four equally spaced windows, sides + − − +, cancel: a + (a+3s) = (a+s) + (a+2s).
4. The few exponents left at the tops of the three runs (all within 60 of N) and the column of
   powers of two are closed by one fixed line per residue of n mod 32.
5. A small even remainder in the powers of two (at most 2^8 in every tested order) is paid by two *coins*: the other three
   orders of a window of consecutive odd numbers, worth 2^0, 2^(±6), 2^(±10) instead of 2^(±8).

There are no triples, fives or sixes, no fold and slide, no gaps, no heads by height, and **no
inequality between positions** anywhere: a column is filled by a window or it is not.

## 1. The construction

N = 2n. j ∈ {0, 1, 2, 3} is given by the table (§1.4).

**1.1 Frame.** Column roots: the odd c with 3 ≤ c ≤ N/4.
- *B-columns*: the roots with 8c > N and the j largest roots below them; cells c, 2c, 3c, 4c.
- *A-columns*: the other roots; cells c, 2c, 4c, 8c.
- *Column 1*: 1, 2, …, 2^k1 with k1 = 3, 4, 1, 2 for n ≡ 0, 1, 2, 3 (mod 4) (the roots carry
  4⌊(n−2)/4⌋ cells; column 1 takes the rest of the n bases).

Compared with the column frame of free sixes: the cells 16c, 32c, … leave the bases, and the
columns of height three gain 3c. There are N/16 of each (up to rounding), which is why the
number of bases stays n.

Exponents (everything else):
- **O′**: odd numbers > N/4 that are not a cell 3c. Three zones: step 2 below the least 3c;
  gaps 2, 4, 2, 4, … (the numbers ≡ ±1 mod 6) between the least and the largest 3c; step 2 above.
- **V**: numbers ≡ 2 (mod 4) above N/2.
- **M**: multiples of 16 that are not in column 1, and the j *strays* 8c of the extra B-columns
  (they lie within 16j of N).
- for n ≡ 2, 3 (mod 4) the small exponents 4, 8 or 8.

**1.2 The window (one tile).** a, a+g, a+g+h, a+2g+h, consecutive members of a run.

| where | placement (cell ← exponent, side) | what is left | Lean |
|---|---|---|---|
| A-column | c ← a (+), 2c ← a+g (−), 4c ← a+g+h (−), 8c ← a+2g+h (+) | 2^(h+3g) | `DS.Q4.window_A` |
| the same, four consecutive odd numbers | | 2^8 = 256 | `DS.Q4.window_256` |
| B-column | 3c ← a (+), 4c ← a+2g+h (+), c ← a+g (−), 2c ← a+g+h (−) | 6^a · 2^(h+3g) | `DS.Q4.window_B` |
| column 1 (n ≡ 0 mod 16) | 1 ← x+4, 2 ← x+6 (+), 4 ← x (+), 8 ← x+2 (−) | nothing | `DS.Q4.column_one` |

Window shapes that occur: (2,2,2) → 2^8; (2,4,2) → 2^10; (4,2,4) → 2^14; V (4,4,4) → 2^16;
M (16,16,16) → 2^64; with strays (8,8,8) → 2^32.

**1.3 The two balances.** There are two charges: the exponent of 2 and the exponent of 3.
- *Prime 3* lives in the B-columns only. The B-columns take windows from the bottom of O′ (then
  V) in blocks of four consecutive windows of one shape, sides + − − +; both charges of the
  block cancel (`DS.Q4.four_cancel`). When the number of B-columns is not a multiple of 4: one
  **three** for an odd number — the first and the third window of O′ against the second window
  of V; their least members are s, s + 16 and 2s + 16, because V begins at twice the beginning
  of O′ (8 + 8 = 16 for the powers of two, `three_cancel`) — and then one **six** (windows
  0, 2, 6 against 1, 3, 4 of seven consecutive ones, `six_cancel`) if two columns remain mod 4.
  These are not rare: with the present table the three is used in 24 of the 32 classes and
  the six in 16; only 6 classes use fours alone.
- *Prime 2*: every other window goes to an A-column. From the largest charge down (2^64, 2^16,
  2^14, 2^10, 2^8), each window goes on the lighter side; the remainder is even and at most 8 in
  absolute value (every n ∈ [155, 3000)); two coins reach every even value up to 20 (TESTED;
  the same kind of statement as the sign lemma of the existing balance).

**1.4 The end game: a table by n mod 32** (`q4_table.py`). A row says: j; how many members stay
out of the windows at the top of each run (0 to 7; bottom: at most one, in one row); how column 1
takes k1 + 1 of them; how the others form *end quads* (four exponents with a + d = b + c′ in an
A-column, in an order whose value does not depend on N). All offsets are relative to N, so a
row is one identity. The four kinds of row:

| n mod 4 | column 1 | rows that need end quads |
|---|---|---|
| 0 | 1^z · 2^a · 4^b = 8^d (a + 2b = 3d, in one row 3d + 4) | none of 8 |
| 1 | 1^z · 2^a · 16^d = 4^b · 8^c (a + 4d = 2b + 3c) | none of 8 |
| 2 | 1^4 · 2^8 — the 2^8 pays one unpaired window | 6 of 8 (2 to 4 quads) |
| 3 | 1^z · 2^8 · 4^N against the *twisted* top window (2c)^(N−7) (8c)^(N−1) = c^(N−3) (4c)^(N−5) · 4^N (`DS.Q4.twisted`) | 4 of 8 (one more quad) |

Why n ≡ 2, 3 (mod 4) differ (PAPER): column 1 holds the cells 2^1 … 2^k1 with exponents near N,
so it can balance itself only if 1 + 2 + … + k1 is even (1 + 2 = 3; 1 + 4 = 2 + 3). For
k1 = 1, 2 it cannot, and something must pay: 2^8 = one window, or the twisted window.

Examples of rows: n ≡ 0 (32): 1^(N−32) · 2^(N−48) · 4^N = 8^(N−16); n ≡ 4 (32):
1^(N−1) · 2^N · 4^(N−3) = 8^(N−2); n ≡ 2, 18 (32): 1^4 · 2^8 and nothing else.

The table was **found once by a bounded search** (`q4t.py --find 640`, one row by a wider
search at n = 646) and is then used as data; the builder asserts for every n that the leftover
pool is exactly the row's. It is not unique and I have no rule that generates it.
For n ≡ 0, 1 (mod 4) the only condition on a row is a parity (a ≡ d, resp. a ≡ c mod 2; any
even remainder is absorbed by 1.3), so there a rule looks reachable (CAND, not tested).

## 2. The comparison list of adjustment 6 §3, against free sixes

| item | free sixes | Q4 |
|---|---|---|
| tile shapes | triple (fold, slide), five, six, quad | one: the window (four cells) |
| concepts eliminated | — | triples, fives, sixes; fold and slide; gaps and shifts; heads by column height; re-cut/serve; loose exponent; square rule; every position inequality; the torque as a sum over positions (it becomes "the leftover power of 2 of a column") |
| concepts introduced | — | the cell 3c and a second charge (prime 3); B-blocks + − − +; strays; zones of O′ |
| concepts retained | — | columns c·2^i; runs of exponents; greedy sign balance; coins (same values 0, ±6, ±8, ±10); a finite list by residue of n |
| exceptions eliminated | 9 (count exceptions by n mod 8, window forms, square, loose exponent) | all of them |
| exceptions introduced | — | the six and the three (number of B-columns mod 4); the end-game table: 32 rows of 4 kinds, 10 of them with end quads; the twisted window |
| independent choices | 16 | about 5: which columns get 3c; order of a window on a B-column; B takes from the bottom of O′; coins; j |
| hidden bookkeeping | 12 | about 5: frame is a partition; windows are symmetric across the two zone borders of O′ (alignment, by class); enough blocks of four; remainder ≤ 20; the table rows are exactly the leftover pools |
| capacity inequalities | nine, the tightest with margin 2 at n near 500 and n₀ = 4096 in Lean | one with slack: O′ has ≈ 5N/64 windows, the B-columns need N/16 of them in blocks of four (at n = 4096: 640 windows for 512 columns) |
| finite certificates | n < 4096 (4093) | TESTED threshold 155; n < 155 are covered by the certificates master already has |
| smallest faithful example | n = 39 (N's), n = 32 (SS) | n = 64: 16 columns (§4), LEAN-checked solution; n = 93 is the smallest order of rules + table |
| visual / pedagogical | columns of different heights, five tile shapes, positions | a rectangle 4 × n/4; "every column is wrong by 256"; "+ − − +" |
| Lean status | LEAN from 4096, certificates below | identities LEAN (`Q4Identities.lean`); solutions n = 64, 93 LEAN (`Q4Examples.lean`); general rule TESTED only |
| product equality in Lean | valuations and torque (TileFrame) | no valuation needed: every tile is a ring identity "left = right · 2^p · 6^q"; multiply them and add the charges |

**Where the complexity moved.** Free sixes pays for columns of different heights with tiles
of different sizes, and for those with positions, gaps and nine capacity inequalities. Q4 makes
all columns equal and pays in two places: (a) a second prime, which costs the + − − + blocks
(a real new idea, but one line), and (b) the tops of the runs, which no longer close by
themselves and need the table by n mod 32. (b) is a relocation: the count exceptions of free
sixes (by n mod 8) became 32 end-game rows. They are one-line identities and translation-
invariant, but there are more of them, and they were found by search. The main line is
simpler; the end game is not.

**Tally in N's tags** (moves / CHOICE / CONSTANT / EXCEPTION / HIDDEN), my own count with the
same strictness: free sixes 23 / 16 / 5 / 9 / 12; Q4 **8 / 5 / 2 / 3 + the table (32 rows, 4
kinds) / 5**. Moves: columns of four; the count that allows it; three runs; the window and
its two values; + − − +; alternate and pay with coins; end game; small n. CONSTANT: two coins;
j ≤ 3. EXCEPTION: six, three, column 1 by n mod 4 — and the table.

## 3. Discovery story from the puzzle

The column picture of free sixes has columns of height 3, 4, 5, 6, …, and each height needs
its own tile. U's ghost-corner calculus says a triple is a quad with one corner missing and a
five is a six with one corner missing. So ask: *can the missing corner be a real number?* A
column c, 2c, 4c with 8c > N has no fourth power-of-two cell, but 3c is free (it is an odd
number above N/4, so far an exponent). Using it costs one base per short column; cutting the
tall columns at height four gives back one base per multiple of 16. Both numbers are N/16.
After that every column has four cells, and the smallest zero-sum tile on four cells is
a + d = b + c′ — which leaves a pure power of two, the same for every column.

## 4. Smallest faithful example: n = 64 (N = 128)

Printed by `q4_example.py 64`; the solution is `q4_64 : Solution 64` in `Q4Examples.lean`
(kernel, no axioms). Exponent and side per cell; the last columns are the two charges.

| column | cells | exponents (side) | 2 | 3 |
|---|---|---|---|---|
| 1 | 1, 2, 4, 8 | 125+, 127+, 121+, 123− | 0 | 0 |
| 3 | 3, 6, 12, 24 | 16+, 32−, 48−, 64+ | +64 | 0 |
| 5 | 5, 10, 20, 40 | 80−, 96+, 112+, 128− | −64 | 0 |
| 7 | 7, 14, 28, 56 | 41+, 43−, 45−, 47+ | +8 | 0 |
| 9 | 9, 18, 36, 72 | 97−, 99+, 101+, 103− | −8 | 0 |
| 11 | 11, 22, 44, 88 | 105+, 107−, 109−, 111+ | +8 | 0 |
| 13 | 13, 26, 52, 104 | 113−, 115+, 117+, 119− | −8 | 0 |
| 15 (coin) | 15, 30, 60, 120 | 35−, 33+, 39+, 37− | 0 | 0 |
| 17 | 17, 34, 51, 68 | 53−, 55−, 49+, 59+ | +63 | +49 |
| 19 | 19, 38, 57, 76 | 65+, 67+, 61−, 71− | −75 | −61 |
| 21 | 21, 42, 63, 84 | 77+, 79+, 73−, 83− | −87 | −73 |
| 23 | 23, 46, 69, 92 | 89−, 91−, 85+, 95+ | +99 | +85 |
| 25 | 25, 50, 75, 100 | 70−, 74−, 66+, 78+ | +82 | +66 |
| 27 | 27, 54, 81, 108 | 86+, 90+, 82−, 94− | −98 | −82 |
| 29 | 29, 58, 87, 116 | 102+, 106+, 98−, 110− | −114 | −98 |
| 31 | 31, 62, 93, 124 | 118−, 122−, 114+, 126+ | +130 | +114 |

It shows: column 1 with a whole window; A-columns in cancelling pairs (2^64, 2^8); one coin
(seven A-columns, so one is left); two B-blocks + − − + (one on O′-windows of shape (4,2,4),
one on V-windows). It does not show: the six, the three, end quads, the shape (2,4,2), strays.

## 5. Test record

| check | implementation | range | result |
|---|---|---|---|
| rules + table, two coins | `q4t.py LO HI -q` | every n ∈ [8, 12000] | 11887 ok, 106 failures, **last failure 154**; COMPLETED (`data/q4t_8_12000.txt`) |
| the same | | n = 12001 … 40000 step 37 | 757 ok, 0 failures; COMPLETED |
| the same | | n = 40001 … 300000 step 4001 | 65 ok, 0 failures; COMPLETED |
| the same, eight coins | | every n ∈ [40, 12000] | 11867 ok, 94 failures, last failure 159; COMPLETED |
| n ≡ 0 (mod 16) without table | `q4.py`, two coins | n = 16 … 6000 step 16 | 371 ok; failures 16, 32, 48, 80 |
| passing orders below 155 | `q4t.py` | | 93, 94, 96, 103, 104, 105, 107, … (46 orders) |
| identities | `Q4Identities.lean` | | LEAN (axioms: propext only) |
| solutions n = 64, 93 against the specification | `Q4Examples.lean` | | LEAN, no axioms |
| fours only (no six, no three) | finder with the number of B-columns ≡ 0 (mod 4) | 32 classes at n = 640…671 | 28 classes found, with more end quads (up to 5); n ≡ 3 (mod 8) not found. Relocation; not adopted |

Failures below 155: too few windows for the B-blocks, the three does not close, or too few
coins. No exact check ever failed on a built solution; every failure is a refused obligation.

## 6. What blocks completion; what I would combine it with

Smallest precise statements that are open (all TESTED, none proved):

1. **Alignment.** For every n ≥ 155, with the row of n mod 32, each run minus the row's
   leftovers splits into windows with a + d = b + c′. For O′ this is now a lemma (PAPER, and
   TESTED against the cutter for all n ∈ [100, 3000), j ≤ 3, 0–3 bottom members removed: 46400
   cases, no mismatch): *let L be the number of members of O′ below the least cell 3c. Cutting
   from the bottom gives symmetric windows iff L ≡ 0 or 2 (mod 4), or L ≡ 1 (mod 4) and the
   number of B-columns is even.* Reason: the gaps are 2…2, 4, (2, 4)…2, 4, 2…2; with L even
   the pairs of neighbours at distance 2 survive both borders and any two adjacent pairs are a
   window; with L odd the pairs at the border have distance 4 and close again at the upper
   border only if the middle zone has the right parity. What remains open is the same
   statement for M with its strays (top of the run only) and that L mod 4 is periodic in n
   mod 32 for the row's j.
2. **Blocks.** After 1, the windows of O′ and V contain enough blocks of four (and the one six,
   the one three) for all B-columns, leaving at least two (2,2,2)-windows for coins.
3. **Balance.** The sign-greedy remainder over the remaining windows is even and ≤ 20 (observed ≤ 8).
4. **Rows.** Each of the 32 rows is an identity (checked numerically; `ring` after N = offset + m).

Lean obligations relative to `Free6/`: a new frame is needed (the partition into columns with
the cell 3c; `LN/TileFrame` does not cover it), but the product side is easier (ring identities
and two integer sums). The partition side is the same kind of work as in `Free6/` — a layout
proved to be a permutation of 1..2n — with no position inequalities, in 32 classes that differ
only in constants. I did not start it.

Combine with: U's ghost calculus as the motivation (§3); B1's parity lemma is not needed
(charges are plain integers here); the existing certificates for small n. If another agent has
a rule for the tops of the runs, it would replace the table, which is the weak part.

## 7. The one lemma, and a variant for the short columns (identities LEAN, variant not tested)

`Q4Parallelogram.lean` (compiles; axioms: propext):

**Parallelogram lemma.** If α·δ = β·γ and a + d = b + c′, then α^a δ^d and β^b γ^c′ differ by
(β/α)^(d−b) · (γ/α)^(d−c′): a factor that depends only on the shape of the four bases and the
shape of the four exponents. Proof: (αδ)^d = (βγ)^d. (`DS.Q4.parallelogram`)

The column c, 2c, 4c, 8c is the case c · 8c = 2c · 4c, and "wrong by 256" is this lemma. The
column c, 2c, 3c, 4c is **not** a parallelogram (c · 4c ≠ 2c · 3c); that is the whole reason
its error 6^a depends on the exponent and needs + − − +.

*Variant (CAND): the box.* Two short columns c, c′ together are two parallelograms,
{c, c′, 2c, 2c′} and {3c, 3c′, 4c, 4c′}. With one window on each, on opposite sides, the pair
is wrong by exactly (3/2)^g, whatever c, c′ and the exponents (`DS.Q4.box`; for instance
17^33 · 38^39 · 57^43 · 68^45 · 4 = 19^35 · 34^37 · 51^41 · 76^47 · 9). Boxes then cancel in
pairs like the tall columns. It would remove the requirement "equally spaced" and the three,
but it needs an even number of short columns, so a different table. Not built, not tested.
I keep + − − + as the main line because it is one sentence.

*Remark (PAPER).* A window is two neighbour pairs of equal difference. Seen this way a run
is a sequence of pairs, and the lemma above says any two pairs of equal difference fit a
column; the end quads of the table are exactly such pairs taken from two runs.
