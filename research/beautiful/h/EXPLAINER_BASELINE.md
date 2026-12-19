# Explainer storyboard: the mathematics as it stands (Agent H, round 1)

Audience: high-school algebra and curiosity. Arc: MISSION §18 (columns → odd primes vanish →
powers of two → doubling → binary digits). Every number shown here was re-checked exactly by
`checks/foundations.py` (output `checks/foundations.out`) and `checks/running_example.py`
(output `checks/running_example.out`). Statuses (MISSION §15): LEAN, PAPER, TESTED, CONJECTURE,
OPEN, REFUTED. Where the current mathematics stops, the storyboard says so on screen. That
point is §9, and it is where the research targets are (see EXPLAINABILITY_AUDIT.md).

---

## Scene 1: The puzzle (≈ 60 s)

**On screen.** Six tiles 1 2 3 4 5 6. They snap into pairs (base, exponent) and slide onto
two pans of a scale:

    4³  =  2⁶ · 1⁵          (both sides 64)

Then n = 4 (eight tiles): 8⁵ · 1⁷ = 2³ · 4⁶ (both 2¹⁵). Then n = 5: 2⁷ · 4³ · 9⁵ = 6¹⁰ · 8¹
(both 2¹³3¹⁰).
**Question.** Does it always work, for 1…2n with any n ≥ 3? (Friedman, 2000.)
**Status.** Yes: LEAN (`power_products_proven`). The video is about *why*.

## Scene 2: Why it looks hopeless: primes (≈ 60 s)

**On screen.** n = 20, the numbers 1…40, with the primes 23, 29, 31, 37 glowing.
**Question.** Could 37 be a base? Then 37^b sits on one pan, and the other pan needs a factor
37 too, but the next multiple, 74, is not on the board.
**Aha 1 (PAPER, one line).** Every prime p > n *must* be an exponent. Lonely numbers are
exponents. More generally a number with few relatives (few multiples that differ only by a
factor of 2) cannot serve as a base. This motivates the next picture.

## Scene 3: The doubling grid (≈ 90 s)

**On screen.** Every number is (odd number) × (power of two). Lay out 1…N (N = 2n) in a grid:
odd part k left to right, height i upwards, cell k·2^i. A staircase appears (N = 32 shown):

    height 5: 32
    height 4: 16
    height 3:  8 24
    height 2:  4 12 20 28
    height 1:  2  6 10 14 18 22 26 30
    height 0:  1  3  5  7  9 11 13 15 17 19 21 23 25 27 29 31
               k=1 3  5  7  9 …                       … 31

Colour the columns of height ≥ 3 (k ≤ N/4) blue: **bases**. Columns of height 1 or 2 (k > N/4)
orange: **exponents**.
**Aha 2.** Count: blue = orange = half the board, exactly when n ≡ 0, 3 (mod 4) and within one
otherwise (PAPER R1; TESTED n ≤ 4000). Reason the audience can do themselves: the odd numbers
above N/4 are 3/8 of the board, their doubles that still fit are another 1/8, together 1/2.
Why the line is at N/4: a column of height 1 or 2 can never cancel against itself (x ≠ 0,
x − y ≠ 0), and that is exactly the columns k > N/4 (TESTED N ≤ 2000, trivially PAPER). The
puzzle sits *exactly* on the edge: there is no slack (PAPER R3).

## Scene 4: Odd primes vanish column by column (≈ 90 s)

**On screen.** Column 5 at N = 24: cells 5, 10, 20. Put exponents 9, 23, 14 on them, 9 and 14 on
the left pan, 23 on the right:

    5⁹ · 20¹⁴   vs   10²³

**Question.** Do the 5's balance? Left: 9 + 14 = 23 fives; right: 23 fives. Yes. And this works
for *every* odd prime hidden in the column's odd part at once, because every cell of the column
has the same odd part.
**Aha 3 (PAPER, `Binary.lean` LEAN).** If, in every column k ≥ 3, the exponents on the left add
up to the exponents on the right (signed sum zero, "a zero-sum tile"), then every odd prime is
balanced. Column 1 (the powers of two) has odd part 1 and needs no condition at all.
**What remains:** only the prime 2.

## Scene 5: The prime 2 is a seesaw (≈ 90 s)

**On screen.** Column 1 of n = 3 turned on its side as a lever: the cell 2^i sits at distance i
from the pivot. 4³ = 2⁶ · 1⁵: weight 3 at distance 2 on the left, weight 6 at distance 1 and
weight 5 at distance 0 (on the pivot: 1⁵ = 1) on the right. 2·3 = 1·6. Balanced.
**Aha 4.** The power of 2 on a pan is Σ (height × exponent). Every column is a lever with the
same pivot height 0; the condition for the prime 2 is *total torque zero*:

    D = Σ over all cells  (height) × (± exponent)  = 0.

n = 4: 8⁵ · 1⁷ vs 2³ · 4⁶: 3·5 + 0·7 = 1·3 + 2·6 = 15.

## Scene 6: A zero-sum tile is a "couple": its torque does not care where it sits (≈ 60 s)

**On screen.** The tile (+9, −23, +14) slides up and down a column. Its torque, computed from any
starting height c: Σ (i + c)·x_i = Σ i·x_i + c·Σ x_i = 5 + c·0 = 5 (TESTED for c = 0..5).
**Aha 5 (PAPER, Property 4).** Physics students know this: a pair of equal and opposite forces
has the same turning effect about every point. So a tile carries its own torque, a single number
D (its *defect*), wherever it is put, in whichever column. Flipping a tile (exchanging the pans of
all its pairs) negates D and keeps it zero-sum.

## Scene 7: Balancing the prime 2 is making change in binary (≈ 90 s)

**On screen.** n = 12 (paper example). Tiles: (9, −23, 14) in column 5, torque 5;
(15, −17, −19, 21) in column 3, torque 8; leftovers 7, 11, 13, 18, 22 on column 1 at heights
0…4, torques 0, 11, 26, 54, 88. Choose signs:

    5 − 8 + 0 + 11 + 26 + 54 − 88 = 0

Final solution (exact check, both sides 2¹⁷⁴3³⁶5²³):

    5⁹·20¹⁴·6¹⁷·12¹⁹·2¹¹·4¹³·8¹⁸  =  10²³·3¹⁵·24²¹·16²²·1⁷

**Aha 6 (PAPER; LEAN `Absorber1D`).** If you own coins 1, 2, 4, 8, 8, …, each at most one more than
all the smaller coins together (a *complete* sequence), you can cancel any total of the right
parity with ± signs, greedily from the largest down. So: build a few tiles with torques 1, 2, 4,
many with torque 8, and every other tile, however wild its torque, gets absorbed.
**Small complete design (running picture #1), n = 8, N = 16** (one of the 236 binary designs up
to swapping the pans, TESTED by enumeration):

    column 1:  1^+7   2^+14   4^−11   8^+13   16^−9      torque −5
    column 3:  3^+5   6^−15   12^+10                     torque +5   (5 + 10 = 15)
    1⁷·2¹⁴·3⁵·8¹³·12¹⁰ = 4¹¹·6¹⁵·16⁹

## Scene 8: Design L: how the current proof fills the columns (≈ 120 s; honest montage)

**On screen.** One identity, s + v = b, with s odd in (N/4, N/2], v ≡ 2 (mod 4) in (N/2, N], b odd
in (N/2, N]. Two "runs": s goes up by 2 while v goes down by 4 (so b runs through consecutive odd
numbers): the A-triples; all three go up together: the C-triples, every one with torque 4c
(c = ⌊N/32⌋), the big coins. A column of height L takes one piece of length 3, 5, 6 or none
(L ≡ 3, 1, 2, 0 mod 4) plus 4-tiles; free stretches of the number line are chopped into 4-tiles
x, x+d, x+2d, x+3d (torque 4d: coins 8 and 16); three hand-made 4-tiles give coins 1, 2, 4;
the leftovers (≤ 12 numbers) go to column 1. Two residues need patches: n ≡ 2 (mod 4) (the
number 1 becomes an exponent) and n ≡ 1 (mod 4) (one base short: (p²)^e = p^(2e)).
**Status.** LEAN for n ≥ 4096 (`binaryTheorem`), certificates below.
**Honest caption.** This is where a viewer stops understanding *why* and starts trusting
bookkeeping (interval endpoints, six inequalities, a hole, a parity switch).

## Scene 9: What happens when the puzzle doubles? (≈ 180 s), the new picture

**On screen.** The grid for N, then a "cell division" animation:

    every number 2^i·m (m odd) splits into 2^i·(2m−1) and 2^i·(2m+1)

same height, odd part doubled ±1. Column 5 splits into columns 9 and 11; exponent 9 splits into
17, 19; exponent 14 = 2·7 splits into 26 = 2·13 and 30 = 2·15.
**Aha 7 (U1, PAPER + TESTED N < 2^13, `U1_GRID_DOUBLING.md`).** The grid of 1…2N is exactly the
grid of 1…N with every column split in two, except **one cell gained and one cell lost for each
block of consecutive 1s in the binary expansion of N**. For N = 32 = 100000₂: only one block,
and the only defects are: the new top cell 64 has no parent, and 3·32 = 96 falls off the board.
(Restricted to exponents this is the split bijection S1, LEAN for N ≡ 0 mod 8; restricted to
column heights it is S3, PAPER.)
**Aha 8 (S2, LEAN `group_split`).** Every zero-sum tile splits into two zero-sum tiles:

    9 + 14 = 23   ⟶   17 + 30 = 47   and   19 + 26 = 45

(choose which child goes left so that the ±1's and ±2's cancel; always possible by a parity
count). The torques: 13 + 7 = 20 = 4 × 5.
**Aha 9 (PAPER, one line).** If each cell's two children inherit its height and its pan, the
total torque of the doubled picture is exactly 4 × (old torque) = 0. *Every piece carries its
own balance with it.*
**What breaks:** (a) one cell per block of 1s (for N = 2^t: column 1 grows by a cell, column 3 is
one cell shorter than column 1 was); (b) column 1 was free, but its child column 3 must be
zero-sum.

**Running picture #2: a real doubling chain** (TESTED: computed and verified exactly by
`checks/running_example.py`). N = 32 (n = 16):

    column 1:  1^+18  2^−21  4^+27  8^−30  16^−29  32^+31
    column 3:  3^+17  6^−19  12^−23  24^+25          (17 + 25 = 19 + 23)
    column 5:  5^+9   10^−22  20^+13                 (9 + 13 = 22)
    column 7:  7^+11  14^−26  28^+15                 (11 + 15 = 26)

Doubling to N = 64: column 3's quad splits into 35 + 51 = 39 + 47 (column 5) and
33 + 49 = 37 + 45 (column 7); the triples of columns 5, 7 split into columns 9, 11, 13, 15
(e.g. 9 + 13 = 22 ⟶ 19 + 27 = 46 and 17 + 25 = 42); the twelve children of column 1's exponents
fill the new column 1 (7 cells) and the new column 3 (5 cells), which takes 34 + 41 + 43 = 55 + 63.
The pans are then re-chosen so the torque is 0. The chain continues to 128 and 256, verified
each time. **Caveat on screen:** the new column 3 and the signs were *found by search* at every
step; and the first design the search found at N = 32 could not be doubled at all: its column 1
held only odd exponents, whose children are all odd, and five odd numbers never add up to zero
with signs. (Children inherit their type: odd ↦ odd, ≡ 2 mod 4 ↦ ≡ 2 mod 4.)

## Scene 10: Reading the binary digits of n (≈ 60 s): the vision, not yet a theorem

**On screen.** n = 1011₂. 1 → 10 → 101 → 1011: each binary digit is "double", and a digit 1
is "add one number, then double" (N → 2N + 2 is the doubling of the picture 1…N+1, U1 holds
for every N). A handful of starting pictures, one transformation per digit.
**Status: OPEN.** What is proved: the doubling map and its exact defects (U1), tile splitting
(S2), automatic torque (Aha 9). What is missing: a rule that *always* repairs the defects
(one per block of 1s, plus column 1 → column 3) and keeps the picture repairable at the next
step: an invariant closed under both transitions (WISH 1–4 in EXPLAINABILITY_AUDIT.md). The
doubling experiments (TESTED: five chains of four doublings each in the earlier work, the
32 → 256 chain here) succeeded only with searches, and only along N ≡ 0 (mod 8), never through
N → 2N + 2.

---

### Fact sheet for the narrator (all re-checked)

| claim | status | where checked |
|---|---|---|
| n = 3, 4, 5, 6, 12 solutions | TESTED (exact) | `checks/foundations.py` |
| bases = exponents = n ± (0, 1) | PAPER (R1), TESTED n ≤ 4000 | `foundations.py` |
| height ≤ 2 ⇔ k > N/4 | PAPER (trivial), TESTED N ≤ 2000 | `foundations.py` |
| S1 bijection for N ≡ 0 (mod 8) and boundary patterns | LEAN (`Split.lean`), TESTED N ≤ 4000 | `foundations.py` |
| S2 tiles split | LEAN, TESTED (19062 groups) | `foundations.py` |
| S3/H1 height counts | PAPER, TESTED N ≤ 8000 | `foundations.py` |
| U1 grid doubling, one defect pair per block of 1s | PAPER, TESTED N < 2^13 | `grid_split.py`, `U1_GRID_DOUBLING.md` |
| torque of cell-wise doubling = 4D | PAPER (one line) | — |
| n = 8: 236 designs | TESTED (enumeration) | `running_example.py` |
| chain 32 → 64 → 128 → 256 | TESTED (search + exact check) | `running_example.out` |
| a column 1 of odd exponents cannot seed an odd column 3 | PAPER (parity) | `running_example.out` |
