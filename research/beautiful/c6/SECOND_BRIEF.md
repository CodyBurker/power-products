# C6 — second brief: what the free column can do (Agent C, adjustment 6)

Answers to the orchestrator's five items, in order. Status words: **LEAN** (kernel-checked single
files in `lean/`, standard axioms, no sorry), **CAND** (argument on paper), **TESTED** (exact
computation; evidence records in §6). A finite sweep is never offered as a proof.
Base: `CANDIDATE_FREE_COLUMN.md` (FC). Reference program: `scripts/build_fc.py`.

## 1. Balance through the free column

### 1.1 What column 1 is, for the balance

An exponent e on the cell 2^j, on either side, moves the exponent of 2 by ±j·e and touches no odd
prime. So column 1 is a balance with the weights 0, 1, 2, 3, …: the cell 1 weighs nothing, the
cell 2 weighs the exponent itself. Three consequences, each a rule.

**(a) The fine weight (LEAN + TESTED).** Signs with 1 + 2 = 3 cancel the size of the exponents:
with a, b on the cells 2, 4 on one side and c on the cell 8 on the other, the exponent of 2 moves
by a + 2b − 3c ("2^a · 4^b against 8^c"). Take the four numbers v − 1, v, v + 1, v + 3 (v the
bottom of W, the free run of track V: three consecutive integers and the next odd one), three of
them as a, b, c and the fourth on the cell 1:

> **every integer R with |R| ≤ 11 is ±(a + 2b − 3c)** (`fine_weight`, LEAN).

| R | on 2, 4 (one side) | on 8 (other side) | on 1 | | R | on 2, 4 | on 8 | on 1 |
|---|---|---|---|---|---|---|---|---|
| 0 | v+3, v | v+1 | v−1 | | 6 | v+3, v | v−1 | v+1 |
| 1 | v−1, v+1 | v | v+3 | | 7 | v+1, v+3 | v | v−1 |
| 2 | v−1, v+3 | v+1 | v | | 8 | v+3, v+1 | v−1 | v |
| 3 | v, v+3 | v+1 | v−1 | | 9 | v, v+3 | v−1 | v+1 |
| 4 | v+1, v | v−1 | v+3 | | 10 | v+1, v+3 | v−1 | v |
| 5 | v, v+1 | v−1 | v+3 | | 11 | v+3 (on 8), mirror of: v, v−1 on 2, 4 | | v+1 |

(R = 0 is the identity 2^(v+3) · 4^v = 8^(v+1).) Three exponents on 2, 4, 8 alone do not give an
interval (v−1, v, v+1: only ±1, ±4, ±5). Among the pools of four exponents within ±9 of a member v
of V, the longest full range is 11, reached by {−1, 0, 1, 3}, {−3, −1, 0, 1}, {−1, 0, 1, 5},
{−5, −1, 0, 1} (search over all pools; in LOG).

So the scale may stop at **any** residual up to 11, odd or even. Rule ("FC + fine weight",
`build_fc.py --fine`):

* every tile keeps its written order; a coin written upwards has torque 8;
* the scale (largest first, each on the lighter side) runs over all tiles, coins included, and
  ends with |R| ≤ 11 (hypothesis: each |D| ≤ 11 + the sum of the smaller ones — the old
  hypothesis with the coins inside the sum; observed: |R| ≤ 8, the torque of a coin);
* the fine weight pays R.

What disappears: the **bank** as a mechanism (coins with four orders, the values 0, ±6, ±8, ±10,
the rule "which coin pays what" with its two exclusions, K ≥ 2) and the **change of order of one
triple** (the parity exception, EX9, with its choice CH15). What appears: the fine weight (four
numbers, one finite lemma), one room condition (v − 1, v + 1, v + 3 are free: they lie in R23, and
below p² when d = −1), four cells of column 1.
Kernel-checked: `fine_offsets`, `fine_weight`, `fineWeight_valid`, `fineWeight_excess`,
`balance_blocks_residual` (the scale from an offset E to |·| ≤ c, no parity hypothesis, no coins),
**`balance_fine`** (scale + fine weight: the exponent of 2 is balanced exactly) —
`lean/C6Fine.lean`. For LF's stage 2 this removes `hpar` and the bank hypotheses; what replaces
them is `hg` with the constant 11 and the room of v.
TESTED: every n ≥ 910 up to 8000, 280 of 280 sampled n up to 65540; residuals paid: −7 … 8,
all sixteen values occur. Room alone: every n in [910, 2·10⁶]; from 4096 on with margin ≥ 0.094 n.
Cost: the rules start at 910 instead of 150 (below: p² meets the fine weight for n ≡ 1 mod 4 up
to 909; column 1 too short for n ≡ 2 mod 16 up to 250).

**(b) The odd one out is a free pointer (CAND + TESTED).** "An odd run sheds its top" is a
convention: the member left out may be any member with an even number of members below it — the
run still pairs up on both sides. More generally a member at an even place may be *decreed* a
leftover in any run (if the run was even, its top goes too). Moving such a pointer by four members
(8 in value) replaces coins by coins and changes no other tile, no other leftover and no torque
(TESTED: 229 of 232 comparisons identical; the three differences are the bank's parity switch
reacting to a changed order of the leftovers on their cells). On the cell 2^j the pointer is a
sliding weight with step 8j and range 2j × (span of the run), i.e. of order N.

**(c) A steelyard on the free column (CAND, arithmetic only).** Two pointers x, y on the cells
2^j, 2^(j+1) on opposite sides weigh j·x − (j+1)·y; with x = x₀ + 8i, y = y₀ + 8k every multiple
of 8 in a window of width of order j·N is reached (gcd(8j, 8j+8) = 8), and the fine weight pays
the rest (|R| ≤ 4). With j = 4 (the first cells above the fine weight), x in R4 and y in R23 the
window is about (−n, 2n). So **column 1 alone can pay any amount up to order N exactly, by rule,
with no scale, no bank and no parity case** — this is the "one adjustable device" that B's paired
inventory needs for its lone set. Not tested end to end (it needs B's pairing: in FC as it stands
the tiles are not paired, and their total is of order N², beyond any device of column 1).
Open point for B+C: with pairing, the leftovers on the cells above weigh up to about 13·2n each;
they must first be brought within the window (their own sides by the scale leave up to the
smallest of them), so the pointers should sit on the *highest* cells used.

### 1.2 What is not achievable (CAND)

* Column 1 cannot replace the scale in FC: it has t + 1 cells, so it reaches O(t²·N), while the
  tiles carry Θ(N²). Either a scale over the tiles or B's pairing is needed first.
* With exponents of one parity and signs cancelling the size (Σ ±j = 0), column 1 pays only even
  amounts (four consecutive odd numbers on 1, 2, 4, 8: 0, ±2, ±6, ±8, ±10, ±14, ±16). An odd
  amount needs an odd number of odd exponents on odd levels, i.e. an even exponent in the device:
  that is why the fine weight is anchored at a member of V.
* A parity device chosen "by the parity of the total" (which of two leftovers sits on the cell 2)
  would work but is again a condition on a global parity — an exception by N's rules. The fine
  weight avoids it because it pays an *amount* (a per-object rule like "the coin by the amount
  owed").

### 1.3 The order of the leftovers

* On one side, "largest on the cell 1, then decreasing" **minimises** E = Σ j·e_j (rearrangement
  inequality): it is the right rule for the fixed-offset frame. Bound: E ≤ N·r(r−1)/2 ≤ 36 N for
  r ≤ 9 (LF's `torque_le_of_le_ten` has 45 N for r ≤ 10; LF observed at most 29.7 N) — enough
  for n ≥ 4096, where 10K + Σ|D| ≈ 0.035 N² (observed).
* No order makes E *provably small* (the leftovers are arbitrary numbers in (N/4, N]); what makes
  the offset disappear is to weigh each leftover like a tile (it may be turned over): then the
  rules start at n = 150 instead of 491 and no hypothesis `hE` is needed, only the torque bound
  j·e ≤ 8N in `hg`. In Lean: `greedy` is a statement about integers, `crumbPiece` / `crumbPiece'`
  are the two sides.
* With the fine weight the leftovers sit on the cells 16, 32, …; nothing else changes.

### 1.4 Tally effect (N's rules)

FC → FC + fine weight: exceptions −1 (EX9); choices −1 (CH15) +1 (where v is taken); constants:
CO4 "coin values" → "the pool −1, 0, 1, 3 and the range 11" (same count); hidden: HI10 loses
K ≥ 2 and gains the room of v (same count; the room bundle HI9 has one more linear inequality).
Balance group 6.5 → 5.5. The larger effect is on the *story*: "pay the amount owed" has no parity
case, and LF's `hpar` (parity of Σ D + torque of the leftovers, which has no closed formula) is
not needed.

## 2. The leftovers as a statement

### 2.1 The count (LEAN as arithmetic: `crumbs_count`; LF has the board version `use_one_mod4`)

Let T be the number of cells of rigid tiles and gadgets (3 per triple, 5 per five, 6 per six, 2
for the square), Q₃ the number of quads the columns m ≥ 3 still need, u the number of cells of
column 1; let Q be the number of quads the closure makes and r the number of leftovers. Every tile
has as many exponents as cells, and the puzzle has n bases and n exponents, so

    T + 4Q₃ + u = n = T + 4Q + r      ⇒      r ≡ u (mod 4),   and if r ≤ u:  Q = Q₃ + (u − r)/4.

No residue class of n enters; the three values of d only change u (d = +1: 2^t is an exponent, so
u = t and 2^t is one of the r leftovers) and T (d = −1: the square).

### 2.2 The sites (CAND; closed forms TESTED for every n in [150, 3000])

With σ, τ, a, c, F as in FC §2, after fold, slide, fives' sums and the square, the free exponents
are exactly these runs (d = −1: read τ as n in the slide, R1 = [n − 2c − 2, n − 2], top of W
= 2n − 4c − 4):

| run | members | sheds? |
|---|---|---|
| R1 = [τ − 2c + 2, τ] (track O, top of S) | c (d = −1: c + 1) | if odd |
| R23 = [τ + 2c + 2, 3σ + 2a − 4] | (3σ + 2a − τ − 2c − 4)/2 | if odd; d = −1: p² splits it in two runs, each sheds if odd |
| G = {3σ + 4a − 2F − 2, 3σ + 4a − 2F} (between the fold's sums and the fives' sums; only if F ≥ 1) | 2 | never |
| R4 = [3σ + 4a + 2, N − 1] | (N − 3σ − 4a − 1)/2 | if odd |
| W = [2σ + 4a, 2τ − 4c] (track V) | c (d = −1: c + 1) | if odd |

Level 2: the O-dominoes, if odd in number, shed the top one (2 leftovers); the pairs of difference
4 left after fives and sixes, if odd in number, shed the top one (2 leftovers). d = +1: 2^t.

**Bound.** r ≤ 4 + [d = −1] + 2 + 2 + [d = +1] ≤ **9** (not 10: G has two members). Observed
maxima: 8, 8, 9 for d = −1, 0, +1. For n ≥ 4096 (u ≥ 13): r ≤ 9 and r ≡ u (mod 4) give
u − r ≥ 4, so column 1 keeps at least one quad — LF's `3 ≤ use 1`.
(With the fine weight: one more split of R23, four more cells; site bound 10; observed for
4096 ≤ n < 8192: 2 or 6 leftovers and 8 or 4 cells for quads (d ≠ +1), 5 and 4 (d = +1). The site
bound alone does not exclude "column 1 has no quad" there for d = ±1: either the frame accepts
use 1 = 0, or one parity relation between the sites is proved. OPEN, small.)

### 2.3 Lean shape

`pairs` / `oddOut` (LF: `FC/Shed.lean`) applied to the five (six) runs above and to the two
domino lists; `length_crumbsOf_le` with #Os ≤ 5, #Vs = 1 gives r ≤ 10, and G's even length gives
9; the count is `use_one_mod4`. Nothing else is needed: no parity lemma.

## 3. The square: is a position inequality necessary?

**Necessity, precisely (LEAN + CAND).** For n ≡ 1 (mod 4) every solution has a base x whose odd
part m′ exceeds N/4 (`exists_base_off_frame`, LEAN). Every odd prime of m′ must be balanced. If
m′ is prime, the only numbers ≤ N it divides are m′, 2m′, 3m′, all off the frame, and a zero sum
with distinct exponents needs three cells: three off-frame bases (CAND). With a single off-frame
base, m′ is composite and the minimal patterns are (i) x = p², p a frame column:
(p²)^e = p^(2e), two cells, two exponents; (ii) x = q·r with two frame columns q ≠ r: x is a cell
of both columns at once.
In every case a specific number of the exponent tracks must be *free*, so some condition on its
position relative to the layout is unavoidable for any layout with rigid families (CAND). What is
**not** necessary is the √-type inequality "a free run is longer than the gap between consecutive
odd squares": it belongs to pattern (i) only, because squares cannot be steered.

**Device without a square: the hinge (identity LEAN; TESTED end to end).** r = the largest odd number ≤ N/4 (column r = r, 2r, 4r). The number 3r (odd part
> N/4: an exponent of the frame) becomes a base that belongs to the columns r and 3 at once; two
coins that share one member sit on r, 2r, 4r, 3r and on 3, 6, 12, 3r — **seven consecutive odd
exponents on the cells r, 2r, 3r, 4r, 3, 6, 12**:

    (3r)^e · (2r)^(e−6) · 12^(e+6)  =  r^(e−2) · (4r)^(e−4) · 3^(e+4) · 6^(e+2) · 2^12        (torque 12; LEAN, `hingePiece_valid`)

Count: one more base, one exponent fewer — exactly d = −1; S, V and the triples are untouched
(c = |S| − m as for d = 0); column r is used up, column 3 starts at 24. 3r = 3σ − 6 is anchored to
the layout, so its room is *linear* (3r and the seven numbers below it lie in R23 under the
sixes' coins), like every other room inequality; no number theory.
TESTED (`build_fc.py --hinge`, 3r and the seven odd numbers below it): every n ≡ 1 (mod 4) with
609 ≤ n ≤ 3000; n = 1001: 1497 = 3·499 with exponents 1483..1495.
**Verdict:** it answers the question (no √-inequality, no choice of p), but it is not simpler: a
seven-cell piece in three columns against (p²)^n = p^(2n); by N's rules the square mechanism goes
from about 4.25 to about 4 (HI6 becomes one more linear inequality of the room bundle), and in
this implementation the rules start later (609 against 150). Keep the square for the story; keep
the hinge as the proof that the √-condition is an artifact of pattern (i).
(D's "square in the odd run" for Free Sixes is the same observation as FC's p² ≤ 3n/2 ∈ R23:
with it the square fails only for n = 109, 145, 149 above 106.)

## 4. Small n

**Under the exact rules** the smallest n for which FC works is 38 (baseline 39), and it works
for every n from 150 to 8000 (TESTED). What
fails below 150 (default rules; all 55 values, `data/sweep_fc_3_8000.txt`):

| reason | n |
|---|---|
| the scale only: fewer than 2 coins for the bank (17), no triple for the parity switch (2) | 7, 8, 11, 14, 15, 16, 19, 21–24, 28, 31, 32, 35, 37, 40; 36, 52 |
| five: the top sum b + 4 exceeds N, i.e. 3σ + 4a > N − 1 (R4 would be empty) | 26, 27, 29, 30, 33, 34, 41, 42, 43, 45, 46, 57, 58, 74, 106 |
| square: no free odd square ≤ 3n/2 | 5, 49, 73, 77, 105, 109, 145, 149 |
| counts (c < 1 or a < F) | 6, 10, 12, 13, 20, 25 |
| a column with fewer than 3 usable cells | 3, 4, 9, 17 |
| fold's sum taken (18); sixes' block not aligned (81, 113) | 18, 81, 113 |

**n ≤ 20 is reachable for a faithful example if the scale is done by hand.** With the layout by
the exact rules and the balance searched (declared: order of the leftovers on their cells, order
inside a triple, sides), n = 8, 11, 14, 15, 16, 19, 21, 22, 23, 24, 28, 31, 32, 35, 36, 37 work
(`data/small_layout_rules_balance_searched.txt`). Three of them are kernel-checked
(`lean/C6Small.lean`, by `decide`, no axioms):

    n = 8  (d = 0):   1^15 · 3^5 · 4^13 · 8^7 · 12^9  =  2^11 · 6^14 · 16^10
                      column 3 holds the triple 5 + 9 = 14; all five cells of column 1 hold leftovers
    n = 14 (d = +1):  16 = 2^t is an exponent (4^16)
    n = 21 (d = −1):  the square 25^21 = 5^42

n = 8 shows the whole idea of FC on eight numbers a side: one column with a zero sum, the free
column for everything else, and the scale. It is not an instance of the *rules of the scale*
(greedy, bank or fine weight), which need enough small tiles; say so in the video.

## 5. Recount by N's written rules (`TALLY_METHOD.md`)

Item by item against N's 42 (same ids). Per-object rule, by N's own precedent "the left-over
domino of a gap": *an odd run sheds its top* (level 1). The two level-2 sheds depend on a global
parity and are counted as exceptions, like the window quad they replace.

| kind | Free Sixes | FC | removed | kept / changed | new |
|---|---|---|---|---|---|
| choices | 16 | **16** | CH3 (cell 1 kept out), CH11 (bit h) | CH12 (p² ≤ 3n/2), CH13 (e = n; e = σ also works, so it remains a choice), the others | which end of a run is shed; the order of the leftovers on column 1 |
| constants | 5 | **3** | CO1 (split by n mod 8), CO2 (residue sets of z) | CO3, CO4, CO5 (plus the bound 8N for a leftover) | — |
| exceptions | 9 | **6** | EX2 (1-triple), EX4 (which z), EX5 (hole pair), EX7 (two forms) | EX1 square; EX3 → "2^t is a leftover"; EX6 → "odd number of O-dominoes: the top one is shed"; EX8; EX9 | "odd number of pairs of difference 4: the top one is shed" |
| hidden | 12 | **11** | HI7 (sixteen classes) | HI5 → the count of §2.1 and r ≤ 9 (no classes); HI2 (three values of d); HI8 (five generic runs, no hole or window cases); HI9; the others | — |
| **total** | **42** | **36** | | | |

Moves 23 → 21. With the fine weight: 16 / 3 / **5** / 11 = **35**. Strict reading (every run's
parity an exception: [c odd], [R23 odd], [R4 odd]): 39 and 38. My earlier "34.5" counted the
odd-one-out rule once at both levels and dropped CH13; by N's rules 2 and 3 that was too
favourable. By group: count gadgets and loose exponent 12.5 → 8.5; leftover management
6.33 → 4.83; families 3.5 → 3; balance, room, frame unchanged (balance 6.5 → 5.5 with the fine
weight).
N's rule 1 (a second program written from the text alone must reproduce the inventory for 32
consecutive n) has **not** been run for FC: until then the tally is preliminary. Partial
substitute: LF's Lean harness recomputes the leftovers and the cover from the runs for 340 values
of n ≥ 4096 (0 failures). Rule 7: proven threshold — none yet (target 4096); the rules fail for
55 values of n, all ≤ 149; certificates: as the baseline.

## 6. Evidence records

All: `scripts/build_fc.py` at the commit named in LOG; no search, no fallback (a violated rule
raises `Fail`) unless stated; verification = `verify` (permutation of 1..2n, equality prime by
prime).

* **F1** `build_fc.py 3 8000 --fine`: `7883 ok, 115 failures; last failure 909`
  (`data/sweep_fc_fine_3_8000.txt`). Failures above 250: n ≡ 1 (mod 4), "fine weight: p² is not
  available". **F2** `sample_fc.py --fine`: 280 of 280, residuals −7..8
  (`data/sample_fc_fine_large.txt`). **F3** `fine_room.py`: room of v, n in [150, 2·10⁶]: fails
  for 54 values, last 909; [4096, 2·10⁶]: 0 failures, least margin 0.094 n
  (`data/fine_room.txt`); parameters cross-checked against the builder (910..2500, 0 mismatches).
* **F4** pointers: `build(n, pointers=[(−1, 8+dk), (1, 8+dl)])`, n = 1000, 1007, …, 1399,
  (dk, dl) ∈ {(4,0), (0,4), (8,12), (40,20)}: 232 comparisons of the multiset of (kind, |D|) of
  the non-coin tiles and of the other leftovers, 229 identical, 3 differ in one triple (parity
  switch). Every build exact-checked.
* **S1** `sites.py 150 3000`: 2851 values agree with the closed forms of §2.2 and with
  r ≡ u (mod 4); largest r by d: 8, 8, 9.
* **H1** `sweep_class.py 5 3000 --hinge`: 692 ok, 57 failures, last 605
  (`data/sweep_fc_hinge_5_3000.txt`).
* **N1** small n: `build(n, balance="search")` — the balance is a search (declared);
  `data/small_layout_rules_balance_searched.txt`.
* Lean: `lean/C6Fine.lean` (`fine_weight`, `balance_blocks_residual`, `balance_fine`,
  `crumbs_count`, `hingePiece_valid`), `lean/C6Small.lean` (`fcSmall8`, `fcSmall14`, `fcSmall21`): checked with
  `lake env lean`, no errors, axioms ⊆ {propext, Classical.choice, Quot.sound} (the examples: none).

## 7. Smallest statements that block completion

1. FC + fine weight in Lean: a frame theorem that takes the pieces *after* the scale
   (`balance_fine` gives the arrangement; LF's `solution_of_crumbs` fixes the pieces before) and
   the room of v: τ + 2c + 3 ≤ 2σ + 4a and 2σ + 4a + 3 ≤ 3σ + 2a − 8H − 12, and 2σ + 4a + 3 < p²
   for d = −1.
2. Column 1 keeps a quad with the fine weight (or the frame accepts use 1 = 0): §2.2.
3. Steelyard on the free column: an end-to-end test on B's paired inventory.
