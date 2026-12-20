# PATH_FREE_SIXES — the discovery path of the verified free sixes proof (Agent N)

**Derived from the verified Lean proof** `power_products_free6` `: PowerProductConjecture` at `exp/free6-lean` @ 2307610 (which contains `exp/slide-lean` @ 1d9d65b unchanged).
The Lean definitions are the authority for every rule stated here (`Slide/Layout.lean`, `Free6/Layout.lean`);
each move names the declarations that state it. Where a sentence has no Lean counterpart it is
flagged **MISSING** (it is then motivation or a tested observation, not part of the proof).

**The worked example, n = 39, is kernel-checked.** Every n = 39 number below is the value of the
Lean definitions as proved in agent EX's example file `Example/Free6_39.lean` (theorem `example_main`:
rules → these tiles → this placement → these sides → these pairs → equal products, against the
original specification; branch `exp/example-lean` @ 8814d8d, trace in
`research/beautiful/example/TRACE.md`). n = 39 is the smallest n at which the exact rules work
(`Example/MinimalSlide.lean`, `Example/MinimalFree6.lean`, same branch). The generator of this
file asserts every quoted number against EX's literals (`n/data/ex_verified.json`) and against a
second, independent evaluation of the Lean definitions (`n/lean/Dump.lean`,
`n/data/lean_dump_n39.txt`, completed by `n/scripts/from_lean.py`; all comparisons agree,
`n/data/ex_vs_dump.txt`). Note that the general theorem itself covers n = 39 by a certificate
(another solution), because 39 is below the threshold 4096 of the general argument (Move 22).

**What n = 39 does not show.** Some mechanisms are *inactive* at n = 39. Each such place says so
and names the kernel-checked close-up (other files of `exp/example-lean`: `Example/Free6_54.lean`, `Free6_81.lean`, and, for mechanisms that are the same Lean definitions in both versions, `Slide78.lean`, `Slide80.lean`, `Slide130.lean`); a table at
the end of this file collects them. A statement marked TESTED is an evaluation, not a proof.

**How to read.** Each move is: a *question* a reader has a reason to ask at that point; a stop
line; then the *move*, what it buys, the example, the Lean declarations, and tags.
A cold reviewer covers everything below the stop line, writes an attempt, then reads on
(`REVIEW_PACKET.md`). The text of a move is word for word the same in `PATH_THREE_SLIDE.md` and
`PATH_FREE_SIXES.md` unless the two proofs differ there, so `diff` shows the differences.

**Tags** mark everything a newcomer cannot derive from what came before:
**[CHOICE]** one of several possibilities (with the alternatives and the reason);
**[CONSTANT]** a number or formula that must be looked up;
**[EXCEPTION]** a rule that applies only in some cases;
**[HIDDEN]** work that the sentence hides (with its size in the Lean proof).

Words: N = 2n. *Track O* = the odd exponents, *track V* = the even exponents. A *domino* is two
neighbours on a track (difference 2 on O, 4 on V). Lean's names for the same things are given in
the Lean line (A-run = fold, C-run = slide, R1…R4, W = gaps, ε, ι, θ, zv, h = flags).

---

## Move 1 — The puzzle

**Question.** What exactly is asked, and what would count as an answer?

*— stop: write your own attempt before reading on —*

**Move.** Let N = 2n. Use every number 1, …, N exactly once to write n powers a^b; put some of
them on the left and the rest on the right; the two products must be equal. An answer for one n
is the two lists of pairs (a, b). The theorem is an answer for every n ≥ 3.

**What it buys.** A precise target: an equation between two integers that anyone can check.

**n = 39.** 78 numbers, 39 powers. The two products reached at the end of this path have 1282 digits.

**Lean.** `Solution`, `PowerProductConjecture` (`PowerProducts.lean`, the immutable specification).

**Tags.** none.

---

## Move 2 — One prime at a time

**Question.** Two enormous products should be equal. How can that be controlled without multiplying them out?

*— stop: write your own attempt before reading on —*

**Move.** Two numbers are equal exactly when every prime occurs in them equally often. Write each
base as a = k·2^j with k odd. The power a^b then contains every odd prime of k exactly b times as
often as k does, and the prime 2 exactly j·b times. Put the bases with the same odd part k in one
*column*: k, 2k, 4k, … If, in every column, the exponents on the left add up to the same number
as the exponents on the right (the *signed sum* of the column is zero), then every odd prime
occurs equally often on both sides — whatever k is.

**What it buys.** All odd primes are settled at once, and the only fact about numbers used in the whole
proof has been used. From here on everything is additive: signed sums of exponents.

**n = 39.** Column 13 is 13, 26, 52. The solution will hold 13^25 and 52^41 on one side and 26^66 on
the other: 25 + 41 = 66, so the prime 13 occurs 66 times on each side.

**Lean.** `column`, `oddCols`, `columns_perm` (`LN/Columns.lean`); the reduction is inside
`solution_of_columns` (`LN/Columns.lean`) through `Tile.toPiece_valid` (`LN/TileFrame.lean`).

**Tags.**

- **[CHOICE]** balancing every column separately is sufficient, not necessary (a solution
may balance an odd prime across columns: by exhaustive search no solution for n = 5 or n = 7 has
this form, `n/COLD.md`). Chosen because it removes the odd primes uniformly.

---

## Move 3 — Who is a base?

**Question.** Which numbers should be bases and which exponents?

*— stop: write your own attempt before reading on —*

**Move.** A column with signed sum zero needs at least three members: one exponent is not zero,
and two different exponents do not cancel. So a number can be a base only if its column holds at
least three bases. Take the simplest rule that respects this: a column is used in full if it has
at least three members up to N (that is, 4k ≤ N), and not at all otherwise.
*Bases*: the numbers whose odd part is at most N/4.
*Exponents*: all the others — the odd numbers above N/4 (track O, step 2) and the numbers
≡ 2 (mod 4) above N/2 (track V, step 4). Track V is exactly the doubles of the lower part S of
track O, where S = the odd numbers between N/4 and N/2.

**What it buys.** The roles are fixed before any pairing is chosen, and the exponents are two arithmetic
progressions.

**n = 39.** Columns 1 (1, 2, 4, …, 64), 3 (3, 6, 12, 24, 48), 5, 7, 9 (four members each) and
11, 13, 15, 17, 19 (three members each). Track O = 21, 23, …, 77 (29 numbers); track
V = 42, 46, …, 78 (10 numbers); S = 21, …, 39 (10 numbers) and V = 2·S.

**Lean.** `isBase`, `frameBases`, `frameExps`, `mem_frameBases`, `mem_frameExps`,
`bases_exps_perm` (`LN/Columns.lean`); the tracks: `sigma`, `tau`, `vzero`,
`frameExps_perm_chains` (`LN/Chains.lean`), `vzero_eq` (`Slide/CoverLin.lean`).

**Tags.**

- **[CHOICE]** all-or-nothing by columns of height ≥ 3 (alternatives: use part of a
column; let a number of a tall column be an exponent — Move 5 does that for one number).
- **MISSING** "a zero-sum column needs at least three members, hence this rule": motivation
only. Lean proves that the rule works, not that it is forced.

---

## Move 4 — Does the count come out?

**Question.** A solution needs n bases and n exponents. Does the rule of Move 3 give half and half?

*— stop: write your own attempt before reading on —*

**Move.** Count the bases. Their number minus n is 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).
So the split is exact in two classes, one base short for n ≡ 1 and one base over for n ≡ 2
(mod 4).

**What it buys.** Half and half for free, and a precise list of what must be repaired: in two of four
classes one number must change its role.

**n = 39.** 39 ≡ 3 (mod 4): 7 + 5 + 4·3 + 3·5 = 39 bases and 29 + 10 = 39 exponents. Exact.

**Lean.** `card_bases_mod4`, `card_frameExps`, `card_frameBases'` (`LN/Counting.lean`).

**Tags.**

- **[HIDDEN]** a closed-form count of two progressions with floor functions, then four
cases of n mod 4 (`LN/Counting.lean`, 160 lines).

---

## Move 5 — Give or take one

**Question.** What can absorb a number that has no partner — and what changes role when the count is
off by one?

*— stop: write your own attempt before reading on —*

**Move.** The base 1 is special: 1^z = 1 whatever z is. So the cell 1 is kept out of all
zero-sum groups and receives one exponent z that nothing else wants (the *loose exponent*; which
one it is, is settled in Move 15). Three gadgets repair the count:
* n ≡ 1 (mod 4), one base short: an odd square p² that would be an exponent becomes a base, in
  the self-balancing pair (p²)^e = p^(2e); the cell p leaves its column (Move 16).
* n ≡ 2 (mod 8), one base over: the number 1 becomes an exponent, in the zero-sum group
  1 + (N − 2) = N − 1; there is no loose exponent.
* n ≡ 6 (mod 8), one base over: the top power of two 2^t becomes the exponent of 1, as 1^(2^t);
  it is the loose exponent.

**What it buys.** The numbers of bases and exponents that remain for the zero-sum groups agree in every class.

**n = 39.** No gadget (39 ≡ 3 mod 4): all three are **inactive at n = 39**. The cell 1 will carry
the loose exponent: 1^77. Kernel-checked close-ups: the square pair at n = 81, 81^51 = 9^102
(`Example/Slide81.lean`, `Example/Free6_81.lean`); the group 1 + (N − 2) = N − 1 at n = 130,
1 + 258 = 259 as 65^1 · 260^258 against 130^259 (`Example/Slide130.lean`; three-slide version
only — the gadget is the same Lean definition in both versions); 1^(2^t) at n = 78, 1^128
(`Example/Slide78.lean`), and at n = 54, 1^64 (`Example/Free6_54.lean`).

**Lean.** `Piece`, `Piece.loose`, `Piece.square`, `Piece.loose_valid`, `Piece.square_valid`
(`LN/TileFrame.lean`); `start`, `use`, `Params.pieces`, `Params.oneTriple` (`Slide/Layout.lean`);
the count with the gadgets: `BoardSpec`, `board_obl` (`Slide/Spec.lean`, `Slide/Board.lean`),
`hcount_loose03`, `hcount_square1`, `hcount_nil2`, `hcount_loose2` (`LN/Board.lean`).

**Tags.**

- **[CHOICE]** the cell 1 is always kept out, also in classes where every exponent could
go into a group (alternative: decide by class); chosen for uniformity.
- **[EXCEPTION]** the square pair (p²)^e = p^(2e), n ≡ 1 (mod 4).
- **[EXCEPTION]** the group 1 + (N − 2) = N − 1, n ≡ 2 (mod 8).
- **[EXCEPTION]** 1^(2^t), n ≡ 6 (mod 8).
- **[CONSTANT]** the class n ≡ 2 (mod 4) splits by n mod 8 (2 or 6); the reason is a
parity that only appears in Move 15.
- **[HIDDEN]** the board count with the gadgets, four cases (`board_obl`, 88 + 124 lines).

---

## Move 6 — The prime 2 is a torque

**Question.** Zero sums in the columns settle the odd primes. What about the prime 2?

*— stop: write your own attempt before reading on —*

**Move.** The base k·2^j with exponent e contains the prime 2 exactly j·e times. So on a column the
exponent at level j counts j times: the column is a lever, the exponents are weights (left side
+, right side −), and the prime 2 balances exactly when the total *torque* Σ j·(±e) over all
columns is zero. Take a group of exponents on consecutive cells of one column whose signed sum
is zero — a *tile*. Moving a tile up one level adds its signed sum, that is 0, to its torque: the
torque D of a tile does not depend on where it sits. Exchanging the two sides of a tile changes D
into −D.

**What it buys.** The puzzle becomes: cover the cells of the columns by tiles so that the D add up to 0.
And because D ignores the position, it splits into three independent tasks — *cut* the exponents
into tiles, *stack* the tiles on the columns, *balance* the D by choosing sides.

**n = 39.** The tile of Move 2 on column 13, written from the bottom: 25 (+), 66 (−), 41 (+). Its
torque is 0·25 − 1·66 + 2·41 = 16, on this column or on any other.

**Lean.** `ssum`, `wsum`, `wsum_shift`, `Tile`, `Tile.D`, `Tile.toPiece_valid`,
`Tile.toPiece_excess`, `solution_of_tiling` (`LN/TileFrame.lean`); `solution_of_columns`
(`LN/Columns.lean`); `flipB`, `wsum_flipB` (`LN/Balance.lean`).

**Tags.** none.

---

## Move 7 — Stack: which shapes are needed?

**Question.** The columns have different heights. Which tile sizes fill a column exactly?

*— stop: write your own attempt before reading on —*

**Move.** The smallest tile has three members (a *triple* a + b = c); a *quad* a + b = c + d has
four. Fill a column of usable height L with quads and one *head tile* for the remainder of L
modulo 4: nothing (L ≡ 0), a tile of five (L ≡ 1), a tile of six (L ≡ 2), a triple (L ≡ 3).
The shopping list is then: F fives, H sixes, m − F triples, and quads for the rest, where m, F, H
are the numbers of columns whose usable height is odd, ≡ 1, ≡ 2 (mod 4).

**What it buys.** A list that depends only on the heights modulo 4.

**n = 39.** Usable heights: column 1 has 6 (the cell 1 is kept out): a six. Column 3 has 5: a five.
Columns 5, 7, 9 have 4: one quad each. Columns 11 to 19 have 3: a triple each.
So m = 6, F = 1, H = 1: five triples, one five, one six, three quads.

**Lean.** `headLen`, `packing` (`LN/Balance.lean`); `headOf`, `classCount`, `sum_use`
(`LN/Inventory.lean`); `Params.m`, `Params.F`, `Params.H`, `params` (`Slide/Layout.lean`);
`PackSpec`, `pack_obl` (`Slide/Pack.lean`); `CountSpec`, `count_obl` (`Slide/Main.lean`,
`Slide/Count.lean`).

**Tags.**

- **[CHOICE]** a five and a six as single tiles (alternatives: two triples for 6, three
for 9); chosen because triples will turn out to be the scarce tile (Move 9).
- **[HIDDEN]** how many columns there are of each kind: F ≈ N/60, H ≈ N/120,
m − F ≈ N/15, each up to an error of order log N with explicit constants (`count_obl`; Lemma C3,
`Slide/Count.lean`, 292 lines). Needed in Move 19.
- **[HIDDEN]** every usable height is at least 3, also for the columns that lose a cell
(column 1; column p, which needs 8p ≤ N) (`pack_obl`, 57 lines).

---

## Move 8 — The free tile: dominoes and quads

**Question.** Which tiles are cheap — available anywhere on the tracks, in any number?

*— stop: write your own attempt before reading on —*

**Move.** Two neighbours on a track form a *domino* (difference 2 on track O, 4 on track V).
Two dominoes of the same length form a quad: x + (y + d) = (x + d) + y (written on a column
x, x + d, y, y + d with signs +, −, −, +; torque D = y − x + 2d). So any stretch of
consecutive exponents with an even number of members is cut into dominoes, and dominoes of equal
length pair up into quads, wherever the stretch lies.

**What it buys.** Quads need no design, only stretches of even length. All the design effort can go into
the tiles that are not free.

**n = 39.** The stretch 33, 35, 37, 39 of track O is two dominoes, and the quad 33 + 39 = 35 + 37.

**Lean.** `pairBlock`, `pairBlock_ssum`, `pairUp`, `pairUp_spec`, `run`, `run_dominoes` (`LN/Closure.lean`).

**Tags.** none.

---

## Move 9 — The rigid tile: triples by a fold and a slide

**Question.** Every column of odd height needs a triple (or a five). Which exponents can form a triple
a + b = c, and how can many triples be made at once?

*— stop: write your own attempt before reading on —*

**Move.** Parity decides the type: a triple has exactly one even member v and two odd ones (two
even exponents add up to a multiple of 4, which is not an exponent). The even exponents are only
|S| ≈ N/8 in number, and about N/12 triples are needed: track V is the bottleneck, each of its
members can serve once.
Two motions make triples in bulk out of progressions:
* the *fold*: s + v = b with s going up by 2 while v goes down by 4; then b goes down by 2;
* the *slide*: s′ + b′ = v′ with s′ and b′ both going up by 2; then v′ goes up by 4.
Each family occupies three stretches of consecutive track members. On a column a fold triple is
written, from the bottom, s, b, v (signs +, −, +), torque D = v − s; a slide triple s′, v′, b′,
torque D = b′ − s′, the same for all of them. The layout: the fold takes
its s from the bottom of track O (a of them) and its v from the bottom of track V; the slide
takes its s′ right after (c of them), its b′ from the odd numbers just above N/2, and its sums v′
are the top of track V.

**What it buys.** All rigid tiles come from two one-line rules, their members fill a few solid blocks of
the tracks, and what is left over is a few gaps.

**n = 39.** Fold (a = 2): 21 + 46 = 67 and 23 + 42 = 65. Slide (c = 4): 25 + 41 = 66, 27 + 43 = 70,
29 + 45 = 74, 31 + 47 = 78.

**Lean.** `tripleBlock`, `tripleBlock_ssum`, `aPairs`, `aTriples`, `aTriples_exps`, `cTriples`,
`cTriples_exps` (`LN/Families.lean`); `Params.aRest`, `Params.cRun`, `Params.cS0`, `Params.cB0`,
`Params.sF`, `Params.vF` (`Slide/Layout.lean`).

**Tags.**

- **[CHOICE]** two families (alternatives: one family — a single slide misses the demand
by a rounding error, tested in `n/COLD.md` Q8; or other pairs of families, U's UNIFY.md §1.5).
- **[CHOICE]** where the two families sit: fold at the bottom of both tracks, slide right
after it on O and at the top of V.
- **MISSING** that a triple of exponents has exactly one even member, and the bottleneck count
"N/8 available, N/12 needed": motivation, not a Lean statement.
- **MISSING** that one family alone cannot work: tested only (`n/COLD.md` Q8); no Lean
statement.

---

## Move 10 — How many from each family?

**Question.** The fold makes a triples, the slide c. What fixes a and c?

*— stop: write your own attempt before reading on —*

**Move.** Two requirements. First the demand: a + c = m (one per column of odd usable height;
one less in the class where the gadget 1 + (N − 2) = N − 1 supplies a triple). Second the top of
track V: the slide's sums must end exactly at the top of V, so that V has no remainder above
them. The slide's first sum is fixed by where s′ and b′ start, so its last sum is fixed by c;
counting track V from bottom to top gives a + 2c + h = |S| (plus small corrections ε, ι in the
classes with a gadget), where h ∈ {0, 1} says whether b′ starts at the first or the second odd
number above N/2. Hence c = |S| − m − h (− ε − ι) and a = m − c (− ι). The bit h is free; it is
chosen in Move 14.

**What it buys.** Both numbers follow from counts the reader already has, up to one free bit.

**n = 39.** |S| = 10, m = 6, no gadget, h = 0: a + c = 6 and a + 2c = 10, so c = 4 and a = 2.
(The corrections ε, ι and the bit h are **inactive at n = 39**; close-up with h = 1: Move 14.)

**Lean.** `Params.S`, `Params.ε`, `Params.ι`, `Params.h`, `Params.c`, `Params.a`
(`Slide/Layout.lean`); the subtractions are honest: `honest_c`, `honest_a`
(`Slide/Position.lean`); the slide ends at the top of V: `vChain6` (`Free6/Cover.lean`).

**Tags.**

- **[CHOICE]** the slide ends exactly at the top of V (so that V has one gap, between the
two families).

---

## Move 11 — Fives

**Question.** F columns need a tile of five. How can a five be made from what is already there?

*— stop: write your own attempt before reading on —*

**Move.** Stretch a triple by a pair: from s + v = b and two exponents x, x + 4,
s + v + (x + 4) = (b + 4) + x. So the first F triples of the fold take b + 4 in place of b — their
block of b's is pushed up by two steps of track O — and each takes one pair of difference 4 from
the gaps (a domino of track V, or two odd exponents 4 apart). Pushing the block opens a gap of
exactly two members below it, a domino. On its column a five is written, from the bottom,
s, b + 4, v, x + 4, x (signs +, −, +, +, −); its torque is D = v − s − x + 8.

**What it buys.** Fives need no new design: one recipe, one pair of difference 4 each.

**n = 39.** F = 1: the fold triple 21 + 46 = 67 becomes the five 21 + 46 + (x + 4) = 71 + x; its pair
{x, x + 4} is handed out in Move 17. The gap that opens is the domino {67, 69}.

**Lean.** `fiveBlock`, `aFives`, `aFives_spec`, `aFives_exps` (`LN/Families.lean`);
`Params.fives`, `Params.domStart` (`Slide/Layout.lean`).

**Tags.**

- **[CHOICE]** stretching by 4 (alternative: by 2 with a short domino, which leaves a
gap of one member).
- **[CHOICE]** the fives are the first F triples of the fold.

---

## Move 12 — Sixes

**Question.** H columns need a tile of six. How can a six be made?

*— stop: write your own attempt before reading on —*

**Move.** No block has to be set aside. A six is three dominoes, one long against two short:
from a pair {w, w + 4} and two short dominoes {x, x + 2}, {x + 4, x + 6},
(w + 4) + x + (x + 4) = w + (x + 2) + (x + 6). Dominoes are what the gaps are cut into anyway
(Move 8), so the sixes are served after the gaps have been cut, in Move 17: each takes one pair
of difference 4 and one block of four consecutive odd exponents. On its column a six is written,
from the bottom, x, x + 2, w + 4, w, x + 6, x + 4 (signs +, −, +, −, −, +); its torque is
D = 2 − w.

**What it buys.** No block, no identity beyond 4 = 2 + 2, no extra bit: the six is the sibling of the
five (five = triple + one pair; six = one pair + two short dominoes).

**n = 39.** H = 1: the six will be 62 + 33 + 37 = 58 + 35 + 39, from the pair {58, 62} and the block
33, 35, 37, 39 (Move 17). (Here the pair is a domino of track V. A six of six odd numbers, its
pair cut from a block, is the kernel-checked close-up n = 54: 53 + 63 + 67 = 49 + 65 + 69,
`Example/Free6_54.lean`.)

**Lean.** `freeSix`, `sixes`, `sixPairs`, `sixBlocks` (`Free6/Layout.lean`); `freeSix_ssum`,
`freeSix_D`, `freeSix_exps`, `sixes_exps` (`Free6/Balance.lean`).

**Tags.**

- **[CHOICE]** the two short dominoes of a six are adjacent (a block of four
consecutive odd exponents), although any two would do.

---

## Move 13 — The gaps

**Question.** The rigid tiles occupy solid blocks of the two tracks. What is left over, and what must
be true of it?

*— stop: write your own attempt before reading on —*

**Move.** Read the tracks from bottom to top. Track O: fold s | slide s′ | **gap R1** |
slide b′ | **gap R23** | fold b | **domino** | fives' b + 4 | **gap R4**
(up to the top N − 1). Track V: fold v | **gap W** | slide v′. By Move 8 a gap turns into
dominoes, hence into quads, as soon as it has an even number of members. So the one thing to
arrange is: *every gap is even.* Five gaps.

**What it buys.** Cutting the exponents into tiles is reduced to a handful of parities.

**n = 39.** Track O: 21, 23 | 25–31 | R1 = 33–39 | 41–47 | R23 = 49–63 |
65 | 67, 69 | 71 | R4 = 73, 75 | 77. Track V: 42, 46 |
W = 50, 54, 58, 62 | 66–78.

**Lean.** `Params.r1Start`, `r1Len`, `domStart`, `r4Start`, `r4Len` (`Slide/Layout.lean`);
`r23Start`, `r23Len`, `wLen` (`Free6/Layout.lean`); the tracks are these blocks in this order:
`oChain6` (14 blocks), `vChain6` (8 blocks) (`Free6/Cover.lean`).

**Tags.** none.

---

## Move 14 — One-step shifts make the gaps even

**Question.** The lengths of the gaps are what they are. What freedom is there to change a parity?

*— stop: write your own attempt before reading on —*

**Move.** A boundary between a block and a gap moves by one member when a count changes by
one. Two such shifts are available, one bit each.
* (h): start the slide's b′ one step higher. Then c drops by one and a grows by one (Move 10), and
  gap R1 has c + 2h members (+ 2ι). Choose h so that c is even — odd in the class with the
  square, whose gap R1 loses one member to it (Move 16). Then R23 is even automatically: it has
  σ − 1 − 3c − 2h (− ε − 2ι) members, and σ is odd.
* (top): the top member N − 1 of track O stays in R4 or leaves it (Move 15).

**What it buys.** Every gap of track O below the top is even, by one bit.

**n = 39.** |S| + m = 16 is even, so h = 0 and c = 4: R1 has 4 members, R23 has
21 − 1 − 12 = 8. Shift (h) is **inactive at n = 39**. Kernel-checked close-up with h = 1:
n = 81 (`Example/Free6_81.lean`): |S| + m = 21 + 12 is odd, so h = 1 and c = 7 (odd: the class
with the square); R1 = 67, …, 83 has 7 + 2 = 9 members, one of them the square; R23 = 99, …, 129
has 41 − 1 − 21 − 2 − 1 = 16.

**Lean.** `Params.h` (`Slide/Layout.lean`); `r1_par`, `r23_len`, `r23_par`
(`Free6/Parity.lean`); fields `r1`, `r23` of `Parity6` (`Free6/Spec.lean`).

**Tags.**

- **[CHOICE]** the bit h = (|S| + m + ι) mod 2.

---

## Move 15 — The loose exponent

**Question.** Move 5 promised one exponent for the cell 1. Which one? And what about the top gap R4 of
track O and the gap W of track V?

*— stop: write your own attempt before reading on —*

**Move.** A tile has signed sum zero, so it contains an even number of odd exponents: on each
track the parity is not negotiable. In the classes where the loose exponent comes from the tracks,
exactly one of the two top gaps — R4 with the top N − 1, or W — is odd, and it gives up its top
member. The rule, by n mod 8:
* n ≡ 1, 4, 7: N − 1 leaves R4 and is the loose exponent z;
* n ≡ 0, 3, 5: the top member of W leaves W and is z;
* n ≡ 2: N − 1 leaves R4 for the gadget 1 + (N − 2) = N − 1; nothing is loose;
* n ≡ 6: nothing leaves; the loose exponent is 2^t (Move 5).

**What it buys.** R4 and W are even, and the cell 1 is filled.

**n = 39.** 39 ≡ 7 (mod 8): z = 77 = N − 1; R4 = 73, 75; W keeps all its members. The other three
lines of the rule are **inactive at n = 39**. Kernel-checked close-ups: the top of W is loose at
n = 80, z = 134 (`Example/Slide80.lean`, three-slide version; z is the same Lean definition in
both versions); n ≡ 2 at n = 130 (`Example/Slide130.lean`); n ≡ 6 at n = 78, 1^128
(`Example/Slide78.lean`) and n = 54, 1^64 (`Example/Free6_54.lean`).

**Lean.** `Params.θ`, `Params.zv`, `Params.z`, `Params.pieces` (`Slide/Layout.lean`);
`r4_par`, `w_par` (`Free6/Parity.lean`), `Params.Facts` (`Slide/Parity.lean`); fields `r4`, `w`
of `Parity6` (`Free6/Spec.lean`); `extras_perm` (`Slide/Cover.lean`).

**Tags.**

- **[EXCEPTION]** which exponent is loose: a rule by n mod 8.
- **[CONSTANT]** the residue sets {1, 2, 4, 7} (N − 1 leaves R4) and {0, 3, 5} (top of W leaves).
- **[HIDDEN]** the parity of W needs the parity of m, which comes from counting all the
cells of the board: 3(m − F) + 5F + 6H + 4·(number of quads) = number of covered cells
(`Params.Facts.hcnt`, `facts_of`, `w_par`).
- **MISSING** the principle "the loose exponent is the top of the odd top gap" (CL's laws L2,
L3) is not a Lean statement: Lean has the table by n mod 8 and proves the two parities from
it.

---

## Move 16 — The square and its hole

**Question.** For n ≡ 1 (mod 4) an odd square p² must become a base (Move 5). Which square, which
exponents, and what happens to the hole it leaves in its gap?

*— stop: write your own attempt before reading on —*

**Move.** Take p = the largest odd number with p² ≤ n. Then p² lies in gap R1, between the two
blocks of the slide. The pair is (p²)^e = p^(2e) with e the first member of track O above the
fold's s (so 2e is the first member of track V above the fold's v; the slide's s′ and the next
block of track V start one step higher); the cell p leaves column p, which starts one level
higher. Gap R1 then has an odd number of members and a hole at p². If an
even number of members lies below the hole, both sides are even. If an odd number, the two
neighbours p² − 2 and p² + 2 are a ready-made pair of difference 4 (the *hole pair*), and the rest
is even on both sides.

**What it buys.** The count is repaired by one self-balancing pair, and the hole costs nothing: its
neighbours are a pair that a five can use.

**n = 39.** **Inactive at n = 39** (39 ≡ 3 mod 4). Kernel-checked close-up n = 81
(`Example/Slide81.lean`, `Example/Free6_81.lean`): p = 9, the pair 81^51 = 9^102 (the fold's s
are 41, …, 49 and its v are 82, …, 98); gap R1 = 67, …, 83 with the hole 81; seven members lie
below the hole, so {79, 83} is the hole pair and 67, …, 77 are three dominoes. The other case
(an even number below the hole, no hole pair) has no kernel-checked close-up; by the rules it
occurs at n = 93 (TESTED).

**Lean.** `sqp`, `sqp_spec`, `Params.e`, `Params.sq`, `Params.holeOff`, `Params.r1Pieces`,
`Params.holePairs` (`Slide/Layout.lean`); `Piece.square_valid` (`LN/TileFrame.lean`);
`hole_even`, `hole_odd` (`Slide/CoverRuns.lean`); `hole_facts`, `r1_exps`
(`Free6/Cover.lean`); `sqs_perm` (`Slide/Cover.lean`); `square_mem_R1`, `pos_P1`
(`Slide/Position.lean`), field `sq` of `Position6`.

**Tags.**

- **[EXCEPTION]** the hole pair, used when an odd number of members lies below the hole.
- **[CHOICE]** p = the largest odd number with p² ≤ n (any odd square inside R1 would do).
- **[CHOICE]** e = the first odd exponent above the fold's s.
- **[HIDDEN]** that p² lies in R1: R1 must be longer than the distance between
consecutive odd squares, c ≥ 2p + 3 (`pos_P1`, `square_mem_R1`).

---

## Move 17 — Cut the gaps and serve the tiles

**Question.** All gaps are even. Is cutting them into dominoes enough? Who gets which domino?

*— stop: write your own attempt before reading on —*

**Move.** Cut every gap into dominoes from its bottom. On track O keep two consecutive
dominoes of one gap together as a *block* of four consecutive odd exponents (the coins of
Move 21); a gap with an odd number of dominoes leaves one over, and the left-over dominoes pair
up into quads. On track V the dominoes of W, and the hole pair, are the ready-made pairs of
difference 4.
The fives and the sixes need F + H pairs of difference 4: ready-made pairs first. If there are
not enough, a block x, x + 2, x + 4, x + 6 is *re-cut* into the two pairs {x, x + 4},
{x + 2, x + 6}, lowest blocks first. The fives take the first F pairs, the sixes the next H, and
each six also takes one of the lowest H blocks that were not re-cut. The ready-made pairs that
remain pair up into quads.
For this pairing-up to come out, the number of dominoes of track O must be even. When it is odd,
one mixed quad repairs it, the *window quad*: the bottom domino {w, w + 4} of W together with two
odd exponents at the same distance on either side of its centre, taken from the middle of gap
R23 — {w + 1, w + 3} if an even number of members of R23 lies below w, else {w − 1, w + 5}.

**What it buys.** Every exponent is in a tile; the shopping list of Move 7 is served; and the quads that
are blocks of four consecutive odd exponents are set aside as the *bank*.

**n = 39.** Track O: R1 = {33, 35}, {37, 39} (a block); R23 = {49, 51}, {53, 55} (a block),
{57, 59}, {61, 63} (a block); the domino {67, 69}; R4 = {73, 75}. Eight dominoes: even, no window
quad. The two left-over dominoes give the quad 67 + 75 = 69 + 73. Track V: W = {50, 54}, {58, 62}.
The five takes {50, 54}: 21 + 46 + 54 = 71 + 50. The six takes {58, 62} and the lowest block:
62 + 33 + 37 = 58 + 35 + 39. No re-cut. Bank: the blocks at 49 and at 57.
Window quad and re-cut are **inactive at n = 39**. Kernel-checked close-up for both: n = 54
(`Example/Free6_54.lean`): window quad {78, 82} with {79, 81} (eight members of R23 lie below
78); the block 47, 49, 51, 53 is re-cut into {47, 51} for a five and {49, 53} for the six. The
other form of the window quad has no kernel-checked close-up; it occurs at n = 130
({186, 190} with {185, 191}; TESTED, `n/data/lean_dump_n130.txt`).

**Lean.** `Os`, `Vs`, `apA`, `left2`, `pairs4`, `recuts`, `d4`, `fivePairs`, `sixPairs`,
`sixBlocks`, `bank`, `Qrest`, `Qa`, `oDom0`, `win`, `q`, `windowBlock`, `r23Pieces`, `wPieces`
(`Free6/Layout.lean`); `closure_explicit` (`LN/ClosureExplicit.lean`), `recut_perm`,
`apBlocks_spec` (`LN/Closure.lean`), `closure6` (`Free6/Balance.lean`); `even_Os`, `even_pairs`,
`r23w_exps`, `free_exps`, `window_e`, `window_o` (`Free6/Cover.lean`); `winLA0`, `winLA1`
(`LN/LayoutBlocks.lean`); `quads_par`, `qa_k6` (`Free6/Parity.lean`) with `quads_final`
(`Slide/Parity.lean`), field `quads` of `Parity6`; `length_d4`, `length_sixPairs`,
`length_sixBlocks` (`Free6/Main.lean`).

**Tags.**

- **[EXCEPTION]** the window quad, used when the number of dominoes of track O is odd.
- **[EXCEPTION]** its two forms (distance 1 or 3 from the centre), by the parity of the
number of members of R23 below w.
- **[EXCEPTION]** the re-cut, used when the ready-made pairs do not suffice.
- **[CHOICE]** the order of service: ready-made pairs first, lowest blocks re-cut
first, fives before sixes, sixes take the lowest blocks that are left.
- **[HIDDEN]** "when the dominoes of track O are even in number, so are the pairs
left after the fives and sixes": the number of free exponents is ≡ 2(F + H) (mod 4), a count of
the whole board split into the 16 classes of n mod 16 (`quads_final`, `qa_k6`, `quads_par`).
- **MISSING** that a mixed quad cannot be avoided when the dominoes of track O are odd in
number: the invariant behind it is in Lean (`typeLaw`, `quad_odd_even`, `LN/Closure.lean`) but
is not used by the proof, which only needs that the window quad works.

---

## Move 18 — Everything exactly once

**Question.** Is every exponent now in exactly one tile or gadget, and does every tile have a cell?

*— stop: write your own attempt before reading on —*

**Move.** Add up. The blocks of Move 13 are the two tracks, in order. Each solid block is the
set of members of one family; each gap is its dominoes, with the hole and the window taken out;
the gadgets take the loose exponent, the square with its two exponents, the numbers 1, N − 2,
N − 1, or 2^t. The inventory has exactly m − F triples, F fives and H sixes; the number of quads
is then forced, because cells and exponents are equal in number (Moves 4, 5).

**What it buys.** The task *cut* is done: one inventory of tiles that uses every exponent exactly once.

**n = 39.** Five triples, one five, one six, three quads and the gadget 1^77:
15 + 5 + 6 + 12 + 1 = 39 exponents for 38 cells and the cell 1.

**Lean.** `CoverSpec6` (`Free6/Spec.lean`); `cover_obl6`, `cover_spec6`, `lin6_of`,
`oChain6`, `vChain6`, `cover_core`, `cover_of_exps'` (`Free6/Cover.lean`); `extras_perm`
(`Slide/Cover.lean`); `cover_of_exps` (`Slide/CoverCells.lean`); `length_T3`, `length_T5`,
`length_T6` (`Free6/Main.lean`); the number of quads: inside `solution_of_inventory`
(`LN/Inventory.lean`).

**Tags.**

- **[HIDDEN]** the bookkeeping: 14 + 8 blocks, every one a list identity
(`Free6/Cover.lean`, 459 lines, on top of `Slide/CoverRuns`, `CoverCells` (288 lines) and part
of `CoverLin`).

---

## Move 19 — Is there room?

**Question.** The layout wrote the blocks one after another on each track. Do they really come in this
order, without overlap, for every n?

*— stop: write your own attempt before reading on —*

**Move.** That takes inequalities between the counts — nine of them: the slide is not
empty; the fold has a triple besides the fives; gap R23 starts below the bottom of W; R23 has
room above it for the window quad; gap R4 has length ≥ 0; W has at least 2H + 2 members (more
than this proof needs, kept from the three-slide layout); the square lies in R1; there are enough pairs for the fives and sixes; there are H blocks for the
sixes besides the re-cut ones. All follow from the sizes: |S| ≈ N/8 and
m ≈ N/12 give a ≈ c ≈ N/24, while F ≈ N/60 and H ≈ N/120, all with errors of order log N. So
each inequality holds with a margin proportional to N, once N is large enough. Lean proves them
for n ≥ 4096.

**What it buys.** The layout is legitimate for every large n.

**n = 39.** All of them hold at n = 39 (by evaluation; the general proof of them starts at 4096).
39 is the smallest n at which the exact rules of this path produce a solution: kernel-checked
for the deterministic pipeline (`Example/MinimalSlide.lean`, `Example/MinimalFree6.lean` on
`exp/example-lean`: for every 3 ≤ n ≤ 38 the computed tiling fails — the blocks collide or a gap
is odd, except at n = 22, and in free sixes n = 32, where only the balance fails).

**Lean.** `Position6` (9 fields), `PositionSpec6` (`Free6/Spec.lean`); `position_obl6`,
`pos_r23`, `pos_room`, `pairs_enough`, `blocks_enough` (`Free6/Position.lean`, 161 lines) on
top of `PosBase`, `base_params`, `pos_P1`, `pos_P2`, `pos_P6`, `pos_r4`, `square_mem_R1`
(`Slide/Position.lean`); from `CountSpec`, `count_obl` (Move 7); `Slide.n₀`
(`Slide/Spec.lean`).

**Tags.**

- **[HIDDEN]** nine inequalities, each a linear estimate with explicit margins.
- **[CONSTANT]** the threshold n ≥ 4096.
- **MISSING** the true range of the rules: they produce a solution for every n ≥ 438 that was
evaluated (all of 438, …, 4095 here; spot checks beyond in the Lean READMEs) and for some smaller
n; Lean states and proves n ≥ 4096 only.

---

## Move 20 — Stack

**Question.** The inventory has the right number of tiles of each size. Which tile goes on which column?

*— stop: write your own attempt before reading on —*

**Move.** Any. Go through the columns in increasing order; each takes its head tile (by its usable
height modulo 4, Move 7) from the front of the list of triples, fives or sixes, then quads from
the front of the list of quads. Since the torque of a tile ignores its position (Move 6), nothing
else has to be checked.

**What it buys.** The task *stack* is done, with no condition at all.

**n = 39.** Column 1 (cells 2, …, 64): the six. Column 3: the five. Columns 5, 7, 9: the quad
{67, 69, 73, 75}, the block at 49, the block at 57. Columns 11, …, 19: the triples 23 + 42 = 65,
25 + 41 = 66, 27 + 43 = 70, 29 + 45 = 74, 31 + 47 = 78.

**Lean.** `assign`, `assign_spec`, `solution_of_inventory` (`LN/Inventory.lean`); at n = 39:
`placement_eq` (EX's example file).

**Tags.** none.

---

## Move 21 — Balance: a scale and a purse

**Question.** Each tile can be turned over, D becoming −D. How can the D be made to add up to zero?

*— stop: write your own attempt before reading on —*

**Move.** *The scale.* Sort the tiles by |D|, largest first, and put each one against the running
total (on the minus side when the total is 0 or more, else on the plus side). If every |D| is at most B plus the sum of all later ones, the total ends within B of zero.
*The purse.* A block x, x + 2, x + 4, x + 6 is the quad x + (x + 6) = (x + 2) + (x + 4), and
according to the order of its members on the column its D is 0, ±6, ±8 or ±10 — a *coin*
(orders x + 2, x, x + 6, x + 4 for 0; x + 4, x, x + 6, x + 2 for 6; x, x + 2, x + 4, x + 6 for 8;
x, x + 4, x + 2, x + 6 for 10; the outer pair {x, x + 6} on one side). With
K ≥ 2 coins every even amount up to 10K can be paid exactly. So keep the bank's blocks out of the
scale, run the scale on all other tiles with B = 10K, and pay the remainder in coins.
*The parity.* Coins pay even amounts only, so the D of the other tiles must add up to an even
number. If they do not, one triple — the first fold triple that is not a five — is written on its
column in another order: (s, b, v) has D = v − s, which is odd, and (b, v, s) has D = v + 2s.
*Why the scale works.* No tile has |D| above 3N. The c slide triples all have the same small
D = 4(c + h + ι), at most 10K, and together with the purse they reach 3N: they are the small
change that keeps the scale's condition true.

**What it buys.** The task *balance* is done: the prime 2 cancels, and with Move 2 so does every prime.

**n = 39.** The fold triple (23, 65, 42) has D = 19 and the total is even: no change of order —
**inactive at n = 39** in this version. (The three-slide example at n = 39 shows it; in free
sixes it first occurs at n = 68, and at n = 78 the triple 47 + 94 = 141 is written (141, 94, 47);
TESTED, no kernel-checked free-sixes close-up.) The scale, largest first: 56 (six), 19,
17 (five), 16, 16, 16, 16 (slide), 10 (quad); running totals −56, −37, −20, −4, +12, −4, +12, +2.
The purse owes −2 and pays it with two coins: +6 (the block at 49 written 53, 49, 55, 51) and −8
(the block at 57 written 57, 59, 61, 63, turned over). Total 0.
(At this small n the general proof's sufficient condition `hsmall` with its bound 6n is false —
it is a large-n bound — but the scale's own condition holds: with the bound max |D| = 56 all 17
hypotheses of the general theorem hold, `general_route` in `Example/Free6_39.lean`.)

**Lean.** `greedy`, `apOrders`, `apOrders_spec`, `apOrders_D`, `coin`, `bank_two`, `bank`,
`balance_blocks` (`LN/Balance.lean`); `sortByD`, `greedy_of_sorted`,
`solution_of_inventory_unsorted` (`LN/Greedy.lean`); `triple_parity_switch` and the bounds
`tripleBlock_absD`, … (`LN/DBounds.lean`); `switch` (`Free6/Layout.lean`), `Params.M`
(`Slide/Layout.lean`); `hpar6`, `Fl_good`, `hM6`, `hsmall6`, `balance6`, `solution_of_free6`
(`Free6/Balance.lean`), `cRun_D` (`Slide/Balance.lean`); `BankSpec6` (`Free6/Spec.lean`),
`bank_numeric`, `bank_obl6` (`Free6/Position.lean`). The sides as functions, mirroring these
existence proofs: `greedySigns`, `orientB`, `bankTwo`, `bankCoins`, `apOrderFor`, `chosen`
(`Example/Basic.lean`, `exp/example-lean`); at n = 39: `Fs_eq`, `signs_eq`, `running_eq`,
`residual_eq`, `coins_eq`, `bankQuads_eq`, `final_eq`, `general_route`
(`Example/Free6_39.lean`).

**Tags.**

- **[CONSTANT]** the coin values 0, ±6, ±8, ±10.
- **[CONSTANT]** the bounds |D| ≤ 3N for every tile and 10K for the purse.
- **[EXCEPTION]** the change of order of one triple when the total is odd.
- **[CHOICE]** which triple changes order (the first fold triple after the fives).
- **[CHOICE]** the order in which the members of each tile are written on its column
(Moves 9, 11, 12, 17); it fixes D, and any order with |D| ≤ 3N would do.
- **[HIDDEN]** the three numeric conditions of the purse: K ≥ 2, 4(c + h + ι) ≤ 10K,
3N ≤ 10K + 4c(c + h + ι) (`bank_obl6`).
- **[HIDDEN]** |D| ≤ 3N, checked for each of 7 written-out tile forms (two triples, the
five, the six, the pair quad, two window quads) (`Fl_good`).

---

## Move 22 — Small n

**Question.** Room was proved for n ≥ 4096. What about 3 ≤ n ≤ 4095?

*— stop: write your own attempt before reading on —*

**Move.** One explicit solution for each n, checked by the Lean kernel (certificates taken
over from the earlier computer-assisted proof; they are not produced by this construction).
Evaluating the Lean definitions shows how much of this is really needed: the rules of this path
produce a solution for 3989 of the 4093 values, and fail for 104 values, the largest being
437.

**What it buys.** The statement for every n ≥ 3.

**n = 39.** In the general theorem n = 39 is covered by a certificate, which is a different solution
from the one built on this path (the one built on this path is kernel-checked separately,
`example_main`). Agent EX's sweep of the whole pipeline over 3 ≤ n ≤ 500 agrees with the count
above (392 values pass in the three-slide version, 394 in free sixes; it also counts n = 56 of
the three-slide version, where a purse of one coin happens to suffice).

**Lean.** `solution_of_le_4099` and the range lemmas before it (`PowerProductsFree6.lean`);
`Certs/` (4560 files, 294 MB of Lean source) and `PowerProducts/Certificates/`.

**Tags.**

- **[HIDDEN]** 4093 certificates for 3 ≤ n ≤ 4095 (294 MB of Lean source).
- **MISSING** the count of small n for which the rules already work is an evaluation
(`n/data/lean_rules_work_3_4095.txt`), not a Lean statement.

---

## Move 23 — The theorem

**Question.** What has been proved, exactly?

*— stop: write your own attempt before reading on —*

**Move.** For every n ≥ 3 the numbers 1, …, 2n can be arranged as the puzzle asks: for n ≥ 4096
by Moves 2 to 21, for smaller n by the certificates of Move 22.

**What it buys.** Friedman's conjecture.

**n = 39.** The solution built on this path:

1^77 · 2^33 · 6^71 · 8^62 · 10^69 · 11^23 · 13^25 · 14^49 · 15^27 · 18^59 · 19^31 · 20^73 · 28^55 · 34^74 · 36^61 · 44^42 · 48^50 · 52^41 · 60^43 · 64^37 · 76^47

=

3^21 · 4^35 · 5^67 · 7^53 · 9^57 · 12^46 · 16^58 · 17^29 · 22^65 · 24^54 · 26^66 · 30^70 · 32^39 · 38^78 · 40^75 · 56^51 · 68^45 · 72^63

(1282 digits; every number 1, …, 78 once. Kernel-checked: `lhs_eq`, `rhs_eq`, `solution`, `example_main` in `Example/Free6_39.lean`.)

**Lean.** `solution_of_specs6`, `free6_theorem`, `free6_of_obligations` (`Free6/Main.lean`);
`free6_solutions` (`Free6/Final.lean`); `power_products_free6 : PowerProductConjecture`
(`PowerProductsFree6.lean`); axioms: propext, Classical.choice, Quot.sound (`Free6/README.md`;
master `LEAN_MAP.md` records the full audit at 2307610).

**Tags.** none.

---

## What n = 39 does not show

Kernel-checked close-ups are files of `exp/example-lean` @ 8814d8d (each with its own
`example_main`); TESTED = evaluation only.

| mechanism | move | inactive at n = 39 because | kernel-checked close-up |
|---|---|---|---|
| the three gadgets: square pair, 1 + (N − 2) = N − 1, 1^(2^t) | 5 | 39 ≡ 3 (mod 4) | n = 81 (81^51 = 9^102); n = 130 in the three-slide version only (free sixes: TESTED); n = 54 (1^64) |
| shift (h) | 10, 14 | \|S\| + m is even | n = 81 |
| a six of six odd numbers (its pair cut from a block) | 12, 17 | the six gets a domino of track V | n = 54 |
| loose exponent = top of W; no loose exponent; loose exponent 2^t | 15 | 39 ≡ 7 (mod 8) | n = 80 (z = 134) and n = 130 in the three-slide version only (free sixes: TESTED); n = 54 |
| the square's hole and the hole pair | 16 | no square | n = 81 (hole 81, hole pair {79, 83}); the case without hole pair: none (n = 93, TESTED) |
| window quad | 17 | eight dominoes on track O, an even number | n = 54 (form {w + 1, w + 3}); the form {w − 1, w + 5}: none (n = 130, TESTED) |
| re-cut | 17 | two ready-made pairs for one five and one six | n = 54 |
| change of order of one triple | 21 | the total is already even | none in free sixes (first at n = 68, TESTED); the three-slide example at n = 39 shows the mechanism |

---

## Tally of this path

23 moves; [CHOICE] 16, [CONSTANT] 5, [EXCEPTION] 9, [HIDDEN] 12; MISSING Lean links 7.
