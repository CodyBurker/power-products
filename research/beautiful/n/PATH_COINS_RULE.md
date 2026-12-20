# PATH_COINS_RULE — coins, crumbs, change: the discovery path of the verified proof

**What this is.** A proof of the Power Products conjecture told as a sequence of moves, from the
bare puzzle to the theorem. Every rule of the construction and every obligation of the proof
appears in some move. The proof is verified in Lean:
`PowerProducts.power_products_coins_notes : PowerProductConjecture` (branch `exp/fc-lean` @ 87324ff;
the general part is `CoinsN.rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`, the cases
3 ≤ n ≤ 4095 are certificates). The Lean definitions are the authority for every rule stated here
(`CoinsN/Layout.lean`, `Coins/Layout.lean`, `FC/Shed.lean`, `FC/Crumbs.lean`, `CoinsN/Change.lean`);
each move names the declarations that state it. No sign is found by search: every side is given by
a rule.

**How to read.** Each move is a *question* a reader has reason to ask, a stop line (cover the rest,
write your own attempt, then read on), the *move*, what it buys, the example, the Lean names, and
tags. **[CHOICE]** one of several possibilities that would all work; **[CONSTANT]** a number, formula
or table that has to be looked up; **[EXCEPTION]** a rule used for some n and not for others;
**[HIDDEN]** work a sentence states and the text does not do (with its size in Lean); **MISSING** a
claim of necessity, motivation or range with no Lean statement behind it.

**Examples.** n = 11 (the smallest) and n = 39 are kernel-checked instances of the general rule
(`rule_11`, `rule_39` in `CoinsN/Small.lean`; also `rule_14`, `rule_37`, `rule_181`). The
intermediate numbers quoted for n = 39 were computed by hand from the definitions.

**Words.** N = 2n. Ladder **O** = the odd numbers in (N/4, N] (bottom σ). Ladder **V** = the doubles
of the odd numbers in (N/4, N/2] (bottom 2σ, top 2τ). A *domino* = two neighbours on a ladder
(difference 2 on O, 4 on V). A *coin* = two consecutive dominoes of one ladder (four consecutive
members). A *crumb* = an exponent alone on a cell 2^j of column 1. d = #cells − #exponents.

---

## Move 1 — The puzzle

**Question.** What exactly is asked?

*— stop —*

**Move.** Use every number 1, …, N exactly once to write n powers a^b; put some on the left, the rest
on the right; the two products must be equal. The theorem: this is possible for every n ≥ 3.

**n = 11.** 1^14 · 3^7 · 4^15 · 8^21 · 10^22 · 12^11 = 2^17 · 5^9 · 6^18 · 16^19 · 20^13.

**Lean.** `Solution`, `PowerProductConjecture` (`PowerProducts.lean`).

**Tags.** none.

---

## Move 2 — One prime at a time

**Question.** How can two enormous products be compared without multiplying them out?

*— stop —*

**Move.** Two numbers are equal when every prime occurs equally often. Write a base as k·2^j, k odd,
and put the bases with the same odd part k in one *column* k, 2k, 4k, … If in every column the
exponents on the left add up to the same as those on the right, every odd prime cancels. Column 1
(the powers of two) contains no odd prime: it needs no such condition.

**n = 11.** Column 3: 3^7 · 12^11 on the left, 6^18 on the right: 7 + 11 = 18.

**Lean.** `column`, `oddCols`, `solution_of_columns` (`LN/Columns.lean`); `oddCols_eq` (`FC/Crumbs.lean`).

**Tags.**
- **[CHOICE]** balancing each column separately (sufficient, not necessary).

---

## Move 3 — Who is a base?

**Question.** Which numbers should be bases and which exponents?

*— stop —*

**Move.** A zero-sum column needs at least three members. Take a column in full if it has at least
three members up to N (4k ≤ N), otherwise not at all. Bases: the numbers whose odd part is at most
N/4. Exponents: all others — they are exactly the two ladders O and V.

**n = 39.** O = 21, 23, …, 77; V = 42, 46, …, 78. Columns 1 (seven cells 1, …, 64), 3 (five),
5, 7, 9 (four), 11, …, 19 (three).

**Lean.** `isBase`, `frameBases`, `frameExps` (`LN/Columns.lean`); `sigma`, `tau` (`LN/Chains.lean`).

**Tags.**
- **[CHOICE]** all-or-nothing by columns of height ≥ 3.
- **MISSING** "a zero-sum column needs three members, hence this rule": motivation; Lean proves that
  the rule works, not that it is forced.

---

## Move 4 — Does the count come out?

**Question.** Are there n bases and n exponents?

*— stop —*

**Move.** #bases − n = d, with d = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).

**Lean.** `card_frame` (`FC/Crumbs.lean`), from `card_bases_mod4` (`LN/Counting.lean`).

**Tags.**
- **[HIDDEN]** the count of bases: closed forms of two progressions, four cases of n mod 4 (160 lines).

---

## Move 5 — The prime 2 is a torque

**Question.** Zero sums in the columns settle the odd primes. What about the prime 2?

*— stop —*

**Move.** The base k·2^j with exponent e contains the prime 2 exactly j·e times. So a column is a
lever: the exponent on level j counts j times, left +, right −, and the prime 2 balances when the
total *torque* is 0. A *tile* is a group of exponents on consecutive cells of one column with signed
sum zero; moving it up a level adds its signed sum, 0, to its torque: the torque D of a tile does not
depend on where it sits, and turning it over (exchanging its sides) changes D into −D. A single
exponent e on the cell 2^j of column 1 is allowed too (column 1 needs no zero sum); its torque is
± j·e.

**What it buys.** Three independent tasks: *cut* the exponents into tiles, *stack* them on the
columns, *balance* the torques by choosing sides.

**Lean.** `Tile`, `Tile.D`, `wsum_shift`, `solution_of_tiling` (`LN/TileFrame.lean`);
`scrumbPiece` (`CoinsN/Frame.lean`).

**Tags.** none.

---

## Move 6 — The free column

**Question.** Column 1 needs no zero sum. What is it good for?

*— stop —*

**Move.** Tile the columns k ≥ 3 with zero-sum tiles; every exponent left over — a *crumb* — goes
to column 1, one per cell: the largest on the cell 1, the next on 2, then 4, …; crumbs on even
levels on the left, on odd levels on the right. The rest of column 1 takes quads.

**What it buys.** Whatever refuses to fit has a place to go.

**n = 39.** Seven crumbs (Move 14) 78, 59, 57, 50, 46, 42, 31 on 1, 2, …, 64 (column 1 is full);
their torque is 0 − 59 + 114 − 150 + 184 − 210 + 186 = 65.

**Lean.** `scrumbPiece`, `scrumbs`, `storque`, `storque_bounds` (`CoinsN/Frame.lean`);
`CoinsN.cr` (`CoinsN/Layout.lean`).

**Tags.**
- **[CHOICE]** column 1 takes the leftovers, one per cell (alternative: tile column 1 like the
  others).
- **[CHOICE]** the order: the largest crumb on the cell 1.
- **[CHOICE]** the sides alternate with the level.

---

## Move 7 — Give or take one

**Question.** The count is off by d (Move 4). What changes role?

*— stop —*

**Move.**
* d = +1: the top cell 2^t of column 1 is an exponent: it is a crumb.
* d = −1: the square pair (p²)^σ = p^(2σ), with p² the largest odd square below N and σ the bottom
  of O (so 2σ is the bottom of V): p² becomes a base, the cell p leaves its column (which starts at
  2p), the ladders start one step higher (a₀ = σ + 2, b₀ = 2a₀), and p² is cut out of the free run
  that contains it (Move 13).

**n = 37** (`rule_37`). 49^19 = 7^38. **n = 14** (`rule_14`): 16 = 2^t is a crumb.

**Lean.** `FC.up`, `FC.dn`, `FC.start`, `FC.use`, `FC.squarePieces`, `Piece.square_valid`;
`Coins.root`, `Params.a0` (`Coins/Layout.lean`); `cut`, `CoinsN.crRaw` (`CoinsN/Layout.lean`).

**Tags.**
- **[EXCEPTION]** the square pair, d = −1.
- **[EXCEPTION]** 2^t is a crumb, d = +1.
- **[CHOICE]** p² = the largest odd square below N (any free odd square above the fives would do).
- **[CHOICE]** the exponent σ (any free odd e with 2e free would do).

---

## Move 8 — Which shapes, how many?

**Question.** Which tiles do the columns k ≥ 3 ask for?

*— stop —*

**Move.** A column of usable height L takes quads and one *head tile* for L mod 4: nothing, a five,
a six, a triple. **T, F, H** = the numbers of columns k ≥ 3 that need a triple, five, six. Column 1
asks for nothing: what is left of it after the crumbs is a multiple of 4 (Move 15).

**n = 39.** T = 5 (columns 11–19), F = 1 (column 3), H = 0.

**Lean.** `FC.use3`, `FC.cols3`, `classCount`, `Params.T`, `Params.F`, `Params.H`;
`CountSpec`, `count_obl` (`Coins/Count.lean`).

**Tags.**
- **[CHOICE]** a five and a six as single tiles.
- **[HIDDEN]** T ≈ N/15, F ≈ N/60, H ≈ N/120 with errors of order log N (369 lines).

---

## Move 9 — The free tiles

**Question.** Which tiles cost nothing?

*— stop —*

**Move.** Two dominoes of one ladder with the same difference are a quad: x + (y + d) = (x + d) + y.
A *coin* — x, x + d, x + 2d, x + 3d, two consecutive dominoes — is a quad that can be written in an
order of torque 0; an O-coin (d = 2) also has orders of torque ±6, ±8, ±10. Two dominoes far apart
are a *domino quad*, written in the order of torque x + 2d − y.

**n = 11.** The coin 15, 17, 19, 21 on the cells 2, 4, 8, 16 as 2^17 · 16^19 against 4^15 · 8^21:
torque 1·15 + 2·21 − 0·17 − 3·19 = 0.

**Lean.** `apBlock`, `apOrders_D` (`LN/`); `dqB`, `v4`, `CoinsN.Qc`, `CoinsN.vcoinsR`
(`CoinsN/Layout.lean`); `coinB`, `q0`, `q6`, `q8`, `q10` (`CoinsN/Change.lean`).

**Tags.** none (the coin orders are tagged in Move 21).

---

## Move 10 — The triples: one slide

**Question.** T columns need a triple a + b = c. Can one motion make them all?

*— stop —*

**Move.** xᵢ + yᵢ = wᵢ with xᵢ = a₀ + 2i (from the bottom of O), yᵢ = xᵢ + Δ, wᵢ = b₀ + Δ + 4i
(i < T): two steps of 2 make a step of 4. Δ is the least multiple of 4 that is ≥ 2T (the y's above
the x's; the w's on V). Written x, w, y from the bottom (signs +, −, +), every triple has torque Δ.

**n = 39.** Δ = 12: 21 + 33 = 54, 23 + 35 = 58, …, 29 + 41 = 70.

**Lean.** `Params.Δ`, `Params.x`, `Params.y`, `Params.tri` (`Coins/Layout.lean`); `tripleBlock`
(`LN/Families.lean`).

**Tags.**
- **[CHOICE]** one family, the slide, at the bottom of both ladders.
- **[CHOICE]** Δ, the least possible offset (any larger multiple of 4 works). When T is odd one
  member lies between the x's and the y's; it is a run of length 1, hence a crumb (Move 14).

---

## Move 11 — The fives

**Question.** F columns need a five.

*— stop —*

**Move.** aᵢ + bᵢ + cᵢ = dᵢ + wᵢ (three steps of 2 against a step of 2 and a step of 4): three runs
a, b, c of length F on O directly above the y's, the w's on V directly above the triples' w's; the
d's are then a run on O, a distance Δ above the c's. Written a, d, b, w, c from the bottom.

**n = 39.** 43 + 45 + 47 = 61 + 74; torque −5.

**Lean.** `fiveB`, `Params.E`, `Params.om`, `Params.de`, `Params.five` (`Coins/Layout.lean`).

**Tags.**
- **[CHOICE]** the shape (three O-runs against an O-run and a V-run).
- **[CHOICE]** the place (above the y's and the triples' w's).

---

## Move 12 — The sixes

**Question.** H columns need a six.

*— stop —*

**Move.** A V-domino against two O-dominoes (a step of 4 equals two steps of 2):
{b₀ + 8j, b₀ + 8j + 4} against {X − 4j, X − 4j + 2} and {X − 4H − 4j, X − 4H − 4j + 2}, X = de − 4
(j < H). The V-dominoes fill V from its bottom; the O-dominoes fill the 4H members just below the
d's. Its torque w + x + y − 8 is the same for all sixes.

**n = 39.** H = 0: no six. **n = 181** (`rule_181`) has sixes.

**Lean.** `sixB`, `Params.six` (`Coins/Layout.lean`); `six_D` (`CoinsN/Balance.lean`).

**Tags.**
- **[CHOICE]** the shape (one V-domino against two O-dominoes 4H apart).
- **[CHOICE]** the place (bottom of V; just below the d's).

---

## Move 13 — The free runs

**Question.** What is left on the two ladders?

*— stop —*

**Move.** From the bottom. O: x · gap · y · a, b, c · gap · six O-dominoes · d · top. V: six
V-dominoes · gap · w of the triples · w of the fives · top. A *free run* is a maximal stretch of
consecutive free members of one ladder (empty gaps vanish, touching gaps join). For d = −1, p² is
cut out of its run, which leaves two runs.

**n = 39.** O: **31** | **49–59** | **63–77**. V: **42, 46, 50** | **78**.
**n = 11.** O: the gaps 15, 17 and 19, 21 touch (no five, no six between them): one run 15–21.

**Lean.** `Os3`, `cut`, `join`, `merge`, `CoinsN.Os`, `CoinsN.Vs` (`CoinsN/Layout.lean`);
`Coins.Params.Vs`; `merge_members`, `Os_eq` (`CoinsN/Cover.lean`).

**Tags.** none (the lengths follow from the earlier moves).

---

## Move 14 — Pair up; the odd one out goes to column 1

**Question.** The free runs have any lengths. How are they tiled?

*— stop —*

**Move.** One rule, at two levels.
* *Level 1.* Cut every free run from the bottom into coins; what is left is at most three members:
  two of them are a domino, a third is a crumb.
* *Level 2.* The left-over dominoes of one ladder pair up into domino quads, in order; if their
  number is odd, the last one is split into two crumbs.
So there are at most ten crumbs.

**n = 39.** O: 31 is a crumb; 49–55 a coin, {57, 59} left over; 63–69 and 71–77 coins. V: {42, 46}
left over, 50 a crumb; 78 a crumb. Level 2: one left-over domino on each ladder, both split.
Crumbs 31, 50, 78, 57, 59, 42, 46.

**Lean.** `pairs`, `oddOut`, `pairs_append_oddOut`, `run_shed`, `orun_shed`, `topOf`, `apO`, `left2`,
`tops` (`FC/Shed.lean`); `vstarts`, `vleftover`, `bank`, `vbank`, `oleft`, `vleft`, `crRaw`
(`CoinsN/Layout.lean`); `vrun_perm`, `closureN`, `length_cr_le` (`CoinsN/Cover.lean`).

**Tags.**
- **[EXCEPTION]** level 1: a run of odd length gives a crumb (and one of length ≡ 2, 3 mod 4 a
  left-over domino) — a condition on the length of each run.
- **[EXCEPTION]** level 2: an odd number of left-over dominoes on a ladder gives two crumbs.
- **[CHOICE]** cut from the bottom, pair in order (cutting from the top works as well).

---

## Move 15 — Do the crumbs fit?

**Question.** Column 1 has t + 1 cells. Is there room, and is the rest a multiple of 4?

*— stop —*

**Move.** Every tile uses as many exponents as cells, the columns k ≥ 3 are filled exactly, and the
count of Move 4 is absorbed by Move 7; so the cells of column 1 not taken by crumbs number a multiple
of 4, for every n. There are at most ten crumbs and t + 1 ≥ 13 cells.

**n = 39.** Seven crumbs, seven cells: the rest is 0.

**Lean.** `use_one_quads`, `use_one_mod4`, `board_count` (`FC/Crumbs.lean`); `Tray`
(`CoinsN/Frame.lean`); `room_of_le` (`FC/Crumbs.lean`).

**Tags.**
- **[HIDDEN]** the board count with the crumbs, one statement for all d and any number of crumbs.
- **[HIDDEN]** every usable height ≥ 3 (column p: 8p ≤ N) and ≤ 10 crumbs fit in column 1.

---

## Move 16 — Everything exactly once

**Question.** Is every exponent in exactly one tile, crumb or pair?

*— stop —*

**Move.** The ladders are the blocks of Move 13 in this order; every free run is its coins, its
left-over domino and its crumb; the square takes p², σ, 2σ; 2^t is a crumb.

**Lean.** `CoverN`, `cover_n` (`CoinsN/Cover.lean`), on `Coins.cover_spec` (`Coins/Cover.lean`).

**Tags.**
- **[HIDDEN]** the bookkeeping: two chains of segments, interleaved runs of the sixes, the cut runs
  (`Coins/Cover.lean` 380 lines, `FC/Shed.lean` 363, `CoinsN/Cover.lean`).

---

## Move 17 — Is there room?

**Question.** Do the blocks of Move 13 come in this order without overlap?

*— stop —*

**Move.** The fives' w end at or below the top of V; the d's end below the top of O, and below p²
when d = −1; the sixes' O-dominoes fit (8H ≤ Δ); T ≥ 1; for d = −1, p is odd, ≥ 3, 4p ≤ n. All
follow from T ≈ N/15, F ≈ N/60, H ≈ N/120; the first is tight (slack about N/127). Lean proves them
for n ≥ 4096.

**Lean.** `Position`, `position_obl`, `ksq`, `root_spec` (`Coins/Position.lean`); `k_room`,
`k_room_sq` (`Coins/Room.lean`).

**Tags.**
- **[HIDDEN]** the square's window and its place.
- **[HIDDEN]** four linear inequalities with explicit margins.
- **[CONSTANT]** the threshold n ≥ 4096.
- **MISSING** "the first inequality is tight because one slide uses almost all of V": a measurement.

---

## Move 18 — Stack

**Question.** Which tile goes on which column?

*— stop —*

**Move.** Any: each column k ≥ 3 takes its head tile, then quads; column 1 the crumbs, then quads.
Torques do not depend on the place (Move 5).

**Lean.** `assign`, `solution_of_inventory` (`LN/Inventory.lean`); `solution_of_inventory_orders`,
`solution_of_orders` (`CoinsN/Frame.lean`).

**Tags.** none.

---

## Move 19 — Fixed sides: families cancel

**Question.** How should the tiles be turned so that most torques cancel without looking?

*— stop —*

**Move.** Along a family the torques change linearly, so alternate the sides.
* Triples: all torque Δ; sides + − + − …: they cancel in pairs.
* Sixes: all the same torque; + − …
* Fives: torque A − 2i; sides + − − + in fours: (A) − (A − 2) − (A − 4) + (A − 6) = 0.
* Domino quads (at most three): + − …; coins: the order of torque 0.
* Crumbs: as in Move 6.
What is left, R₀, is Δ·(T mod 2) plus at most three fives, one six, three domino quads and the
crumbs: |R₀| ≤ Δ + 39N + 14 (the switched triple of Move 20 included).

**n = 39.** Triples + − + − +: +12. Five: −5. Crumbs: +65. R₀ = 72.

**Lean.** `fivesR`, `sixesR`, `dqs`, `dquadsR`, `vcoinsR`, `rest`, `R0` (`CoinsN/Layout.lean`);
`foursome`, `alt_const` (`CoinsN/Signs.lean`); `five_step`, `six_D`, `fives_abs`, `sixes_abs`,
`length_dqs_le`, `dquads_abs` (`CoinsN/Balance.lean`); `storque_bounds` (`CoinsN/Frame.lean`).

**Tags.**
- **[CHOICE]** the sign patterns (+ −, + − − +; any balanced pattern would do with other bounds).
- **[CHOICE]** the order of the members of each tile on its column (fixes every torque).
- **[HIDDEN]** the remainder bound |R₁| ≤ Δ + 39N + 14: five estimates (fives 6N + 2, sixes 3N,
  domino quads 3(N + 4), crumbs −25N … 20N, the switched triple 2N).

---

## Move 20 — Parity, notes, change

**Question.** R₀ is left. How is it paid exactly?

*— stop —*

**Move.**
* *Parity.* Everything below moves the total by even amounts. If R₀ is odd, the last triple is
  written w, x, y (torque x + 2y, odd) instead, on the side that lowers |R₀|. R₁ = the total after
  that.
* *Notes.* Every triple has torque Δ, so turning one over moves the total by 2Δ. round(|R₁|/2Δ) =
  ⌊(|R₁| + Δ)/2Δ⌋ triples of the heavier side change side — the first ones of that side. At most Δ
  is left, and it is even.
* *Change.* The rest r is paid by the first O-coins: |r| = 10a + b with coins of torque 10 (a of
  them) and, for b = 2, 4, 6, 8: (8, −6), (10, −6), (6), (8); the signs opposite to r.

**What it buys.** Every side is now given; the total torque is 0, and with Move 2 every prime cancels.

**n = 39.** R₀ = 72 is even: no switch. ⌊(72 + 12)/24⌋ = 3 notes: the three triples on the plus side
turn over; 72 − 3·24 = 0; no change needed.

**Lean.** `sw`, `swSide`, `m`, `C`, `R1`, `triplesR`, `coinsR`, `LR` (`CoinsN/Layout.lean`);
`noteSign`, `notesK`, `afterNotes`, `afterNotes_le`, `notesR`, `NotesFit`, `change`, `pay`,
`changeR`, `change_small`, `notes_and_change` (`CoinsN/Change.lean`); `notesFit_of_lt`
(`CoinsN/Signs.lean`); `fits` (`CoinsN/Balance.lean`); `solution_of_rule` (`CoinsN/Main.lean`).

**Tags.**
- **[EXCEPTION]** the switch: the last triple in another order when R₀ is odd.
- **[CHOICE]** which triple switches (the last).
- **[CHOICE]** which notes change side (the first of the heavier side).
- **[CONSTANT]** the change table: 10s, then 8 − 6, 10 − 6, 6, 8 (the coin orders of torque 6, 8, 10).
- **[CONSTANT]** the bounds: Δ + 39N + 14 for the remainder, T·Δ ≥ 45N, Δ + 20 ≤ 10·#coins.
- **[HIDDEN]** enough coins: Δ + 20 ≤ 10·#coins, hence the change (≤ Δ/10 + 2 coins) is paid.
- **[HIDDEN]** enough notes: T·Δ ≥ 45N gives |R₁| < (T − 1)·Δ, so the heavier side has the notes.
- **MISSING** "the switch cannot be avoided by arranging column 1": tested, not a Lean statement.

---

## Move 21 — Small n

**Question.** The room was proved for n ≥ 4096. What about 3 ≤ n ≤ 4095?

*— stop —*

**Move.** One explicit solution per n, kernel-checked; these certificates are not produced by this
construction. The rules themselves work for every n ∈ [181, 1200] and for 129 of the 178 values 3 ≤ n ≤ 180
(n = 11 the smallest), tested by exact check; five instances are kernel-checked.

**Lean.** `PowerProductsCoinsNotes.lean` (`power_products_coins_notes`); `Certs/`;
`rule_11`, `rule_14`, `rule_37`, `rule_39`, `rule_181` (`CoinsN/Small.lean`).

**Tags.**
- **[HIDDEN]** 4093 certificates for 3 ≤ n ≤ 4095.
- **MISSING** the range of the rules ("from 181"): an evaluation, not a Lean statement.

---

## Move 22 — The theorem

**Move.** For every n ≥ 3 the numbers 1, …, 2n can be arranged as the puzzle asks: for n ≥ 4096 by
Moves 2–20, for smaller n by Move 21.

**Lean.** `solution_of_rule` (`CoinsN/Main.lean`), `rule_solutions` (`CoinsN/Final.lean`),
`power_products_coins_notes`.

**Tags.** none.

---

## Tally of this path

22 moves; [CHOICE] 19, [CONSTANT] 3, [EXCEPTION] 5, [HIDDEN] 11; MISSING 4.
