# PATH_COINS — the discovery path of the verified "coins, crumbs, change" proof (Agent N2)

**Derived from the verified Lean proof** `Coins.coins_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)`
and `PowerProducts.power_products_coins : PowerProductConjecture` at `exp/fc-lean` @ 9facc66
(`Coins/`, the generic `FC/Frame`, `FC/Crumbs`, `FC/Shed`, `FC/Greedy`, and `LN/`).
The Lean definitions are the authority for every rule stated here (`Coins/Layout.lean`,
`FC/Shed.lean`, `FC/Crumbs.lean`); each move names the declarations that state it.
Status of the root theorem (from `Coins/README.md`): `coins_solutions` is LEAN
(`scripts/check_coins.sh --closed`); `power_products_coins` (certificates for n ≤ 4095) was
checked **with direct `lean` only**, not yet with `check_coins.sh --full`.

**Same format and rules as `PATH_FREE_SIXES.md`**; tags by `TALLY_METHOD.md` §1–3. Where the
designer's paper text (`k6/CANDIDATE_COINS.md` §2 on `exp/adj6-k-coins`) and the Lean
definitions differ, the move says so under **Paper ≠ Lean**. The Lean is what is counted.

**Worked example.** There is **no kernel-checked example produced by the Lean definitions of
`Coins/`.** K's LEAN examples `ck11`, `ck14`, `ck37`, `ck39` (`k6/lean/CoinExamples.lean`) are
solutions from K's *paper* builder (`coins_fc.py`, notes and change), checked by `decide`. I
evaluated `Coins/Layout.lean` **by hand** at n = 39 (the baseline's example) and n = 11; the numbers
below marked *(hand)* are that evaluation, not run and not kernel-checked. Both n = 11 and n = 39
**fail a hypothesis of the verified frame theorem** (n = 11: fewer than two coins, `hK`; n = 39:
column 1 is full, `FC.Room` wants three more cells), so neither is an instance of the verified
theorem — they show the *layout*, not the verified pipeline. Per `Coins/README.md` the Lean layout
passes every hypothesis for every tested n ≥ 463, and its solution is exactly right for every tested
n ≥ 399 (TESTED, 181..1200 and 476 values ≥ 4096); no n ≤ 180 was evaluated on the Lean
definitions. A kernel-checked example from `Coins.params` (M4a recheck) is still to be made.

Words: N = 2n; ladder O = odd numbers in (N/4, N] (bottom σ); ladder V = the doubles of the odd
numbers in (N/4, N/2] (bottom 2σ, top 2τ); a *domino* = two neighbours on a ladder (difference 2
on O, 4 on V); a *coin* = four consecutive members of O (two dominoes, `apBlock`); a *crumb* = an
exponent alone on a cell 2^j of column 1; d = #cells − #exponents ∈ {−1, 0, +1}.
Lean's names: `dn` = [d = −1], `up` = [d = +1], `a0`, `b0`, `Δ`, `E`, `om`, `de`, `top`, `Os`,
`Vs`, `bank`, `dquads`, `cr`, `switch`.

---

## Move 1 — The puzzle

**Question.** What exactly is asked?

*— stop —*

**Move.** As in `PATH_FREE_SIXES.md` Move 1 (word for word).

**Lean.** `Solution`, `PowerProductConjecture` (`PowerProducts.lean`).

**Tags.** none.

---

## Move 2 — One prime at a time

**Question.** How can two enormous products be compared without multiplying them out?

*— stop —*

**Move.** As in Free Sixes Move 2: columns k, 2k, 4k, …; zero signed sum in a column settles every
odd prime of k. **New remark:** column 1 (the powers of two) contains no odd prime, so it is the one
column that needs no zero sum (used in Move 6).

**Lean.** `column`, `oddCols`, `solution_of_columns` (`LN/Columns.lean`); `oddCols_eq : oddCols N = 1 :: cols3 N` (`FC/Crumbs.lean`).

**Tags.**
- **[CHOICE]** balancing every column separately (as baseline CH1).

---

## Move 3 — Who is a base?

**Question.** Which numbers are bases, which exponents?

*— stop —*

**Move.** As in Free Sixes Move 3: a column m ≥ 3 is used in full iff 4m ≤ N; bases = numbers with
odd part ≤ N/4; exponents = ladders O and V. Column 1 is a column like the others for this rule.

**n = 39** *(hand)*. O = 21, …, 77 (29); V = 42, 46, …, 78 (10); columns 3 (five cells), 5, 7, 9
(four), 11, …, 19 (three), column 1 = 1, …, 64 (seven).

**Lean.** `isBase`, `frameBases`, `frameExps` (`LN/Columns.lean`); `sigma`, `tau` (`LN/Chains.lean`).

**Tags.**
- **[CHOICE]** all-or-nothing by columns of height ≥ 3 (baseline CH2).
- **MISSING** "a zero-sum column needs three members, hence this rule" (baseline MI1).

---

## Move 4 — Does the count come out?

**Question.** Are there n bases and n exponents?

*— stop —*

**Move.** #bases − n = d with d = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4). One statement:
#bases + [d = −1] = n + [d = +1].

**Lean.** `card_frame` (`FC/Crumbs.lean`), which is proved from `card_bases_mod4`
(`LN/Counting.lean`) by four cases of n mod 4.

**Tags.**
- **[HIDDEN]** H1 the count of bases: closed-form counts of two progressions, four cases of n mod 4
  (`card_bases_mod4`, 160 lines, inherited).

---

## Move 5 — The prime 2 is a torque

**Question.** What about the prime 2?

*— stop —*

**Move.** As in Free Sixes Move 6 (word for word): a tile has torque D independent of its position;
turning it over gives −D; *cut, stack, balance* are independent. A single exponent e on the cell
2^j of column 1 is a *piece* with excess j·e (it is not a tile: its signed sum is e, which is
harmless because column 1 has no odd prime).

**Lean.** `Tile`, `Tile.D`, `wsum_shift`, `solution_of_tiling` (`LN/TileFrame.lean`);
`crumbPiece`, `crumbPiece_valid`, `crumbPiece_excess` (`FC/Crumbs.lean`).

**Tags.** none.

---

## Move 6 — The free column

**Question.** Column 1 needs no zero sum (Move 2). What can it be used for?

*— stop —*

**Move.** Tile the columns m ≥ 3 with zero-sum tiles; whatever exponents are left over —
*crumbs* — go to column 1, one per cell, on the cells 1, 2, 4, … with the **largest crumb on the
cell 1** (sorted decreasingly); the rest of column 1 takes quads. A crumb on 2^j adds j·e to the
torque. Every crumb is on the **left** side (Lean: `crumbPiece` has the exponent on the left);
their total torque is a fixed offset for the balance (Move 19).

**What it buys.** Every parity problem of the layout can be dumped: there is no loose exponent,
no rule by n mod 8, no h, no window quad, no hole pair.

**n = 39** *(hand)*. Seven crumbs (Move 14): 78, 59, 57, 50, 46, 42, 31 on 1, 2, …, 64 —
column 1 is **full**, which the verified frame does not allow (Move 15).

**Lean.** `crumbs`, `crumbs_valid`, `crumbs_excess`, `torque` (`FC/Crumbs.lean`);
`Params.cr` (`mergeSort`, largest first) (`Coins/Layout.lean`).

**Paper ≠ Lean.** K: crumbs on *alternating* sides. Lean: all on one side, as one offset. This
is what costs the nine small n (README: `hE` fails at 186, …, 398).

**Tags.**
- **[CHOICE]** column 1 takes the leftovers, one exponent per cell (alternatives: tile column 1
  like the others and keep the cell 1 out — the baseline; use column 1 only for some classes).
  Replaces baseline CH3.
- **[CHOICE]** the order of the crumbs on column 1: largest on the cell 1 (alternatives: any order,
  `FC.torque_le` does not depend on it).
- **[CHOICE]** the crumbs all on one side, as a fixed offset of the scale (alternatives: on the
  scale individually — C's builder; alternating — K's paper).

---

## Move 7 — Give or take one

**Question.** The count is off by d (Move 4). What changes role?

*— stop —*

**Move.**
* d = +1 (n ≡ 2 mod 4): the top cell 2^t of column 1 is an exponent, and it is simply a crumb.
* d = −1 (n ≡ 1 mod 4): the square (p²)^σ = p^(2σ), with p² = the largest odd square below N and σ
  the bottom of O (so 2σ is the bottom of V); the cell p leaves column p (which starts at 2p), and
  the ladders start one step higher: a₀ = σ + 2, b₀ = 2a₀. The hole at p² splits the top free run
  of O into two runs (Move 13); no hole pair.

**What it buys.** Two sentences replace three gadgets, the loose-exponent table and the hole pair.

**n = 39** *(hand)*. d = 0: **inactive**. Close-ups (paper builder only, LEAN by `decide`):
n = 37, 49^19 = 7^38 (`ck37`; agrees with `Coins.root` and e = σ by hand); n = 14 (16 = 2^t is a
crumb, `ck14`).

**Lean.** `FC.up`, `FC.dn`, `FC.start`, `FC.use`, `FC.squarePieces` (exponent parameter `e`),
`FC.pieces`, `Piece.square_valid`; `Coins.root`, `Params.a0`, `Params.top`, `Params.crRaw`
(`Coins/Layout.lean`).

**Tags.**
- **[EXCEPTION]** EX1 the square (p²)^σ = p^(2σ), d = −1 (also: `a0` shift, `top = p²`, a fourth O-run).
- **[EXCEPTION]** EX2 2^t is a crumb, d = +1.
- **[CHOICE]** p = the largest odd number with p² < N (any free odd square above the fives' d
  would do; C uses p² ≤ 3n/2).
- **[CHOICE]** e = σ (C: e = n; the baseline: the first odd exponent above the fold's s).
- (Necessity of *some* identity across columns for d = −1 is LEAN in C's single file
  `C6Rigid.lean`, not part of this proof.)

---

## Move 8 — Stack: which shapes, how many?

**Question.** Which head tiles do the columns m ≥ 3 ask for? What does column 1 ask for?

*— stop —*

**Move.** As baseline Move 7 for the columns m ≥ 3: head by usable height mod 4 (five, six,
triple), quads for the rest; **T, F, H** = numbers of columns m ≥ 3 of usable height ≡ 3, 1, 2
(mod 4). Column 1 asks for nothing: its usable height after the crumbs comes out ≡ 0 (mod 4) by
the count alone (Move 15).

**n = 39** *(hand)*. T = 5 (columns 11–19), F = 1 (column 3), H = 0.

**Lean.** `FC.use3`, `FC.cols3`, `classCount`, `Params.T`, `Params.F`, `Params.H`
(`Coins/Layout.lean`); `CountSpec` (`Coins/Spec.lean`), `count_obl` (`Coins/Count.lean`).

**Tags.**
- **[CHOICE]** a five and a six as single tiles (baseline CH4).
- **[HIDDEN]** H3 column statistics T ≈ N/15, F ≈ N/60, H ≈ N/120 with log errors (Lemma C3,
  `Coins/Count.lean`, 369 lines, a copy of LC's).

---

## Move 9 — The free tiles: dominoes, coins, domino quads

**Question.** Which tiles are cheap?

*— stop —*

**Move.** As baseline Move 8: two dominoes of one length make a quad. Two *consecutive* O-dominoes
x, x + 2, x + 4, x + 6 make a **coin**, a quad that can take torque 0, ±6, ±8, ±10 by the order of
its members (the baseline's "purse" blocks). A coin is cut only from O; two V-dominoes make a
domino quad (torque 16 in the frame's order — **not** a coin in Lean).

**Lean.** `pairBlock`, `pairUp`, `apBlock`, `apOrders_D`, `IsAPQuad` (`LN/`); `Params.bank`,
`Params.Qa`, `Params.dquads` (`Coins/Layout.lean`).

**Paper ≠ Lean.** K: "V-coins in the order of torque 0". Lean: V-dominoes are paired along the whole
ladder by `pairUp 4` in the frame's order (torque 16) and go on the scale.

**Tags.** none (the coin values are tagged in Move 19).

---

## Move 10 — The triples: one slide

**Question.** T columns need a triple. Can one motion make all of them?

*— stop —*

**Move.** One family: xᵢ + yᵢ = wᵢ with xᵢ = a₀ + 2i (the bottom of O), yᵢ = xᵢ + Δ,
wᵢ = b₀ + Δ + 4i (i < T) — "two steps and two steps make four". Δ is the least multiple of 4
with Δ ≥ 2T, i.e. Δ = 4⌈T/2⌉: ≥ 2T so that the y's lie above the x's, ≡ 0 (mod 4) so that the w's
lie on V. Written x, w, y from the bottom (signs +, −, +), **every triple has torque Δ**.

**What it buys.** All triples, from one line; they occupy the bottom of O (x, y) and a block of V.

**n = 39** *(hand)*. Δ = 12; 21 + 33 = 54, 23 + 35 = 58, …, 29 + 41 = 70; torque 12 each.

**Lean.** `Params.Δ`, `Params.x`, `Params.y`, `Params.tri`, `Params.triples` (`Coins/Layout.lean`);
`tripleBlock` (`LN/Families.lean`); `tri_D` (`Coins/Balance.lean`); `T3_exps` (`Coins/Cover.lean`).

**Tags.**
- **[CHOICE]** one family, the slide, at the bottom of both ladders (alternatives: the baseline's
  fold + slide; A's diagonal; other starting points).
- **[CHOICE]** Δ = the least admissible offset, the y's directly above the x's (any larger multiple
  of 4 works). **Hidden case distinction:** when T is odd, Δ/2 − T = 1 member lies between the x's
  and the y's: it is a run of length 1 and becomes a crumb (Move 14). At n = 39: the crumb 31.

---

## Move 11 — The fives

**Question.** F columns need a five. Which zero sum of five members fits next to the triples?

*— stop —*

**Move.** aᵢ + bᵢ + cᵢ = dᵢ + wᵢ ("2 + 2 + 2 = 2 + 4"): three runs a, b, c of length F on O
directly above the y's (from E = a₀ + Δ + 2T), the w's on V directly above the triples' w's (from
om = b₀ + Δ + 4T), the d's a run on O from de = E + 6F + Δ. Written a, d, b, w, c from the bottom
(signs +, −, +, −, +).

**n = 39** *(hand)*. 43 + 45 + 47 = 61 + 74; torque −5.

**Lean.** `fiveB`, `Params.E`, `Params.om`, `Params.de`, `Params.five`, `Params.T5`
(`Coins/Layout.lean`); `fiveB_ssum`, `fiveB_D`, `five_sum` (`Coins/Balance.lean`); `T5_exps`.

**Tags.**
- **[CHOICE]** the shape: three O-runs against one O-run and one V-run (alternatives: the baseline's
  triple + pair; B's paired fives; DS's run fives).
- **[CHOICE]** the place: right above the y's and above the triples' w's; d at distance Δ above c.

---

## Move 12 — The sixes

**Question.** H columns need a six.

*— stop —*

**Move.** "4 = 2 + 2": the V-domino {b₀ + 8j, b₀ + 8j + 4} against the O-dominoes {X − 4j, X − 4j + 2}
and {X − 4H − 4j, X − 4H − 4j + 2}, X = de − 4 (j < H). The V-dominoes fill V from its bottom; the
O-dominoes fill a block of 4H members directly below the d's. Order w, w + 4, x + 2, x, y + 2, y
(signs −, +, −, +, −, +), torque w + x + y − 8.

**n = 39** *(hand)*. H = 0: **inactive** (no Lean-derived close-up exists).

**Lean.** `sixB`, `Params.six`, `Params.T6` (`Coins/Layout.lean`); `sixB_ssum`, `sixB_D`; `T6_exps`.

**Tags.**
- **[CHOICE]** the shape (one V-domino against two O-dominoes 4H apart; alternatives: the baseline's
  pair + block of four; B's twelve consecutive odd numbers).
- **[CHOICE]** the place (bottom of V; the block below the d's).

---

## Move 13 — The free runs

**Question.** What is left on the two ladders?

*— stop —*

**Move.** Read the ladders from the bottom.
O: [σ] (d = −1) · x (T) · **run** (T mod 2) · y (T) · a, b, c (3F) · **run** (Δ/2 − 4H) ·
six O-dominoes (4H) · d (F) · **top run** · [p² · **run above p²**] (d = −1).
V: [2σ] (d = −1) · six V-dominoes (2H) · **run** ((Δ − 8H)/4) · w of triples (T) · w of fives (F) ·
**top run**.
Three or four free O-runs, two free V-runs; adjacent free runs are **not** merged.

**n = 39** *(hand)*. O: 21–29 | **31** | 33–41 | 43, 45, 47 | **49–59** | 61 | **63–77**.
V: **42, 46, 50** | 54–70 | 74 | **78**.

**Lean.** `Params.Os`, `Params.Vs` (`Coins/Layout.lean`); `oChain`, `vChain`, `members_eq`
(`Coins/Cover.lean`).

**Paper ≠ Lean.** K merges adjacent free runs (matters only when a family is empty: at n = 11,
F = 0, the runs 15, 17 and 19, 21 stay apart, giving a domino quad of torque 8 instead of K's coin
15–21 of torque 0 *(hand)*).

**Tags.** none (the lengths are formulas of earlier moves).

---

## Move 14 — Pair up; the odd one out goes to column 1

**Question.** The free runs have any lengths. How are they tiled?

*— stop —*

**Move.** One rule at two levels (`FC/Shed.lean`, `pairs` / `oddOut`):
* **Level 1.** Every free run is cut into dominoes **from the bottom**; a run of odd length sheds its
  top, a crumb. The dominoes of one O-run pair up into coins; an O-run with an odd number of
  dominoes keeps its last domino over (`leftover`).
* **Level 2.** All V-dominoes (in ladder order) pair up into domino quads; all left-over O-dominoes
  (in run order) pair up into domino quads — two dominoes from *different* runs, torque Θ(N). A list
  of odd length sheds its last domino, whose two members are crumbs.
No pair of difference 4 is delivered to anyone (`crumbsOf Os Vs 0`: f = 0), so **no re-cut**.
At most one crumb per run and four more: at most 10 crumbs (2^t included).

**What it buys.** The whole of the baseline's leftover management (even gaps, window quad, re-cut,
parity lemmas) is one function and one lemma.

**n = 39** *(hand)*. Run 31: crumb 31. Run 49–59: coin 49–55, left-over domino {57, 59}. Run 63–77:
coins 63–69, 71–77. Run 42, 46, 50: domino {42, 46}, crumb 50. Run 78: crumb 78. Level 2: one
V-domino {42, 46} and one O-domino {57, 59}: both odd ones out, four crumbs. Crumbs: 31, 50, 78,
42, 46, 57, 59 (seven). Coins: 49, 63, 71 (K = 3).

**Lean.** `pairs`, `oddOut`, `pairs_append_oddOut`, `run_shed`, `orun_shed`, `topOf`, `apO`, `left2`,
`dom4`, `tops`, `crumbs2`, `crumbsOf`, `runs_shed`, `closure_shed_runs`, `length_crumbsOf_le`,
`mem_crumbsOf` (`FC/Shed.lean`); `closure0` (`Coins/Cover.lean`); `length_cr_le` (`Coins/Main.lean`).

**Tags.**
- **[EXCEPTION]** EX3 level 1: a run of odd length sheds its top (condition: the parity of the run's
  length; applied at 5 runs, 6 when d = −1).
- **[EXCEPTION]** EX4 level 2: a list of dominoes of odd length sheds its last domino as two crumbs
  (applied to 2 lists).
- **[CHOICE]** everything is cut and paired from the bottom, in ladder order (alternatives: from the
  top — C's builder sheds the top O-domino of all runs; K pairs V-dominoes inside a run first).
- *How "the rest of a run goes to column 1" is counted.* It is one definition (`pairs`/`oddOut`)
  with one lemma. I count **two** exceptions because its two levels produce different objects (a
  single crumb vs. a domino split into two crumbs; a program needs two branches, rule 2) — the same
  ruling I applied to C's free column. The left-over domino of an O-run with an odd number of
  dominoes is counted, as in the baseline (`TALLY_METHOD` §1: "the left-over domino of a gap"), as a
  per-object rule. **Strict site count** (every application site an exception): 6 + 4 + 2 = 12 sites
  (tops of up to 6 runs, left-over dominoes of up to 4 O-runs, 2 lists); with tops and lists only:
  8. Reported, not used.

---

## Move 15 — Do the crumbs fit in column 1?

**Question.** Column 1 has t + 1 cells. Will the crumbs fit, and will the rest be a multiple of 4?

*— stop —*

**Move.** Count the board: the columns m ≥ 3 are filled exactly by their heads and quads, every
tile uses as many exponents as cells, and #cells = #exponents + d is absorbed by Move 7. So the
cells of column 1 left after the crumbs are ≡ 0 (mod 4) — **no residue class of n enters**.
That there are enough cells: at most 10 crumbs (Move 14) against t + 1 ≥ 13 cells, and the frame
asks for **three cells more** (so the rest of column 1 is ≥ 4).

**n = 39** *(hand)*. 7 crumbs, 7 cells: the rest is 0 ≡ 0 (mod 4), as promised; but 7 + 3 > 7, so
`FC.Room` fails and the verified theorem does not apply to this layout at n = 39.

**Lean.** `use_one_quads`, `use_one_mod4`, `board_count`, `pack`, `uncovered_perm`, `Room`,
`room_of_le` (`FC/Crumbs.lean`); `length_cr_le` (`Coins/Main.lean`).

**Tags.**
- **[HIDDEN]** H2 the board count with the crumbs, one statement for the three values of d and every
  number r of crumbs (`board_count`, `use_one_mod4`): the column-1 rest ≡ 0 (mod 4).
- **[HIDDEN]** H4 room in the columns: every usable height ≥ 3 (column p: 8p ≤ N), and column 1 holds
  r + [d = +1] + 3 cells: r ≤ 10 < t − 2 for n ≥ 4096 (`Room`, `room_of_le`, `length_crumbsOf_le`).

---

## Move 16 — Everything exactly once

**Question.** Is every exponent in exactly one tile, crumb or gadget?

*— stop —*

**Move.** The ladders are the blocks of Move 13 in this order; each family is a set of runs; each
free run is its coins, dominoes and top (Move 14); the square takes p², σ, 2σ; 2^t is a crumb.

**Lean.** `CoverSpec` (`Coins/Spec.lean`); `cover_obl`, `cover_spec`, `cover_core`, `oChain`,
`vChain`, `T3_exps`, `T5_exps`, `T6_exps`, `closure0`, `run_interleave`, `run_interleave4`
(`Coins/Cover.lean`, 380 lines).

**Tags.**
- **[HIDDEN]** H10 the cover bookkeeping: up to 9 + 7 segments of two chains, interleaved runs of the
  sixes, the generic shed (`Coins/Cover.lean` 380 lines on `FC/Shed.lean` 363 lines). No hole cases,
  no window forms, no parity hypotheses.

---

## Move 17 — Is there room?

**Question.** Do the blocks of Move 13 come in this order without overlap?

*— stop —*

**Move.** Five conditions: I1 the fives' w end at or below the top of V (om + 4F ≤ 2τ + 4);
I2 the d's end below the top of O (below p² when d = −1); I3 the sixes' O-dominoes fit in the gap
(8H ≤ Δ); T ≥ 1; for d = −1 the square window (p odd ≥ 3, 4p ≤ n, p² < N). With T ≈ N/15,
F ≈ N/60, H ≈ N/120 each holds with a margin proportional to N. **I1 is tight**: one slide uses
6T + 4F ≈ 0.467 N of the N/2 that V offers (slack ≈ N/127). Lean proves them for n ≥ 4096 (Agent D:
from 1024 with the same count bounds).

**Lean.** `Position` (`Coins/Spec.lean`); `position_obl`, `position_spec`, `kbase`, `ksq`,
`root_spec` (`Coins/Position.lean`); `k_room`, `k_room_sq`, `I1`, `I2`, `I3` (`Coins/Room.lean`,
D's file, 167 lines); `n₀` (`Coins/Spec.lean`).

**Tags.**
- **[HIDDEN]** H5 the square's window and its place above the d's (field `sq`, I2 with top = p²;
  `ksq`, `k_room_sq`).
- **[HIDDEN]** H6 four inequalities I1, I2, I3, T ≥ 1, linear estimates with explicit margins.
- **[CONSTANT]** the threshold n ≥ 4096 (kept for the certificates; the room alone would allow 1024).
- **MISSING** "I1 is tight because one slide uses almost all of V" — a measurement (K: slack
  0.0078 N beyond 4096, TESTED), not a Lean statement.

---

## Move 18 — Stack

**Question.** Which tile goes on which column?

*— stop —*

**Move.** Any (baseline Move 20). Column 1: the crumbs on 1, 2, 4, …, then quads.

**Lean.** `assign`, `solution_of_inventory` (`LN/Inventory.lean`), through
`FC.solution_of_free_column`, `FC.solution_of_crumbs`.

**Tags.** none.

---

## Move 19 — Balance: the scale with an offset, the bank, the switch

**Question.** Every tile can be turned over. How do the torques, together with the crumbs'
torque, add up to zero?

*— stop —*

**Move (what Lean does).** The crumbs' total torque E = Σ j·crumbⱼ is a **fixed offset** on one
side. All other tiles — triples, fives, sixes, domino quads — go on the **scale**: sorted by |D|,
largest first, each against the running total (the frame's greedy, `FC/Greedy` sorts). The coins
(O-coins only) are kept out as the **bank** and pay the remainder (orders of torque 0, ±6, ±8, ±10;
K ≥ 2 coins pay every even amount up to 10K). *Parity:* coins pay even amounts; if
Σ D + E is odd, the **last triple** is written w, x, y (torque x + 2y, odd) instead of x, w, y.
*Why the scale works:* no tile has |D| > 6N; the T − 1 plain triples all have torque Δ ≤ 10K
(capacity "change": Δ + 20 ≤ 10K), so they are the small items that keep the greedy's condition
true; and T·Δ ≥ 45N ≥ E (capacity "offset"; ten crumbs on levels ≤ 9 weigh ≤ 45·N).
This is **the baseline's balance** (Free Sixes Move 21: "the c slide triples all have the same
small D … the small change that keeps the scale's condition true") with the crumbs as an offset.

**Paper ≠ Lean (the largest difference).** K's paper balance is *notes and change*: families cancel
by fixed sign patterns (+ −, + − − +, the "foursome principle"), the remainder R is paid by
round(R/2Δ) triples changing side ("notes") and coins in the orders 10, 8, 6. **None of this is in
the verified proof**: no sign pattern, no foursome lemma, no notes, no bound on R. K's identities
(`k6/lean/Foursome.lean`, `Change.lean`) are LEAN as single files and unused. The words "notes"
and "change" rename two parts of the baseline: equal-torque triples as the scale's small items, and
the bank.

**n = 39** *(hand)*. Not an instance (Move 15). The parity: Σ D = 5·12 − 5 = 55, E = 903, total
958 even → no switch.

**Lean.** `Params.core`, `Params.switch`, `Params.triS`, `Params.T3`, `Params.Fl`, `Params.M`,
`Params.triOdd` (`Coins/Layout.lean`); `BalanceSpec`, `Capacity` (`Coins/Spec.lean`); `hF`, `hM`,
`tri_D`, `plain_abs`, `plain_weight`, `plain_small`, `weight_ge`, `hpar`, `balance_spec`,
`balance_obl` (`Coins/Balance.lean`); `capacity_spec`, `capacity_obl`, `length_bank_ge`
(`Coins/Position.lean`); `change`, `offset` (`Coins/Room.lean`); `solution_of_crumbs_unsorted`
(`FC/Greedy.lean`); `solution_of_inventory_offset`, `balance_blocks_offset` (`FC/Frame.lean`);
`torque_le_of_le_ten` (`FC/Crumbs.lean`); `greedy_of_sorted`, `sortByD` (`LN/Greedy.lean`);
`balance_blocks`, `apOrders_D` (`LN/Balance.lean`).

**Tags.**
- **[CONSTANT]** the coin values 0, ±6, ±8, ±10 (baseline CO4).
- **[CONSTANT]** the bounds: |D| ≤ M = 6N for every tile on the scale, ten crumbs ⇒ torque ≤ 45N,
  the bank's reach 10K (baseline CO5, new values).
- **[EXCEPTION]** EX5 the change of order of the last triple when Σ D + E is odd.
- **[CHOICE]** which triple changes order (the last).
- **[CHOICE]** the order of the members of each tile on its column (`tripleBlock`, `fiveB`, `sixB`,
  `pairBlock`; baseline CH16).
- **[HIDDEN]** H7 the capacity of the scale: Δ + 20 ≤ 10K (gives K ≥ 2 and `hsmall` with M = 6N)
  (`B.change`, `Q.change`, `length_bank_ge`).
- **[HIDDEN]** H8 the crumbs' offset: 45N ≤ T·Δ, hence `hE` (`B.offset`, `torque_le_of_le_ten`).
- **[HIDDEN]** H9 |D| ≤ 6N for five tile forms (triple, re-ordered triple, five, six, domino quad;
  `tripleBlock_abs`, `tripleBlock'_abs`, `fiveB_abs`, `sixB_abs`, `pairBlock_abs`, `hM`).
- **MISSING** notes and change, and the foursome principle, as the balance of the proof.
- **MISSING** "the parity switch cannot be avoided by arranging the tray" — TESTED by K (589 of
  2949 n have all crumbs of one parity), not a Lean statement.

---

## Move 20 — Small n

**Question.** What about 3 ≤ n ≤ 4095?

*— stop —*

**Move.** One certificate per n, kernel-checked, taken over from the computer-assisted proof (the
same 4093 as Free Sixes). Evaluation: the **Lean layout** passes every hypothesis of the frame for
every tested n ≥ 463 and gives an exactly correct solution for every tested n ≥ 399 (tested
181..1200: 108 hypothesis failures, 9 exact failures, all ≤ 462); n ≤ 180 was not evaluated on the
Lean definitions. K's **paper** rules work for every n ∈ [181, 12000] and n = 11.

**Lean.** `PowerProductsCoins.lean` (`power_products_of_large`, `power_products_coins`, namespace
`CoinsCerts`); `Certs/`.

**Tags.**
- **[HIDDEN]** H11 4093 certificates for 3 ≤ n ≤ 4095 (294 MB of Lean source).
- **MISSING** the range of the rules ("works from 181") is K's paper builder, not the Lean layout;
  for the Lean layout it is a TESTED evaluation (from 399 / 463), not a Lean statement.
- **MISSING** the worked examples quoted for this construction (n = 11, 14, 37, 39, LEAN by `decide`)
  come from the paper builder; none is an instance of `Coins.params` with the frame's hypotheses
  (n = 11 fails `hK`, n = 39 fails `Room`, by hand).

---

## Move 21 — The theorem

**Move.** For every n ≥ 3: n ≥ 4096 by Moves 2–19 (`coins_solutions`), smaller n by Move 20.

**Lean.** `solution_of_specs`, `coins_of_obligations` (`Coins/Main.lean`), `coins_solutions`
(`Coins/Final.lean`), `power_products_coins` (`PowerProductsCoins.lean`; direct `lean` only).

**Tags.** none.

---

## Audits (`TALLY_METHOD.md` §3)

**Indicator audit** — every conditional of `Coins/Layout.lean` and the parts of `FC/` it uses:

| conditional | item |
|---|---|
| `dn` = [n % 4 = 1] (`a0`, `top`, extra O-run in `Os`, `squarePieces`, `start` of column p) | EX1 square |
| `up` = [n % 4 = 2] (`crRaw`, `use` of column 1) | EX2 2^t crumb |
| `topOf`: `len % 2` of each free run (5 or 6 runs; one run has length T mod 2) | EX3 shed level 1 |
| `oddOut` of `dom4`, of `left2` (2 lists) | EX4 shed level 2 |
| `switch`: parity of Σ D + torque cr | EX5 change of order |
| `Δ = 4·((T+1)/2)`: T mod 2 | not an exception: a formula of the choice Δ; its effect (a 1-member run) is a site of EX3 — flagged as a hidden case distinction |
| `leftover` (odd number of dominoes in an O-run) | per-object rule (as baseline) |
| `if sw ∧ i + 1 = T` (`triS`) | CHOICE which triple |
| `mergeSort` of the crumbs | CHOICE crumb order |
| truncated subtractions in `Os`, `Vs`, `six` | honest under `Position` (H6) |
| head by `use % 4`; greedy sign; coin by amount | per-object rules |

Five conditions, five exceptions.

**Obligation audit** — hypotheses of `FC.solution_of_crumbs_unsorted` and the five obligations:

| obligation | item | inside |
|---|---|---|
| `card_frame` | H1 | four cases n mod 4, 160 lines (inherited) |
| `board_count`, `use_one_mod4`, `hnum_of_exps` | H2 | one statement for d ∈ {−1, 0, 1} and every r |
| `CountObl` | H3 | three two-sided estimates, 369 lines |
| `Room` (`room_of_le`, `length_cr_le`) | H4 | r ≤ 10, column p, column 1 |
| `Position.sq`, I2 (d = −1) | H5 | square window |
| `Position` I1, I2, I3, T1 | H6 | four inequalities (D's `KRoom`, 167 lines; `Position.lean` 206) |
| `Capacity.change`, `hK`, `hsmall` | H7 | one inequality |
| `Capacity.offset`, `hE` | H8 | one inequality + `torque_le_of_le_ten` |
| `hM` | H9 | five tile forms |
| `CoverObl` | H10 | 380 + 363 lines |
| n < 4096 | H11 | 4093 certificates |
| `l3`…`l6`, `c3`…`c6`, `hsplit`, `hQ`, `hF`, `hpar` | proved from the definitions in one step each (`Coins/Main.lean`, `Balance.lean`) | — |

## Renamed machinery and hidden case distinctions (adjustment 6 §3: "do not reward")

* **Renamed:** "coins" = the baseline's purse blocks; "change" = the bank; "notes" = the baseline's
  equal-torque slide triples that keep the greedy's condition true (Lean uses them exactly so);
  "crumbs" = what the baseline's parity devices prevented; "pair up; the odd one out" = LN's
  `pairUp` + the baseline's left-over domino rule, extended to odd runs.
* **Hidden case distinctions:** T odd ⇒ a one-member run between x and y (a crumb); d = −1 ⇒ a fourth
  O-run, `a0 = σ + 2`, `top = p²`; F = 0 ⇒ adjacent runs not merged; column 1's rest ∈ {0, 4, 8, …},
  and the value 0 is excluded by `Room` (n = 39); V-dominoes become domino quads of torque 16 on the
  scale, not coins; left-over O-dominoes of different runs become quads with torque Θ(N).
* **Relocated into lemmas:** the parity bookkeeping of the baseline (Moves 14, 15, 17, HI5, HI7) is
  now `use_one_mod4` (one count) and `closure_shed` (no hypothesis) — genuinely smaller, not hidden.

## Tally of this path

21 moves; [CHOICE] 17, [CONSTANT] 3, [EXCEPTION] 5, [HIDDEN] 11; MISSING Lean links 6.
Total (choices + constants + exceptions + hidden) **36** against Free Sixes **42**.
The ledger by mechanism is in `ADJ6_TALLY.md` §2.
