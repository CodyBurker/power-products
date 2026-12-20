# CANDIDATE — COINS, CRUMBS, CHANGE (the coin grid, alone and combined with the free column)

Agent K, adjustment 6, 2026-12-20. Status words: **LEAN** (kernel-checked, axioms ⊆ {propext,
Classical.choice, Quot.sound}), **CAND** (paper argument), **TESTED** (computation, evidence
records in §11). Neither design is a Lean proof of the conjecture; the frame both plug into is LEAN
(`solution_of_columns`, LN; with an offset: Agent C's `solution_of_inventory_offset`).

## 0. Result

* **Design A, the pure coin grid** (`INITIAL.md`, written before reading any other agent): every
  tile comes from whole coins, every family cancels by an identity (LEAN), no scale at all. The
  open part of the lead has one uniform answer for all sixteen classes, but it is a **seam of
  residue rules** (loose exponent, up to three trims, a bottom six, two head trades, an alignment
  bit, 4² paid by two coins). TESTED: every n ∈ [1442, 9000]. Tally ≈ 32 against 42: balance and
  leftovers gone, about as many seam rules added. **Killed as a stand-alone proof** by B.
* **Design B, coins + crumbs + change** (coin grid + Agent C's free column; this file): the seam
  disappears completely. No use of n mod 16, 8; only d = #cells − #exponents ∈ {−1, 0, +1}. One
  slide of triples, one run of fives, one run of sixes, coins, crumbs to column 1; the families
  cancel by signs, and the little that is left is paid in notes (triples change side) and small
  change (coins). **TESTED: n = 11 and every n ∈ [181, 12000]** (4044 of the 4093 values
  n ≤ 4095; baseline 3989, rules from 438) and 150 of 150 sampled n up to 196612; no search,
  exact check. Four examples are **LEAN**
  (`ck11`, `ck14`, `ck37`, `ck39`: `Solution n` of the specification by `decide`, no axioms).
  Tally ≈ 28 against 42 (C's free column: 34.5).
* What B is not: the scale is not gone. Exact local cancellation holds for the bulk; the crumbs
  and at most five unpaired family members leave a remainder R (observed |R| ≤ 4.5 N) that has to
  be paid, and odd R needs the baseline's change of order of one triple.

## 1. The answer to the orchestrator's question

*Does coin grid + free column close the residue problem?* **Yes, entirely.** Every device of A's
seam existed only to make all free runs multiples of four; with a free column a run may leave a
rest. Trims, bottom six, loose-exponent rule, both trades, the alignment bit, 4² and its payment:
all deleted (compare `scripts/coins.py` and `scripts/coins_fc.py`).

*What balances the crumbs' torque E?* Examined, in the order asked:

1. **Arrangement with E = 0.** Not possible by rule. A crumb above the cell 1 never has torque 0
   alone; two crumbs only as (2^j)^(2e) = (4^j)^e (A's trim with q = 2^j); three consecutive
   members of one ladder never (levels j, k, l with j + k = l and jα + kβ = lγ have no solution
   for {α, β, γ} = {0, 2, 4}; enumeration `scripts/crumb_molecules.py`, TESTED for levels ≤ 12).
   Exact three-crumb identities exist only at the ends of the ladders (for example
   8^(N−1) = 2^(N−3) · 4^N at the two tops, n odd): choosing among them by residue is A's seam
   again. Correction to `INITIAL.md` N6: such top identities exist; they do not change the verdict.
   With the largest crumb on the cell 1 and alternating sides E stays small (a few N), not zero.
2. **Other sign patterns of a foursome.** Triples: every member has the same torque Δ, so a
   triple that changes side moves the total by 2Δ: these are the **notes** (LEAN `triple_note`).
   Fives: + − + − pays 4 and + + − − pays 8 per foursome, a pair at distance m pays 2m
   (LEAN `five_adjacent`, `five_lin`); capacity about F²/2 ≈ N²/7200, below Δ for N < 1000, and
   not needed. + + + + gives 4·D̄, order N per foursome with D̄ varying: useless as a unit.
3. **Mirroring whole foursomes greedily.** A whole foursome has torque 0; mirroring it changes
   nothing. Mirroring parts of it is item 2.
4. **What works:** R → k = round(R / 2Δ) notes → |R| ≤ Δ → coins in the orders 10, 8, 6
   (LEAN `coin_change`; Δ ≈ N/7.5 against 10 K ≈ 0.4 N). One division instead of a sorted
   greedy. The parity exception stays (coins and notes pay even amounts).

## 2. The construction B (complete; `scripts/coins_fc.py` is exactly this)

N = 2n. Column of the odd number m: m, 2m, 4m, … ≤ N; bases = the cells of the columns m ≤ N/4;
exponents: O = the odd numbers in (N/4, N], V = the doubles of the odd numbers in (N/4, N/2].
A tile = signed exponents of sum 0 on consecutive cells of one column; its torque = Σ level ·
signed exponent; columns cancel prime by prime, the torques must cancel in total (LEAN frame).

1. **Count.** d = #cells − #exponents is +1 for n ≡ 2 (mod 4), −1 for n ≡ 1 (mod 4), else 0.
   d = +1: the top cell 2^t of column 1 is an exponent (a crumb).
   d = −1: the square (p²)^σ = p^(2σ), p² the largest odd square below N, σ the least member
   of O; column p starts at 2p.
2. **Demand.** T, F, H = the numbers of columns m ≥ 3 with 3, 1, 2 (mod 4) cells: so many triples,
   fives, sixes are needed as heads; all other cells take quads. Column 1 asks for nothing.
3. **Three families** (a₀, b₀ = the least free members of O, V; Δ = 2T rounded up to a multiple of 4):
   * triples xᵢ + yᵢ = wᵢ: xᵢ = a₀ + 2i, yᵢ = xᵢ + Δ, wᵢ = 2a₀ + Δ + 4i (i < T) [2 + 2 = 4];
   * fives aᵢ + bᵢ + cᵢ = dᵢ + wᵢ: three runs a, b, c of length F directly above the y's, the w's
     directly above the triples' w's, d = a + b + c − w (a run that starts Δ above the c's)
     [2 + 2 + 2 = 2 + 4];
   * sixes: the V-domino {b₀ + 8j, b₀ + 8j + 4} against the O-dominoes {X − 4j, +2} and
     {X − 4H − 4j, +2}, X + 2 = the last member below the d's (j < H) [4 = 2 + 2].
   The V-dominoes fill V from the bottom, the O-dominoes a block of 4H members below the d's.
4. **Coins.** Every free run is cut into coins (four consecutive members) from the bottom.
5. **Crumbs.** The rest of a run (at most three members): two of them are a domino, a third is
   a crumb; dominoes of one ladder pair up into quads, an odd one out gives two crumbs. The
   crumbs go to column 1, the largest on the cell 1, then 2, 4, …, sides alternating; the rest
   of column 1 takes coins. (The count makes it fit: what is left over is exactly |column 1|.)
6. **Signs.** Triples + − + − …, fives + − − + …, sixes + − …, coins in the order of torque 0.
   Each family cancels except for its last T mod 2, F mod 4, H mod 2 members.
7. **Change.** R = what is left (those members, the crumbs, the domino quads). If R is odd, the
   last triple is taken in the order (w, x, y). Then k = round(R / 2Δ) triples change side, and
   the remainder (|R| ≤ Δ, even) is paid by coins in the orders 10, 8, 6.

Why it cancels (the foursome principle, LEAN `foursome`): along a family the exponents move
linearly, so the torque is linear in i; signs + − − + take a second difference. For the triples
and the sixes the torque is even constant (`tri_D`, `six_family`), so + − suffices.

## 3. Smallest faithful worked example: n = 11 (LEAN `ck11`)

N = 22. Columns 1: 1, 2, 4, 8, 16; 3: 3, 6, 12; 5: 5, 10, 20. O = 7, 9, …, 21; V = 14, 18, 22.
d = 0, T = 2, F = H = 0, a₀ = 7, b₀ = 14, Δ = 4. Triples 7 + 11 = 18 and 9 + 13 = 22. Free:
15, 17, 19, 21 (a coin) and 14 (a crumb). The crumb on the cell 1, the coin on 2, 4, 8, 16:

    1^14 · 4^15 · 8^21 · 5^7 · 20^11 · 6^22  =  2^17 · 16^19 · 10^18 · 3^9 · 12^13

(the two triples have torque +4 and −4, the coin 0: nothing to pay). Further: n = 14 (d = +1:
16 is a crumb; tray 1^27, 2^25, 4^18, 8^16; parity switch, one note), n = 37 (d = −1: 49^19
against 7^38), n = 39 (the baseline's own example: seven crumbs fill column 1, three notes);
all LEAN (`lean/CoinExamples.lean`).

## 4. Comparison with Free Sixes (adjustment 6 §3)

**Concepts eliminated.** The second family of triples and the split a / c; the fives as "triple
plus a pair of difference 4" and the re-cut; the loose exponent and its rule; the bit h and all
parity lemmas of the gaps; the window quad and its two forms; the hole and the hole pair;
1 + (N−2) = N−1; 1^(2^t); every class of n mod 8; the sorted greedy scale.
(The last seven are C's eliminations or follow from them; the first two and the last are K's.)

**Concepts introduced.** (1) Linear families and the foursome principle (one lemma). (2) Column 1
is free: crumbs (C). (3) Notes: all triples have the same torque. Nothing else.

**Exceptions** (N's tags). Baseline 9. Here 4: the square (d = −1); 2^t is a crumb (d = +1); the
rest of a run (one rule, applied at ≤ 6 runs and 2 domino lists; counted once, as C does); the
change of order of one triple.

**Independent choices.** About 12 against 16: columns; who is a base; p; order and sides of the
crumbs; a₀-first slide and Δ; shape, place and order of the five; shape and place of the six;
coins from the bottom; the sign patterns; which triple switches.

**Hidden bookkeeping.** About 9 against 12. Gone: parities of gaps and of W, hole cases, window
forms, "dominoes even ⇒ pairs even". New: at most 10 crumbs (≤ 6 from O, ≤ 4 from V, 2^t;
9 observed) against t + 1 cells; a bound for R (observed ≤ 4.5 N; crude bound ≈ 50 N) against
the notes' capacity T·Δ ≈ N²/112; the cover of twelve intervals (generic "run = coins + rest").

**Capacity inequalities.** Six against nine: (I1) the fives' w's end below the top of V:
2a₀ + Δ + 4T + 4F − 4 ≤ 2τ; (I2) the d's end below the top of O (below p² for d = −1);
(I3) the sixes fit: 8H ≤ Δ; (I4) crumbs ≤ |column 1|; (I5) k ≤ number of triples on that side;
(I6) small change: Δ/10 + 2 coins. **I1 is tight: slack ≈ N/127 members** (baseline: N/40);
it is the price of one slide (6T + 4F ≈ 0.467 N of the N/2 that V offers). TESTED from closed parameters: I1–I3
hold for every n ∈ [107, 100000], least slack 0.0078 N beyond 4096.

**Certificates.** The rules work from 181 (107 with the option `--oppose`); a Lean threshold
with the baseline's column statistics (|T − N/15| ≤ ¼ log₂ N + 1, …) would stay ≤ 4096 (CAND
estimate: I1 needs N ≳ 1500, the crude R bound n ≳ 2900): the existing 4093 certificates suffice.

**Visual / pedagogical.** Two ladders; three parallel strips slide up them (2+2=4, 2+2+2=2+4,
4=2+2); everything else falls apart into coins; what is not a multiple of four drops into the
tray (column 1). The scale: strips cancel in fours before the viewer's eyes; the remainder is
paid with identical banknotes and small change. No table by residue class is ever shown.

**Lean status.** LEAN: the foursome principle and all family identities (`lean/Foursome.lean`,
18 statements), the identities of the change (`lean/Change.lean`: `dquad_D`, `triOdd_D`,
`triple_note`, `six_family`, `five_adjacent`, `coin_change`), four examples
(`lean/CoinExamples.lean`); from C: `crumbPiece_valid`, `solution_of_inventory_offset`; from the
frame: `Piece.square`. Not in Lean: layout, cover, room of B.

## 5. Tally (N's rules, `TALLY_METHOD.md` §6–8; shares are judgements)

| mechanism | Free Sixes | B | what is left in B |
|---|---|---|---|
| square, hole, hole pair | 5.25 | 2.75 | identity, p, one position inequality |
| loose exponent; 1-triple; 1^(2^t) | 7.25 | 1.25 | 2^t is a crumb |
| crumbs (new) | – | 2.75 | the rule (1 exception), order and sides, "they fit" |
| frame | 3.5 | 3.5 | unchanged |
| families of triples | 3.5 | 1.5 | one slide: a₀, Δ |
| fives; sixes | 4.66 | 4.33 | shapes, places, order |
| runs, window, re-cut | 6.33 | 1.5 | coins from the bottom; generic cover |
| scale, bank, switch | 6.5 | 6.25 | signs, R bound; orders 6/8/10; switch |
| room, small n | 5 | 4.5 | six inequalities, one of them tight |
| **total** | **42** | **≈ 28** | |

By column: choices 16 → 12.3, constants 5 → 3, exceptions 9 → 4, hidden 12 → 9. Moves 23 → 19.
For comparison: C's free column 34.5 (its own count); A ≈ 32 (exceptions 7: square, loose rule,
trims, bottom six, 4², two trades).

## 6. Where the complexity moved (honestly)

1. **Out of the layout, into one number R.** Everything irregular (rests of runs, the count d,
   unpaired members) is turned into torque, and torque is paid by one rule. The rule needs a
   bound on R: a new hidden item, with huge room for large n and none for n < 181.
2. **The scale is still there for Lean.** `solution_of_inventory_offset` balances by the greedy
   over all tiles; its hypotheses (each |D| ≤ 10K + the smaller ones) hold for this inventory
   because T equal torques Δ ≤ 10K come last. Notes and change are the paper form; a Lean proof
   would not need the foursome principle at all, only the layout and the |D| bounds. So in Lean,
   K's contribution is the simpler layout and cover, not a simpler balance.
3. **Room got tighter** (I1: N/127 instead of N/40). One slide uses V up to the last thirtieth.
4. **The number of crumbs is not a formula** (as in C): only ≤ 10 and the count are used.
5. Not touched: the frame, the square's position inequality, the parity switch, small n.

## 7. Discovery story (from the puzzle)

Prime by prime gives columns; a column of 3, 5 or 6 spare cells needs a zero-sum tile of that
size. The exponents are two ladders (odd numbers, and doubles), so the plainest zero sums are
"two steps and two steps make four", and its relatives for 5 and 6. Slide one such tile along
the ladders and you get a strip; the torque along a strip is linear, and + − − + kills anything
linear: the foursome. What the strips leave is consecutive, hence coins, hence torque 0.
A first attempt (A) insists that everything be a multiple of four and pays with residue rules.
Then the observation (C's) that column 1 is asked nothing: the rests go there. They cost
torque; but all triples carry the same torque Δ: banknotes. Coins make change.

## 8. Lean plan for B

Target: `solution_of_inventory_offset` (C, LEAN). Its hypotheses and what supplies them:
`huse` (column 1: start = number of crumbs, use = the rest, ≥ 4 for n ≥ 4096); `c3`, `c5`, `c6`
(heads by height mod 4: no trades, so the standard `classCount`); `hcount` (the count d);
`hnum` (cover: O = x ∪ y ∪ a ∪ b ∪ c ∪ gap ∪ sixes ∪ d ∪ top, V = sixes ∪ low ∪ w ∪ w′ ∪ top,
each free run = coins ++ rest); `hvalid` (`crumbPiece_valid`, `Piece.square_valid`); the split
F = triples ++ fives ++ sixes ++ domino quads (largest torque first), Qa = coins (`IsAPQuad`);
`hg`, `hE` (|D| ≤ 6N for a five, ≤ 3N for a six, Δ ≤ 10K, crumbs ≤ 10·9·N); `hpar` (order of
the last triple). Estimate (CAND): Layout 120 lines, Cover 350, Room 150 (I1–I3, square, crumbs),
Balance 250, Spec/Main 250: about 1100 lines against 1700 of `Free6/` (no Parity file, no hole
or window cases). Blocking statement, smallest precise form:

> For n ≥ 4096: 2a₀ + Δ + 4T + 4F − 4 ≤ 2τ; a₀ + 2Δ + 2T + 8F − 2 < p² ≤ N − 1 (p² read as N + 1
> if d ≠ −1); 8H ≤ Δ; the crumbs number r ≤ 10 < t and t + 1 − [d = 1] − r ≡ 0 (mod 4);
> Δ ≤ 10 K. (TESTED for n ≤ 12000, I1–I3 to 100000; not proved.)

## 9. Open, and what it combines with

* **A proof on paper of the five inequalities** (column statistics as in the baseline).
* **The parity switch stays.** Parity of R = F + the number of odd crumbs on odd levels
  (TESTED, n = 11 … 3000, no violation). Exchanging an odd and an even crumb on neighbouring
  cells would change it, but for 589 of these 2949 values of n all crumbs have one parity (or
  there is none): no arrangement of the tray replaces the change of order of one tile.
* **A's exact molecules** (zero-torque sixes, top identities) are not needed by B, but are the
  only known exact devices if one wants no scale at all.
* Combines with: C (crumbs, offset theorem: used); N's tally; any agent's sharper column
  statistics (I1); a single-slide design from another agent would meet the same tight I1.

## 10. Files

`scripts/coins_fc.py` (B), `scripts/coins.py` (A), `scripts/room_fc.py`, `scripts/sample_fc.py`,
`scripts/crumb_molecules.py`, `scripts/molecule.py`; `lean/Foursome.lean`, `lean/Change.lean`,
`lean/CoinExamples.lean` with their `*.check.txt`; `data/`; `INITIAL.md` (A, independent), `LOG.md`.

## 11. Evidence records

**E1 (A).** `scripts/coins.py`, commit f03bc74; n = 3 … 9000; no search, no fallback; `verify`
(1..2n once each, prime-by-prime equality); 577 failures, all ≤ 1441 (trades, V-room, trims,
small columns); `data/sweep_3_9000.txt`, completion line "completed".
**E2 (B, pair rule).** `scripts/coins_fc.py`, commit 0a2a305 (default path; the run used the file
before the options `--oppose`, `--lean` were added, same rules); n = 3 … 12000; no search, no
fallback; `verify`; 11949 ok, 49 failures: 3–10, 12, 13, 15–19, 21, 23–34, 36, 38, 41, 42, 47,
52, 53, 55, 57, 59, 61, 63, 64, 70, 73, 74, 77, 78, 81, 106, 180 (28 "notes", 9 "fives" room,
5 square, 4 triples, 2 board, 1 sixes); crumbs 0–9; max |R|/N = 4.44, max notes 17;
`data/sweep_fc_pair_3_12000.txt`, "completed".
The final file (commit fb8a42e) reproduces the same list of failures for n = 3 … 3000.
**E2′ (B, large n).** `scripts/sample_fc.py` (seeded; around 2^t and 3·2^(t−1), t = 13 … 17, and
60 random n < 140000): 150 values of n in [8188, 196612], 150 ok, 0 failures; max crumbs 8,
max |R|/N 3.96, max notes 11; `data/sample_fc_large.txt`, "completed".
**E3 (B, only coins: `--shed`).** n = 3 … 6000: 64 failures, last 486 (too many crumbs for
column 1; up to 13 crumbs); `data/sweep_fc_shed_3_6000.txt`, "completed".
**E4 (B, `--oppose`: the crumbs' sides mirrored if that lowers |R|).** n = 3 … 6000: 42 failures,
last 106; `data/sweep_fc_oppose_3_6000.txt`, "completed".
**E5 (room).** `scripts/room_fc.py 3 100000`: last n with negative slack: I1 106, I2 81,
I3 25; least slack/N beyond 4096: 0.00785, 0.0868, 0.0161; `data/room_fc.txt`, "completed".
**E6 (molecules).** `scripts/crumb_molecules.py`: all zero-torque placements of ≤ 3 crumbs,
levels 1..12; none for three consecutive members of one ladder; `data/crumb_molecules.txt`.
**E7 (Lean).** `lake env lean` on the three files in the built audit tree; outputs
`lean/*.check.txt`: no error, no sorry; axioms ⊆ {propext, Classical.choice, Quot.sound}
(examples: none).
