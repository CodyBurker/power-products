# ADJ6_TALLY — independent tally of the adjustment-6 candidates (Agent N2)

Rules: `TALLY_METHOD.md` (unchanged). Baseline: Free Sixes, `PATH_FREE_SIXES.md`,
**23 moves / 16 choices / 5 constants / 9 exceptions / 12 hidden = 42** (7 missing links).
The verified coins proof is counted from its Lean definitions (`PATH_COINS.md`, full path, both
audits). Every other candidate is counted **from its candidate file only** (shorter treatment: no
path, no completeness test, no audit against code) — those numbers are estimates (±2 per column)
and are marked ≈. Sources: `exp/fc-lean` @ 9facc66; `exp/adj6-k-coins` (`k6/CANDIDATE_COINS.md`);
`exp/adj6-c-uniform` (`c6/CANDIDATE_FREE_COLUMN.md`, `c6/FINE_ON_COINS.md`); `exp/adj6-a-conserve`
(`a6/CANDIDATE_ANTIPODE_FC.md`); `exp/adj6-b-symmetry` (`b6/CANDIDATE_PAIRS.md`); `exp/beauty-ds`
(`ds/VERDICT.md`, `CANDIDATE_Q4.md`, `CANDIDATE_SS.md`).

## 1. The table

| candidate | Lean status | moves | choices | constants | exceptions | hidden | **total** | authors' own count | small n: threshold / rules work from / certificates |
|---|---|---|---|---|---|---|---|---|---|
| **Free Sixes** (baseline) | verified end to end | 23 | 16 | 5 | 9 | 12 | **42** | — | 4096 / 438 / 4093 |
| **Coins, crumbs, change** (K's design B, as verified) | **verified end to end** (`coins_solutions` LEAN; root theorem direct `lean` only) | 21 | 17 | 3 | 5 | 11 | **36** | K: 19 / 12.3 / 3 / 4 / 9 ≈ 28 | 4096 / Lean layout: exact from 399, all hypotheses from 463 (TESTED ≥ 181; ≤ 180 not evaluated); K's paper rules from 181 / 4093 |
| **Coins balanced by rule** (`power_products_coins_notes`, exp/fc-lean @ 87324ff) | **verified end to end** (orchestrator's full audit) | 22 | 19 | 3 | 5 | 11 | **38** | — | 4096 / rules: every n ∈ [181, 1200] (TESTED), 5 kernel-checked instances incl. n = 11 / 4093 |
| C: free column on the Free Sixes generators | frame LEAN; layout TESTED (`FC/Layout.lean`), not proved | ≈ 21 | ≈ 18 | 3 | 6 | ≈ 11 | **≈ 38** | C (corrected): 21 / 16 / 3 / 6 / 11 = 36 | — / 150 (Lean-def layout: exact from 427) / — |
| A: Antipode + free column | identities LEAN | ≈ 21 | ≈ 18 | ≈ 4 | 6 | ≈ 12 | **≈ 40** | A: ≈ 20 / 15 / 4 / 5 / 11 ≈ 35 | — / 109 / — (smallest example n = 21) |
| C2: fine weight on coins | frame `solution_of_crumbs_fine` LEAN (single file); layout not proved | ≈ 21 | ≈ 17 | ≈ 3 | 4 | ≈ 11 | **≈ 35** | C2: ≈ 26.5 on K's scale (28 − 1.5) | — / 484 / — (smallest example n = 64) |
| B: pairs (a) greedy kept | identities LEAN (42 theorems) | ≈ 23 | ≈ 15 | 5 | 10 | ≈ 13 | **≈ 43** | B: exceptions +1, choices −1 (no total) | — / 526 / — |
| B: pairs (b) ruler | identities + steelyard LEAN | ≈ 23 | ≈ 15 | ≈ 6 | 10 | ≈ 13 | **≈ 44** | — | — / 603 / — |
| DS: SS single slide (with B1) | identities, 6 solutions LEAN | 23 | 14 | 6 | 8 | 12 | **40** | DS: the same (not recounted) | — / 490 / — |
| DS: B1 alone (even orders on Free Sixes) | none | 23 | 15 | 5 | 8 | 12 | **40** | DS: −1 / −1 | — / 438 / — |
| DS: Q4 columns of four | identities, 2 solutions LEAN | ≈ 10 | ≈ 6 | ≈ 4 | ≈ 6 + **table of 32 rows** | ≈ 7 | **≈ 23 + table; strictly ≥ 54** | DS: 8 / 5 / 2 / 3 + table / 5 | — / 155 / — |

"Strictly" for Q4: rule 3 ("a table — each condition behind it is an exception") makes a
32-row table found by search at least 31 exceptions until a rule generates it.

**Reading.** Only coins is verified, and by my count it is the best of all candidates:
**42 → 36**, with the real gains in exceptions (9 → 5) and constants (5 → 3). The authors' 28 is
not reproduced; §2.3 says why. Every unverified candidate lies between 35 and 44 except Q4, whose
main line is far simpler and whose end game is a searched table.

## 2. Coins, crumbs, change — ledger against the baseline

### 2.1 Items (from `PATH_COINS.md`)

| mechanism | baseline items | coins items | total FS → coins |
|---|---|---|---|
| FR frame | CH1, CH2, HI1, ½HI4 | CH1, CH2, H1, ½H4 | 3.5 → 3.5 |
| count gadgets + loose exponent (SQ, T1, P2, LZ) | CH3, CH12, CH13, CO1, CO2, EX1–EX5, HI2, ½HI4, HI5, HI6 (shares) | square: p, e, EX1, H5; 2^t: EX2 | 12.5 → 5 |
| CR free column (new) | — | CH column 1 free, CH crumb order, H2, ½H4 | 0 → 3.5 |
| triples (FA) | CH5, CH6, CH7, ½CH11 | CH one slide, CH Δ | 3.5 → 2 |
| fives, sixes (FI, SI) | CH4, CH8, CH9, CH10, ⅔CH14 | CH single tiles, five shape, five place, six shape, six place | 4.66 → 5 |
| leftovers (RU, WI, RE) | ½CH11, ⅓CH14, EX6, EX7, EX8, ½HI5, HI7, HI8 | CH bottom-up, EX3, EX4, H10 | 6.33 → 4 |
| scale (BG) | CH16, ½CO5, HI11 | CH orders, CH offset, ½CO bounds, H8, H9 | 2.5 → 4.5 |
| bank (BB) | CO4, ½CO5, ½HI10 | CO coin values, ½CO bounds, H7 | 2 → 2.5 |
| switch (BS) | CH15, EX9 | CH which triple, EX5 | 2 → 2 |
| room, statistics (RO) | ½CO3, HI3, HI9, ½HI10, ½HI6 | ½CO 4096, H3, H6 | 3.5 → 2.5 |
| small n (SM) | ½CO3, HI12 | ½CO 4096, H11 | 1.5 → 1.5 |
| **all** | 42 | 36 | |

### 2.2 In six groups

| group | FS | coins | change |
|---|---|---|---|
| count gadgets, loose exponent, free column | 12.5 | 8.5 | **−4** (5 exceptions → 2; two choices added for the tray) |
| rigid tiles (families, fives, sixes) | 8.17 | 7 | −1.2 (one family; five and six still five choices) |
| balance (scale, bank, switch) | 6.5 | 9 | **+2.5** (the crumbs' offset: one choice, one hidden; the bounds for five tile forms) |
| leftover management | 6.33 | 4 | **−2.3** (window, re-cut, parity counts gone; shedding is 2 exceptions) |
| room and small n | 5 | 4 | −1 (four inequalities + square instead of nine) |
| frame | 3.5 | 3.5 | 0 |

Small n in three numbers: proven threshold 4096 (same); smaller n for which the Lean construction
fails: 9 of [181, 1200] by exact check (108 hypothesis failures, all ≤ 462), [3, 180] not
evaluated (K's paper rules: 49 failures ≤ 180); certificates not from the construction: 4093 (same).

Concepts eliminated (counted): second triple family and its split a / c; bit h; loose exponent and
its table; 1 + (N − 2) = N − 1; 1^(2^t); every class n mod 8; the hole pair; the window quad and its
two forms; the re-cut and the order of service; the parity lemmas and the 16-class count.
Concepts introduced: the free column (crumbs on one side as an offset); shedding at two levels;
the crumb capacity (≤ 10, column 1 rest ≡ 0 mod 4). Tile shapes: triple, five, six, coin, domino
quad (as before). Lean size: `Coins/` 1924 lines (of which 369 copied count lemma, 167 D's room,
124 test harness) + `FC/{Frame,Crumbs,Shed,Greedy}` 1145 lines, against `Free6/` + the `Slide/`
files it reuses.

### 2.3 Why my 36 is not K's 28

| column | K | mine | the difference |
|---|---|---|---|
| moves | 19 | 21 | I keep the free column (Move 6) and "do the crumbs fit" (Move 15) as moves of their own |
| choices | 12.3 | 17 | K lists 12 and drops: five and six as single tiles; separate place choices for fives and sixes; "from the bottom" (a real choice once runs may be odd); crumbs as a one-sided offset (the Lean's); member orders. K's "sign patterns" belong to the paper balance, which Lean does not use |
| exceptions | 4 | 5 | K counts "the rest of a run" once; rule 2 makes the two levels two (a program needs two branches). Strict site count would be 3 + 8 = 11 (or 3 + 12 with left-over dominoes) |
| hidden | 9 | 11 | the obligation audit: base count, board count, statistics, room of columns, square window, four room inequalities, scale capacity, crumb offset, tile bounds, cover, certificates. K bundles count items and omits the tile bounds |
| constants | 3 | 3 | — |

K's tally is of the **paper** construction (notes and change). The verified construction balances
by the baseline's greedy with an offset, and its balance group *grew* (6.5 → 9). The improvement is
real but sits in the count gadgets and the leftovers, not in the balance.

### 2.4 The proof balanced by rule (`CoinsN/`, exp/fc-lean @ 87324ff; path `PATH_COINS_RULE.md`)

**Count: 22 / 19 / 3 / 5 / 11 = 38, missing 4 — the count does not drop; it rises by 2 against 36.**
Ledger against `PATH_COINS.md`:

| item | 36 (greedy) | 38 (rule) |
|---|---|---|
| moves | balance in one move | fixed sides, and parity/notes/change: +1 move |
| CHOICE crumbs as a one-sided offset | 1 | → crumbs on alternating sides: 1 (**new**, replaces) |
| CHOICE sign patterns (+ −, + − − +) | — | **+1 new** |
| CHOICE which notes change side (first of the heavier side) | — | **+1 new** |
| CHOICE which triple switches | 1 | 1 (its side "the one that lowers \|R₀\|" is a per-object rule) |
| CONSTANT coin values | 1 | → the change table 10s; 8−6 / 10−6 / 6 / 8 (**new**, replaces) |
| CONSTANT bounds | 6N, 45N, 10K | Δ + 39N + 14, 45N, Δ + 20 ≤ 10K (same item) |
| HIDDEN tile bounds \|D\| ≤ 6N (5 forms) | 1 | → remainder bound (5 estimates, `foursome`, ≤ 3 domino quads): 1 |
| HIDDEN capacity, offset | 2 | → enough coins, enough notes: 2 |
| HIDDEN room of column 1 | 3 spare cells | column 1 may be full (`Tray`); same item |
| MISSING notes and change; examples not instances | 2 | **0** (both now LEAN) |
| exceptions | 5 | 5 |

**New in the free part, counted as 0:** free runs are *maximal* stretches (adjacent gaps joined,
empty ones dropped — inert for n ≥ 4096; if read as a rule rather than a definition it is +1
exception); p² is cut out of whichever run contains it (replaces "a fourth O-run above p²");
V-runs are cut into V-coins like O-runs (level 1 now the same on both ladders).

**Honest reading.** The greedy carried untagged tie-break rules (sort order, side on ties) that my
36 did not charge; charging them would give 38 against 38. Either way the count is flat. What
improved is not the count but the fit between story and proof: the sorted greedy, the one-sided
offset and the five tile bounds are gone; every sign is a stated rule; two MISSING links closed; the
smallest example (n = 11) and n = 39 are kernel-checked instances; column 1 may be full.

**Still grade F for a viewer (three lines).**
1. The square pair (p²)^σ = p^(2σ) for n ≡ 1 (mod 4), with its choice of p² and its window.
2. The shapes and places of the fives and sixes (four choices; "runs add up" helps, does not derive them).
3. Why the leftover R is small enough for the notes: the remainder bound and T·Δ ≥ 45N (hidden constants); also the arbitrary crumb conventions (largest first, alternating sides).

## 3. C — free column on the Free Sixes generators (from the candidate file; ≈)

Baseline minus: CH3 (replaced), CH11 h, CO1, CO2, EX2, EX3, EX4, EX5, EX6, EX7, HI7. Plus: column 1
free, crumb order, crumbs offset/side, bottom-up shedding (choices); 2^t crumb, shed level 1, shed
level 2 (exceptions); crumbs ≤ 10 and fit, crumb offset (hidden; HI5 becomes the column-1 count).
Choices 16 − 2 + 4 = 18; constants 3; exceptions 9 − 6 + 3 = 6; hidden 12 − 1 + 0 ≈ 11 (the
column-1 room merges with HI4). C's own corrected count (36) differs only in choices (16: C did not
count the offset and the shedding direction). **Moved:** gadgets and parities into the tray
(removed), the tray's torque into the scale (added), re-cut and two families kept. Coins = this
plus one family and no re-cut: −2 by my count, which is the whole difference between C and K.

## 4. A — Antipode + free column (≈)

A's own list (≈ 15 choices, 5 exceptions, 11 hidden) is careful; my changes by the written rules:
choices + 3 (the slide's place and its D are two; five and six as single tiles; e = n);
exceptions + 1 (shedding at two levels); hidden + 1 (|C − 3x| range for the re-orders and the coin
reach, bundled by A into one). ≈ 40. **Moved:** out of the odd ladder (the Gauss pairing makes the
triples canonical — a genuine removal of placement choices) into the change: a triple's torque is
C ≈ 1.25N, so notes are coarse and a re-order stage (a residual greedy, ≤ 4 steps) and an extra
parity exception (odd progression) appear. Two triple families again (diagonal ≤ N/16 < T). A's own
verdict (not simpler than coins) is confirmed.

## 5. C2 — fine weight on coins (≈)

From the coins count: − which triple, − EX5 (switch), − coin values; + where the fine weight sits
(top of V), + the pool {v − 3, v − 1, v, v + 1} with reach 11 (constant); the scale's capacity and
the crumb offset change form, not number; the room for the top of V and four cells of column 1 is
absorbed by H4/H6. 21 / 17 / 3 / 4 / 11 ≈ 35. **Removes** one exception honestly (the switch) and
the coin orders. **Costs** what the explainer needs most: rules from 484 instead of 181, smallest
example n = 64 instead of 11, and no Lean layout. The orchestrator's deferral is right.

## 6. B — pairs (≈)

All of Free Sixes' layout stays (ε, ι, h, window, hole pair, z). Removed: re-cut (EX8), the five's
b + 4 and the domino island, pairs of difference 4 as a supply. Added: two cut rules (F odd, H odd:
two exceptions), the six needs three consecutive coins in one run (hidden), the cuts change m and
every boundary formula (hidden, bundled). (a) keeps greedy + bank + switch: ≈ 43. (b) replaces them
by the ruler: the switch becomes a trio (still an exception), d₀ ∈ {1, 3, 5} by n mod 16 and the
steelyard bound (a constant), ≈ 44. **Moved:** from the supply of pairs (W, re-cut) to the parities
of F and H (cut columns); from a long sorted list to a lone set of ≤ 5 tiles of torque Θ(N) whose
composition is a table by n mod 16 (§4 of B's file: TESTED, not proved). B's best result is a
picture, not a count: n = 87 balances with **zero** residual, every tile by an identity (LEAN), and
n ≡ 7, 8, 14 (mod 16) need no balance stage at all (TESTED).

## 7. DS — verdict, Q4, SS

### 7.1 DS's verdict in ten lines (`ds/VERDICT.md`, nobody had read it)

1. Inside the column frame of Free Sixes a substantially simpler proof is **not** expected (≈ 80 %).
2. Fold and slide are not redundant: one family misses the demand by a count (DEAD), and trading
   one triple is the parity valve.
3. **SS** (single slide + run fives "2 + 2 + 2 = 2 + 4") works from 490 but relocates: a trade
   column (8 = 3 + 5) and a radius rule replace the second family. Tally 23 / 14 / 6 / 8 / 12.
4. **B1** (even orders): D ≡ Σ positions of odd exponents (mod 2); with four orders changed, every
   tile is even and the parity switch disappears on Free Sixes (TESTED 438–8000, samples to 3·10⁵).
5. **Q4** changes the frame: every column has four cells (c, 2c, 4c, 8c or 3c); one tile — four
   consecutive exponents — replaces triples, fives, sixes and quads; no position inequality.
6. Q4's price: a second prime (3, B-columns cancelling + − − +) and an end game that is a table of
   32 one-line identities by n mod 32, **found by search**, with no generating rule.
7. Q4 TESTED every n ∈ [155, 12000], samples to 3·10⁵ and 10⁶ … 10⁶ + 31; identities and n = 64, 93
   LEAN; confidence correct ≈ 90 %, judged simpler after Lean ≈ 60 % ("it depends on the table").
8. Dead leads: fold alone, five from leftovers, avoiding the window quad (a Z/2 invariant), one rule
   for the count classes, orientation by symmetry in the old frame.
9. Threshold: Free Sixes' rules fail only by the square rule above 122; n₀ = 1024 looks reachable by
   re-tuning, but replacing certificates by evaluations moves computation, not complexity.
10. Recommendation (written before coins existed): finish Free Sixes; treat Q4 as the leading
    explainer candidate once a rule for its table is found or shown impossible.

### 7.2 My counts

**SS (+ B1): 23 / 14 / 6 / 8 / 12 = 40** — DS's count by my rules; I spot-checked its §3 table
against `PATH_FREE_SIXES.md` and accept it. SS alone is a relocation (−1 choice, +1 constant).
**B1 alone on Free Sixes: 40** (−1 choice, −1 exception). B1 does **not** transfer to coins as it
stands: the crumbs' torque Σ j·crumbⱼ has a parity no tile order controls (K: 589 of 2949 n have
all crumbs of one parity) — the switch there is the price of the free column.
**Q4: ≈ 10 / 6 / 4 / 6 + table / 7.** I add to DS's 8 moves the second charge (prime 3) and the
strays j; to choices the A-windows' order "largest down on the lighter side"; to constants the
heights of column 1 by n mod 4 and the table as data; to exceptions the four-valued column 1
(3 branches) and the twisted window; to hidden the new partition frame (3c cells; `LN/TileFrame`
does not cover it) and its small n. Without the table ≈ 23; strictly (table = 31 exceptions) ≥ 54. **Moved:** columns of
different heights, five tile shapes, positions and nine room inequalities (all removed) into the
tops of the runs, which no longer close by themselves (the table). It is the only candidate whose
main line is radically shorter; whether it is simpler is exactly the question "does the table have
a rule".

## 8. Where complexity moved — one line each

* **Coins (verified):** from count gadgets and leftover parities into the tray (removed) and the
  tray's torque into the balance (added: offset, capacity); one slide instead of two families,
  paid by a tight I1 (slack N/127).
* **C:** the same tray, without the new generators: re-cut and two families stay.
* **A:** from placement in the odd ladder into a coarse change (two denominations, re-orders).
* **C2:** from the switch and the coin orders into a fine weight at the top, paid in small n.
* **B:** from the pair supply into cut columns; from the greedy into a lone set by n mod 16.
* **SS:** from the second family into a trade column and a radius rule.
* **Q4:** from the layout into a searched end-game table.

**For the checkpoint (adjustment 6 §5):** after coins, every further candidate either relocates
(A, B, SS) or trades an exception for small n and the example (C2), or depends on an unexplained
table (Q4). I see no candidate that would lower the verified 36 by more than one or two items
without such a trade. The one place where understanding (not the count) can still gain a lot is the
balance: making the verified balance the story that is told (`M4_REVIEW_COINS.md` §c).
