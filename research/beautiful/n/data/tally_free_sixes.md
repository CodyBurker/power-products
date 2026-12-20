## 5. The 42 items of Free Sixes (and 7 missing links), each with its mechanism

Mechanism codes:

- **FR** — frame: columns, who is a base, count of bases, shapes by height
- **FA** — two families (fold, slide) and the split a / c
- **FI** — fives
- **SI** — sixes
- **RU** — runs and closure (gaps, dominoes, parity of the gaps, cover)
- **WI** — window quad
- **RE** — re-cuts and the order of service
- **SQ** — square, hole, hole pair
- **T1** — 1-triple 1 + (N − 2) = N − 1
- **P2** — 1^(2^t)
- **LZ** — loose exponent z
- **BG** — balance: scale (greedy) and torque bounds
- **BB** — balance: purse (bank)
- **BS** — balance: change of order (switch)
- **RO** — room inequalities and column statistics
- **SM** — small n

A share is written after the code when an item belongs to several mechanisms (the shares of an item add up to 1). The move numbers are those of `PATH_FREE_SIXES.md`, where the full text of each item is.

| # | move | kind | item | mechanism(s) |
|---|---|---|---|---|
| CH1 | 2 | CHOICE | balancing every column separately is sufficient, not necessary (a solution may balance an odd prime across columns: by exhaustive search no … | FR |
| CH2 | 3 | CHOICE | all-or-nothing by columns of height ≥ 3 (alternatives: use part of a column; let a number of a tall column be an exponent — Move 5 does that for … | FR |
| CH3 | 5 | CHOICE | the cell 1 is always kept out, also in classes where every exponent could go into a group (alternative: decide by class); chosen for uniformity. | LZ |
| CH4 | 7 | CHOICE | a five and a six as single tiles (alternatives: two triples for 6, three for 9); chosen because triples will turn out to be the scarce tile (Move 9). | FI 0.5; SI 0.5 |
| CH5 | 9 | CHOICE | two families (alternatives: one family — a single slide misses the demand by a rounding error, tested in `n/COLD.md` Q8; or other pairs of … | FA |
| CH6 | 9 | CHOICE | where the two families sit: fold at the bottom of both tracks, slide right after it on O and at the top of V. | FA |
| CH7 | 10 | CHOICE | the slide ends exactly at the top of V (so that V has one gap, between the two families). | FA |
| CH8 | 11 | CHOICE | stretching by 4 (alternative: by 2 with a short domino, which leaves a gap of one member). | FI |
| CH9 | 11 | CHOICE | the fives are the first F triples of the fold. | FI |
| CH10 | 12 | CHOICE | the two short dominoes of a six are adjacent (a block of four consecutive odd exponents), although any two would do. | SI |
| CH11 | 14 | CHOICE | the bit h = (\|S\| + m + ι) mod 2. | FA 0.5; RU 0.5 |
| CH12 | 16 | CHOICE | p = the largest odd number with p² ≤ n (any odd square inside R1 would do). | SQ |
| CH13 | 16 | CHOICE | e = the first odd exponent above the fold's s. | SQ |
| CH14 | 17 | CHOICE | the order of service: ready-made pairs first, lowest blocks re-cut first, fives before sixes, sixes take the lowest blocks that are left. | RE 0.33; FI 0.33; SI 0.33 |
| CH15 | 21 | CHOICE | which triple changes order (the first fold triple after the fives). | BS |
| CH16 | 21 | CHOICE | the order in which the members of each tile are written on its column (Moves 9, 11, 12, 17); it fixes D, and any order with \|D\| ≤ 3N would do. | BG |
| CO1 | 5 | CONSTANT | the class n ≡ 2 (mod 4) splits by n mod 8 (2 or 6); the reason is a parity that only appears in Move 15. | T1 0.5; P2 0.5 |
| CO2 | 15 | CONSTANT | the residue sets {1, 2, 4, 7} (N − 1 leaves R4) and {0, 3, 5} (top of W leaves). | LZ |
| CO3 | 19 | CONSTANT | the threshold n ≥ 4096. | RO 0.5; SM 0.5 |
| CO4 | 21 | CONSTANT | the coin values 0, ±6, ±8, ±10. | BB |
| CO5 | 21 | CONSTANT | the bounds \|D\| ≤ 3N for every tile and 10K for the purse. | BG 0.5; BB 0.5 |
| EX1 | 5 | EXCEPTION | the square pair (p²)^e = p^(2e), n ≡ 1 (mod 4). | SQ |
| EX2 | 5 | EXCEPTION | the group 1 + (N − 2) = N − 1, n ≡ 2 (mod 8). | T1 |
| EX3 | 5 | EXCEPTION | 1^(2^t), n ≡ 6 (mod 8). | P2 |
| EX4 | 15 | EXCEPTION | which exponent is loose: a rule by n mod 8. | LZ |
| EX5 | 16 | EXCEPTION | the hole pair, used when an odd number of members lies below the hole. | SQ |
| EX6 | 17 | EXCEPTION | the window quad, used when the number of dominoes of track O is odd. | WI |
| EX7 | 17 | EXCEPTION | its two forms (distance 1 or 3 from the centre), by the parity of the number of members of R23 below w. | WI |
| EX8 | 17 | EXCEPTION | the re-cut, used when the ready-made pairs do not suffice. | RE |
| EX9 | 21 | EXCEPTION | the change of order of one triple when the total is odd. | BS |
| HI1 | 4 | HIDDEN | a closed-form count of two progressions with floor functions, then four cases of n mod 4 (`LN/Counting.lean`, 160 lines). | FR |
| HI2 | 5 | HIDDEN | the board count with the gadgets, four cases (`board_obl`, 88 + 124 lines). | SQ 0.25; T1 0.25; P2 0.25; LZ 0.25 |
| HI3 | 7 | HIDDEN | how many columns there are of each kind: F ≈ N/60, H ≈ N/120, m − F ≈ N/15, each up to an error of order log N with explicit constants … | RO |
| HI4 | 7 | HIDDEN | every usable height is at least 3, also for the columns that lose a cell (column 1; column p, which needs 8p ≤ N) (`pack_obl`, 57 lines). | FR 0.5; SQ 0.5 |
| HI5 | 15 | HIDDEN | the parity of W needs the parity of m, which comes from counting all the cells of the board: 3(m − F) + 5F + 6H + 4·(number of quads) = number of … | LZ 0.5; RU 0.5 |
| HI6 | 16 | HIDDEN | that p² lies in R1: R1 must be longer than the distance between consecutive odd squares, c ≥ 2p + 3 (`pos_P1`, `square_mem_R1`). | SQ 0.5; RO 0.5 |
| HI7 | 17 | HIDDEN | "when the dominoes of track O are even in number, so are the pairs left after the fives and sixes": the number of free exponents is ≡ 2(F + H) … | WI 0.5; RU 0.5 |
| HI8 | 18 | HIDDEN | the bookkeeping: 14 + 8 blocks, every one a list identity (`Free6/Cover.lean`, 459 lines, on top of `Slide/CoverRuns`, `CoverCells` (288 lines) … | RU |
| HI9 | 19 | HIDDEN | nine inequalities, each a linear estimate with explicit margins. | RO |
| HI10 | 21 | HIDDEN | the three numeric conditions of the purse: K ≥ 2, 4(c + h + ι) ≤ 10K, 3N ≤ 10K + 4c(c + h + ι) (`bank_obl6`). | BB 0.5; RO 0.5 |
| HI11 | 21 | HIDDEN | \|D\| ≤ 3N, checked for each of 7 written-out tile forms (two triples, the five, the six, the pair quad, two window quads) (`Fl_good`). | BG |
| HI12 | 22 | HIDDEN | 4093 certificates for 3 ≤ n ≤ 4095 (294 MB of Lean source). | SM |
| MI1 | 3 | MISSING | "a zero-sum column needs at least three members, hence this rule": motivation only. Lean proves that the rule works, not that it is forced. | FR |
| MI2 | 9 | MISSING | that a triple of exponents has exactly one even member, and the bottleneck count "N/8 available, N/12 needed": motivation, not a Lean statement. | FA |
| MI3 | 9 | MISSING | that one family alone cannot work: tested only (`n/COLD.md` Q8); no Lean statement. | FA |
| MI4 | 15 | MISSING | the principle "the loose exponent is the top of the odd top gap" (CL's laws L2, L3) is not a Lean statement: Lean has the table by n mod 8 and … | LZ |
| MI5 | 17 | MISSING | that a mixed quad cannot be avoided when the dominoes of track O are odd in number: the invariant behind it is in Lean (`typeLaw`, … | WI |
| MI6 | 19 | MISSING | the true range of the rules: they produce a solution for every n ≥ 438 that was evaluated (all of 438, …, 4095 here; spot checks beyond in the … | RO 0.5; SM 0.5 |
| MI7 | 22 | MISSING | the count of small n for which the rules already work is an evaluation (`n/data/lean_rules_work_3_4095.txt`), not a Lean statement. | SM |

## 6. The tally by mechanism, ranked

Total = choices + constants + exceptions + hidden (shares added); missing links are listed but not in the total.

| rank | code | mechanism | choices | constants | exceptions | hidden | **total** | missing |
|---|---|---|---|---|---|---|---|---|
| 1 | SQ | square, hole, hole pair | 2 | 0 | 2 | 1.25 | **5.25** | 0 |
| 2 | LZ | loose exponent z | 1 | 1 | 1 | 0.75 | **3.75** | 1 |
| 3 | FR | frame: columns, who is a base, count of bases, shapes by height | 2 | 0 | 0 | 1.5 | **3.5** | 1 |
| 4 | FA | two families (fold, slide) and the split a / c | 3.5 | 0 | 0 | 0 | **3.5** | 2 |
| 5 | RO | room inequalities and column statistics | 0 | 0.5 | 0 | 3 | **3.5** | 0.5 |
| 6 | FI | fives | 2.83 | 0 | 0 | 0 | **2.83** | 0 |
| 7 | RU | runs and closure (gaps, dominoes, parity of the gaps, cover) | 0.5 | 0 | 0 | 2 | **2.5** | 0 |
| 8 | WI | window quad | 0 | 0 | 2 | 0.5 | **2.5** | 1 |
| 9 | BG | balance: scale (greedy) and torque bounds | 1 | 0.5 | 0 | 1 | **2.5** | 0 |
| 10 | BB | balance: purse (bank) | 0 | 1.5 | 0 | 0.5 | **2** | 0 |
| 11 | BS | balance: change of order (switch) | 1 | 0 | 1 | 0 | **2** | 0 |
| 12 | SI | sixes | 1.83 | 0 | 0 | 0 | **1.83** | 0 |
| 13 | T1 | 1-triple 1 + (N − 2) = N − 1 | 0 | 0.5 | 1 | 0.25 | **1.75** | 0 |
| 14 | P2 | 1^(2^t) | 0 | 0.5 | 1 | 0.25 | **1.75** | 0 |
| 15 | SM | small n | 0 | 0.5 | 0 | 1 | **1.5** | 1.5 |
| 16 | RE | re-cuts and the order of service | 0.33 | 0 | 1 | 0 | **1.33** | 0 |
| | | **all** | 16 | 5 | 9 | 12 | **42** | 7 |

## 7. The same, in six groups

| group | choices | constants | exceptions | hidden | **total** |
|---|---|---|---|---|---|
| the three count gadgets and the loose exponent (SQ + T1 + P2 + LZ) | 3 | 2 | 5 | 2.5 | **12.5** |
| making the rigid tiles (FA + FI + SI) | 8.17 | 0 | 0 | 0 | **8.17** |
| balance (BG + BB + BS) | 2 | 2 | 1 | 1.5 | **6.5** |
| leftover management (RU + WI + RE) | 0.83 | 0 | 3 | 2.5 | **6.33** |
| room and small n (RO + SM) | 0 | 1 | 0 | 4 | **5** |
| frame (FR) | 2 | 0 | 0 | 1.5 | **3.5** |
