# INITIAL — Agent DS, first report under strategic adjustment 6 (2026-12-20)

Status words: LEAN (compiled here), TESTED (exact end-to-end check, no search, no fallback),
CAND (paper). No construction below is proved; only identities and example solutions are LEAN.
Independence: I did not read `a6`, `b6`, `c6`, `d6`, `k6`, `orch` or `PAIRED_FIVES.md`.

## 1. Result

| candidate | what it is | status | file |
|---|---|---|---|
| **Q4** — every column has four cells | new frame: columns c, 2c, 4c, 8c, with 3c when 8c > N; one tile (four consecutive exponents); two charges (primes 2 and 3); end game by a table n mod 32 | TESTED every n ∈ [155, 12000], samples to 300000, 10⁶…10⁶+31; identities LEAN; solutions n = 64, 93 LEAN; CAND | `CANDIDATE_Q4.md` |
| **B1** — even orders | stack every tile so that its torque is even; the parity switch of free sixes disappears | TESTED on free sixes [438, 8000] + samples to 300000; parity lemma LEAN | `CANDIDATE_B1.md` |
| **SS** — single slide + run fives | one motion, fives from three runs, no fold, no re-cut | TESTED every n ∈ [490, 12000] + samples; six solutions LEAN; **relocates** | `CANDIDATE_SS.md` |

Verdict (`VERDICT.md`): inside the column frame of free sixes nothing materially simpler
exists (SS is the test of that, and it relocates). A different frame does better: Q4 removes
triples, fives, sixes, fold, slide, gaps, heads and every position inequality from the main
line. It pays with a second prime and a 32-row end-game table found by search.

## 2. Do triples, fives, sixes and quads arise from one operation?

Three levels of answer.

1. *Definition level (U's ghost calculus, already LEAN on `exp/beauty-u`).* Every tile is a set
   of dominoes whose signed differences cancel, where a missing cell counts as exponent 0. A
   triple is a quad with a ghost corner; a five is a six with a ghost corner. One head rule
   follows: pad a column of odd height with a ghost cell, then group dominoes in twos, with one
   group of three when their number is odd.
2. *Family level (mine, PAPER).* Tiles without a ghost (quad, six) are translation-invariant
   and need nothing from the layout but equal steps. Tiles with a ghost (triple, five) are
   anchored: the missing 0 forces exponents in ratio (k+1)/k, so they need a run at twice the
   height. All the position inequalities of free sixes come from the anchored tiles.
   The families are "runs add up": 2 + 2 = 4, 2 + 2 + 2 = 2 + 4, 4 = 2 + 2.
3. *Frame level (Q4, TESTED).* In the old frame level 1 unifies the definitions but removes no
   device: the ghost still forces the anchored tiles. So make the ghost a real number. A column
   c, 2c, 4c with 8c > N gets the cell 3c; the tall columns stop at 8c. Both changes involve
   N/16 numbers, so the count of bases is unchanged. Now no column has a ghost, every tile is
   the free quad a + d = b + c′, and a column c, 2c, 4c, 8c with four consecutive odd
   exponents is wrong by exactly 256.

So: yes. The common operation is "two pairs with equal sums on four cells", and the triples and
fives of free sixes are what that operation looks like when a cell is missing.

## 3. Mechanisms: eliminated, retained, introduced, relocated (against free sixes)

N's tally for free sixes: 23 moves / 16 CHOICE / 5 CONSTANT / 9 EXCEPTION / 12 HIDDEN.

| | eliminates | retains | introduces | relocates | tally |
|---|---|---|---|---|---|
| B1 | parity switch (1 CHOICE, 1 EXCEPTION) | everything else | restriction "sixes take V-dominoes" | nothing | 23 / 15 / 5 / 8 / 12 |
| SS (+B1) | fold, re-cut, hole pair for fives, 3 of 9 inequalities | slide, sixes, heads, square, window quad, greedy, coins | run five; trade 8 = 3 + 5; radius rule; constant 15/16 | the parity valve moves from "trade a triple between two motions" into the packing | 23 / 14 / 6 / 8 / 12 |
| Q4 | triples, fives, sixes, fold, slide, gaps, shifts, heads by height, re-cut, loose exponent, square, window quad, all 9 position inequalities, n₀ = 4096 | columns, runs, sign-greedy, coins, a list by residue of n | cell 3c and prime 3; + − − + blocks; six and three; strays; zones of O′ | the count exceptions (n mod 8) become an end-game table (n mod 32, 32 rows of 4 kinds) | 8 / 5 / 2 / 3 + table / 5 |

Capacity inequalities: free sixes nine (tightest margin 2 near n = 500); SS six; Q4 one with
slack 3N/64 (380 windows at n = 4096). Smallest faithful examples: SS n = 32; Q4 n = 64 (16
columns, in `CANDIDATE_Q4.md` §4), both kernel-checked as solutions.

## 4. Open, in order of value

1. A rule for Q4's end game (for n ≡ 0, 1 mod 4 only a parity condition is needed, so a rule
   looks reachable; for n ≡ 2, 3 mod 4 the rows use end quads).
2. Q4's alignment statement: for O′ it is now a lemma with a short reason (PAPER; TESTED in
   46400 cases, `CANDIDATE_Q4.md` §6); for M with strays it is open.
3. Whether the six and the three can go. They are used in most classes (the three in 24 of 32).
   With the number of B-columns forced to a multiple of 4, 28 of 32 classes still have a row,
   but with more end quads; n ≡ 3 (mod 8) has none in the search space (relocation so far).
4. The one lemma behind Q4 (LEAN, `Q4Parallelogram.lean`): if α·δ = β·γ and a + d = b + c′,
   then α^a δ^d and β^b γ^c′ differ by a factor that depends on the two shapes only. It also
   gives a "box" variant for the short columns (two columns wrong by exactly 9/4), not tested.

I have not committed to SS; Q4 is the more fundamental candidate.
