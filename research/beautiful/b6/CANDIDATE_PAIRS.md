# CANDIDATE_PAIRS.md — every family balances two by two (Agent B, adjustment 6)

Status words: **LEAN** kernel-checked in `b6/lean/`; **CAND** paper argument; **TESTED** exact
computation (evidence: `PAIRED_FIVES_EVAL.md` §7 and §8 below). Baseline: Free Sixes (FS).
The certified proofs are untouched. Nothing here replaces FS until the layout is LEAN.

## 0. The idea in one paragraph

In FS the tiles are produced first and balanced afterwards by a sorted greedy and a bank of
coins. Here every family is produced *already balanced, two tiles at a time*, by five local
identities; what the identities do not cover is a **lone set of at most 5 tiles** whose
composition depends only on n mod 16 (empty for n ≡ 7 mod 16), and one adjustable device
absorbs it. The fives are the owner's paired fives; the sixes, the triples and the coins follow
the same pattern.

## 1. The identities (all LEAN: `lean/PairedFives.lean`, `lean/PairedSixes.lean`, `lean/Steelyard.lean`)

| family | two tiles | common torque | theorem |
|---|---|---|---|
| coin x, x+2, x+4, x+6 | one tile, order (−(x+2), x, x+6, −(x+4)) | 0 | FS (`apOrders_D`) |
| slide triples (s′, −v′, b′) | any two of the run | b′ − s′ (constant) | `slide_D_const`, `slide_pair_balance` |
| fold triples in the order (−b, v, s) | any two of the run | v + 2s (constant) | `aPairs_D_const`, `fold_pair_balance` |
| fives | neighbours exchange their sums; one coin repairs: [s, −(b−2), v, x, −(x+2)], [s+2, −b, v−4, x+6, −(x+4)] | v − s − x − 6 | `pairA_D`, `pairB_D`, `pair_balance_at`, `pair_exps` |
| sixes | three coins = twelve consecutive odd numbers: [x, −(x+2), x+4, −(x+6), −(x+8), x+12] and its mirror image [x+10, −(x+16), −(x+20), x+18, x+22, −(x+14)] | 16 − x | `sixA_D`, `sixB_D`, `six_balance_at`, `six_exps` |
| slider: two fold triples t apart in the order (s, −b, v), one turned over | | 6t | `fold_slider` |
| trio: three fold triples in the three rotations | | 6t (t = distance of first and third) | `fold_trio`, `rot_sum` |
| steelyard: f torques A − g·i, p of them plus, index sum T of the plus set anywhere in [p(p−1)/2, p(p−1)/2 + p(f−p)] | | (2p − f)·A − g·(2T − f(f−1)/2) | `exists_plus_set`, `steelyard` |

"Balance" always means: one tile on each side, wherever the two tiles sit in their columns.

## 2. The rules (what changes against FS)

Board, frame, fold, slide, the square, the 1-triple, the loose exponent z, the closure into
dominoes and quads, the window quad and the hole pair: **as FS**.

1. **Demand.** Head tile by height mod 4 as FS, with two exceptions: if the number of columns of
   height ≡ 2 (mod 4) is odd, one column of height 6 takes two triples; if the number of columns
   of height ≡ 1 (mod 4) is odd, one column of height 8 takes a triple and a five. Now F and H
   are even (each cut adds 2 to m).
2. **Fives.** Fold triples 2j and 2j+1 (j < F/2) exchange their sums and take one block
   x, x+2, x+4, x+6. No b + 4, no pair of difference 4, no domino island.
3. **Sixes.** H/2 pairs, each from three consecutive blocks of one run. No V-domino.
4. **Closure.** As FS, without the re-cut: blocks are never cut into pairs of difference 4, and
   all V-dominoes pair into V-coins (zero order).
5. **Balance.** Paired fives and sixes: one of each pair on each side. Then either
   (a) FS's parity switch, sorted greedy and bank on the remaining tiles (unchanged, already
   LEAN as a tool), or
   (b) the **steelyard**: slide triples alternate (they cancel two by two); the lone tiles
   alternate; the fold triples in the order (s, −b, v) have torques K − 6i, and the plus signs are
   a block of consecutive triples with one gap, placed so that the total is 0; one coin
   (0, ±6, ±8, ±10) fixes the residue mod 12; if the total is odd, one fold triple first leaves
   in its even order (−b, v, s). No sorting, no bank, one capacity inequality.

## 3. Smallest faithful examples (TESTED, exact)

* **n = 87** (N = 174; F = H = 2; no cut; `data/account_n87_cut.txt`). Every tile is balanced by
  an identity of §1 — nothing is left for the balance:

      column 1:  slide (71, −174, 103) [+32]; coin 81..87 [0]
      columns 3, 5:   sixes on 105..127:  D = −89 each, opposite sides
      columns 7, 9:   fives (45, −153, 110, 73, −75), (47, −155, 106, 79, −77): D = −14 each, opposite sides
      columns 11–17:  coins 129..135, 137..143, 157..163, 165..171 [0]
      columns 19, 21: V-coins 114..126, 130..142 [0]
      columns 23–35:  slide triples, torque 32, sides − + − + − + −   (with column 1: four against four)
      columns 37–43:  fold triples 35, 41, 47, 53 with signs + − − +

  (the fold line is the slider used twice: 53 − 47 = 41 − 35 = 6.) The fives are exactly the
  example of `PAIRED_FIVES.md`.
* **n = 82** is the smallest n for which all rules (cut mode, either balance) succeed; it has
  three lone tiles. n = 86 is the smallest with a cut column.
* Rules without search succeed for every n ≥ 526 with balance (a) and every n ≥ 859 with (b), up
  to 4200 (the Lean threshold of FS is 4096).

## 4. What is left: the lone set (TESTED; `scripts/lone.py`, n = 526..4200, and the mod-16 table)

After the pairings the tiles with torque are: one fold triple if their number is odd (then use
the trio, torque 6t), one slide triple if their number is odd, the 1-triple (n ≡ 2 mod 8, torque
N − 3), the quads made of two dominoes from different runs (torque distance − 4), and the window
quad (small odd torque). Observed for all n in 526..2199 (rules as stated) and in 1600..2111 with
up to five extra cuts:
**the composition depends only on n mod 16**:

| n mod 16 | free O-runs mod 4 | W mod 4 | quads that are not coins (window included) | window | odd fold / slide | 1-triple |
|---|---|---|---|---|---|---|
| 7 | 0 0 0 | 0 | 0 | – | – / – | – |
| 14 | 0 0 0 | 0 | 0 | – | fold | – |
| 8 | 2 2 0 | 0 | 1 (0 with the slide shifted by 4: `hx = 1`) | – | fold | – |
| 4, 11 | 0 2 2 / 2 0 2 | 0 | 1 | – | 4: fold | – |
| 10 | 2 0 2 | 0 | 1 | – | fold | yes |
| 13 | 2 2 2 2 | 0 | 2 | – | fold, slide | – |
| 9 | 2 0 0 0 | 0 | 3 | yes | fold, slide | – |
| 0, 12 | 0 0 2 / 2 0 0 | 2 | 2 | yes | fold | – |
| 3 | 0 2 0 | 2 | 2 | yes | – | – |
| 1, 5 | 0 0 2 2 / 0 2 0 0 | 2 | 2 | 5: yes | fold, slide | – |
| 2 | 0 2 0 | 2 | 2 | yes | fold | yes |
| 6, 15 | 2 2 2 | 2 | 3 | yes | 6: fold | – |

So: for n ≡ 7, 14 (mod 16), and n ≡ 8 with one shift, the proof needs **no balance stage at
all** (n ≡ 14, 8: one trio and one coin for its ±6). In every other class the obstruction is
visible and is not a balance question: *a free run whose length is ≡ 2 (mod 4) leaves a domino,
and two such dominoes are Θ(N) apart*. The least signed sum of the lone torques is of order N
(median 0.76 N, maximum 1.21 N), so a bounded identity cannot absorb it; one adjustable device
must, and both (a) and (b) do.

**Why the cuts cannot do more (CAND, checked on n = 1600..1727 with 16 cut combinations × 2
shifts, E13).** Every way of re-cutting a column (6 = 3+3, 8 = 3+5, 9 = 3+3+3, 10 = 5+5) changes
the number of free V-dominoes by one and the parity of F or of H; so
(free V-dominoes + F + H) mod 2 depends on n only, and the number of free O-dominoes mod 2 does
not change at all. Hence in the classes with a window quad (9 of 16) every variant has a window
quad, whose torque is odd (1, 5, 7 in the short orders) or about 2w: an identity cannot remove
it, and it is the only reason a parity switch is needed (all paired tiles, coins, conserved
triples and the trio are even). With F, H parities and the shift `hx` free, the least number
of non-coin quads per class is 0 for n ≡ 7, 8, 14; 1 for n ≡ 1, 3, 4, 10, 11, 13; 2 for
n ≡ 0, 2, 5, 6, 12, 15; 3 for n ≡ 9 (mod 16).

## 5. Comparison with Free Sixes (adjustment 6 §3)

N's tally of FS: 23 moves, 16 choices, 5 constants, 9 exceptions, 12 hidden work. I have not
re-run N's protocol; the deltas below are my own count, item by item.

* **Concepts eliminated:** the five as "triple with b + 4"; the shifted block of sums and the
  domino island between the two blocks; pairs of difference 4 as a supply for head tiles; the
  re-cut of a coin; the six as "V-domino against a coin"; with balance (b): sorting, the greedy,
  the bank lemma. (5 moves; with (b) 7.)
* **Concepts introduced:** "neighbours exchange sums" (one identity for fives); "three coins are
  a six and its mirror image"; the cut columns; with (b): the steelyard lemma. (3 moves; with (b) 4.)
* **Exceptions:** FS's odd/even cases stay (ε, ι, h, window, hole pair, z). New: two cut rules.
  Removed: "not enough V-dominoes → re-cut". Net +1.
* **Choices:** which column is cut (the first of height 6 / 8); which blocks go to sixes and to
  fives (the first 3H/2 and the next F/2). FS's choices of which pairs of difference 4 go to
  fives and which to sixes disappear. Net about −1.
* **Constants:** the shift 4 of the fives disappears; 16 − x and 6t appear in identities only.
* **Hidden bookkeeping removed:** the count `recuts = (F + H − #pairs)/2`; the island's parity;
  the position of the b + 4 block in the O-track. **Added:** the sixes need three consecutive
  blocks in one run (a run-length requirement); each cut changes m, hence a and c, in every
  boundary formula; the lone set's bound for balance (b).
* **Capacity inequalities:** FS: W long enough for the sixes and fives (else re-cut), ≥ 2 coins,
  each |D| ≤ 10K + smaller ones. PAIRS (a): enough blocks (F/2 + 3H/2 of ≈ N/19, needed ≈ N/48),
  ≥ 2 coins, the greedy inequality on fewer tiles. PAIRS (b): enough blocks, one coin,
  |lone total| + 10 ≤ 6·⌈f/2⌉⌊f/2⌋ (f = number of fold triples) — one quadratic inequality.
* **Finite certificates:** unchanged in kind. Rules work from 526 (a) / 859 (b) instead of 438.
* **Smallest faithful worked example:** n = 87, with *zero* residual (§3); FS's n = 87 needs the
  greedy (two fives of torque −91, +77, a quad of −12, coins 6, …).
* **Visual / pedagogical:** every head tile is drawn with its partner; the picture of a pair is
  two columns side by side with the two sums crossing over (fives) or a tile and its mirror
  image in a strip of twelve (sixes); the slide and fold lines are flat rows of equal torques.
  The viewer sees balance happen tile by tile; the "why does the greedy end near zero" question
  disappears for the fives, sixes and slide triples.
* **Lean status:** all local identities LEAN (three files, 41 theorems, standard axioms; the steelyard lemma included). Layout,
  cover, counts with cuts, lone-set bound, steelyard lemma: not started. Frame, closure, greedy,
  bank: reusable as they are.
* **Where complexity moved:** from "the supply of pairs of difference 4" (W, re-cut) to "the
  parity of F and H" (two cut columns); from "a long sorted list that ends near zero" to "a
  bounded lone set of size-N torques that one device must hit exactly". The n-dependent part of
  the balance is now isolated and named: the leftover dominoes of the closure, a function of
  n mod 16. It has not disappeared.
* **Discovery story:** "two neighbouring triples have sums 2 apart — let them swap; each is now
  off by 2 in opposite directions, and a block of four consecutive odd numbers has exactly two
  steps of 2 to give." The same question for sixes ("can a strip of coins be cut into two sixes
  of equal torque?") has the mirror-image answer; for triples the answer is that the torque was
  constant all along.

## 6. Verdict

**Pursue** the layout part (rules 1–4): it removes five FS concepts for two cut rules, keeps the
threshold below 4096, and gives a worked example with no residual. Balance: keep FS's (a) for the
Lean route (already kernel-checked as a tool); (b) is the better picture and removes the bank,
its lemma is now LEAN, but it still needs a bound on the lone total — **defer** (b) until the
lone set is understood in closed form.

## 7. Smallest statements that block completion

1. **(layout, Lean)** With the two cuts, the blocks of fold, slide, square and sums lie in FS's
   order and the free runs contain ⌊F/2⌋ + 3H/2 blocks, the sixes' three by three, for n ≥ 4096.
   (TESTED for 526 ≤ n ≤ 4200.)
2. **(lone set, CAND)** The residues mod 4 of the free runs, and with them the lone set, are a
   function of n mod 16 (the table of §4). TESTED on 1600..2111 only; a proof would turn balance
   (b) into sixteen explicit closed forms, or
3. **(normal form, open)** find shifts of the block boundaries (like the slide's h) that make
   every free run ≡ 0 (mod 4) and W ≡ 0 (mod 4) for every n. Then the lone set is at most a
   trio and a coin and the balance stage disappears. Known: true for n ≡ 7, 14 as FS stands and
   for n ≡ 8 with `hx = 1`; classes with W ≡ 2 need a window quad, whose torque is odd, which
   forces one size-N parity switch — this is the hard part.

## 8. Evidence (beyond `PAIRED_FIVES_EVAL.md` §7)

| # | command (in `b6/scripts`) | commit | result |
|---|---|---|---|
| E10 | inline sweep `build(n, 'cut', bal=…)`, n = 20..299 | 8269cb1 | smallest successes: greedy 82, 84, 86, 87, 93; steelyard 82, 86, 87, 123 |
| E11 | inline sweep, n = 1600..2111, extra cuts (x6, x8, x9, x10) ∈ {0,1,2}×{0,1}³ | 9e5549e | composition of the lone set identical for all combinations that close (x10 = 0), per class mod 16 |
| E12 | inline, n = 1600..1615, `hx` = 0..3 | 9e5549e | `hx` toggles the first two O-runs mod 4; n ≡ 8 becomes free of irregular quads |
| E13 | inline, n = 1600..1727, extra ∈ {0,1}⁴, `hx` ∈ {0,1}, `force=False` (odd F / H allowed: one old five / six) | this commit | (free V-dominoes + F + H) mod 2 and the window are constant in each class mod 16; least non-coin quads per class as stated in §4; no failure |

E10–E12 were run from the command line (the snippets are in `LOG.md`); they use only
`build_pf.build` and `build.verify`.
