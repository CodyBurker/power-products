# VERDICT — is a deeper, simpler construction still realistically discoverable? (Agent DS, 2026-12-20)

Labels: **LEAN** (compiled in this branch: identities and example solutions only), TESTED (exact
check: permutation of 1..2n and prime-by-prime equality, no search, no fallback; range stated),
PAPER, DEAD. **No construction in this file is proved in Lean**; nothing here is established.
Baseline: free sixes (`Free6/`, `origin/exp/free6-lean`). Trail and test tables: `LOG.md`.
Adjustment-6 comparisons: `CANDIDATE_Q4.md`, `CANDIDATE_SS.md`, `CANDIDATE_B1.md`; first report
`INITIAL.md`.

## 0. Direct answer

**Yes, by changing the frame; no, inside it.**

* **Inside the column frame of free sixes: no** (confidence about 80 %). The two motions are
  not redundant (a slide run has even length, a fold run any length; trading one triple is the
  parity valve). I built the single-motion design to check (candidate **SS**, §4): it works
  from n = 490 and relocates complexity. One small simplification survives (**B1**, §3).
* **With a different frame: yes — candidate Q4 (§2).** Give every column four cells
  (c, 2c, 4c, 8c, or 3c when 8c is too big). Then one tile — four consecutive exponents —
  replaces triples, fives, sixes and quads, and the main line has no position inequality at
  all. TESTED: every n ∈ [155, 12000], samples to 300000, n = 10⁶ … 10⁶ + 31; 0 failures.
  Its price is a second prime (3) and an end game that is a table of 32 one-line rows by
  n mod 32, found by search. Main line materially simpler; end game not simpler than the
  count exceptions of free sixes. Confidence that Q4 is correct for all n ≥ 155: about 90 %
  (periodic structure, tested through four orders of magnitude). Confidence that it would be
  judged simpler overall after Lean: about 60 %; it depends on the table.

So the research is not concluded by free sixes. What I recommend: finish free sixes in Lean as
planned (it is nearly done and Q4 is unproved); treat Q4 as the leading candidate for the
explainer's proof and decide after a rule for the end game is found or shown impossible.

What would change the verdict: a rule that generates the 32 rows (then Q4 is clearly simpler:
about 8 moves against 23); or a failure of Q4's alignment statement for some class at large n
(then it is dead; nothing suggests this).

## 1. The leads, ranked

| rank | lead | decisive evidence | verdict |
|---|---|---|---|
| 1 | L6 other architecture → **Q4**, columns of four | #columns of height 3 = #multiples of 16 = N/16; window identity leaves 2^8 for every column; TESTED every n ∈ [155, 12000] + samples, 0 failures; identities and two solutions LEAN | **removes concepts** (one tile, no positions); end game **relocated** into a table; CAND |
| 2 | L4 balance → **B1** even orders | D ≡ Σ positions of the odd exponents (mod 2); TESTED on free sixes: every n ∈ [438, 8000], samples to 300000, 0 failures | **improves understanding (small)**; cheap; TESTED |
| 3 | L1 free fives → **SS** single slide | five without S as a run family; TESTED every n ∈ [490, 12000], samples to 300000; solutions n = 32, 34, 48, 52, 94, 129 LEAN | works; **relocates** (trade (h′), radius rule (d)); tally 23/14/6/8/12 against 23/16/5/9/12, of which −1/−1 is B1 |
| 4 | one common operation (adj. 6) | U's ghost corner: triple = quad with a ghost, five = six with a ghost; head rule "pad odd columns, dominoes in twos, one group of three" | inside the old frame it unifies definitions and removes no layout device; Q4 is the frame where the ghost is a real cell |
| 5 | L5 threshold | free sixes' rules fail last at n = 122 and, by the square rule alone, 437; Q4's at 154 | §6; presentational |
| 6 | L1 "fold alone" | height-3 columns exceed the fold's labels for 2086 of 5563 n in [438, 6000] | DEAD (count) |
| 7 | L1 "five from leftovers" | odd size ⇒ one ghost corner | DEAD (N's A4, U §1.6) |
| 8 | L3 avoid the window quad | Z/2 invariant following n mod 16 | DEAD in the old frame; absent in Q4 |
| 9 | L2 one rule for the count classes | 1 in a tile needs \|O\| odd, 1^(2^t) needs \|O\| even | DEAD as a device |
| 10 | L4 orientation by symmetry | one fold triple weighs ≈ 7N/6, the bank reaches ≈ 0.41N | DEAD in the old frame; in Q4 equal columns do cancel in pairs |

## 2. Best candidate: Q4 — every column has four cells (TESTED; identities LEAN)

Full statement, comparison list and the n = 64 example: `CANDIDATE_Q4.md`.

**Layout** (N = 2n; j ∈ {0..3} from the table):

| part | members | at n = 4096 |
|---|---|---|
| A-columns c, 2c, 4c, 8c | odd c ≥ 3 with 8c ≤ N, except the j largest | c = 3 … 1023 (511) |
| B-columns c, 2c, 3c, 4c | the other odd c ≤ N/4 | c = 1025 … 2047 (512) |
| column 1 | 1 … 2^k1, k1 = 3, 4, 1, 2 for n ≡ 0, 1, 2, 3 (mod 4) | 1, 2, 4, 8 |
| run O′ | odd > N/4, not a cell 3c; zones of step 2 / gaps 2,4 / step 2 | 2049–3073, 3077–6139, 6143–8191: 640 windows |
| run V | ≡ 2 (mod 4), > N/2 | 4098–8190: 256 windows |
| run M | multiples of 16 outside column 1, and j strays 8c | 16–8128: 127 windows; 8144, 8160, 8176, 8192 go to column 1 |
| B takes | blocks of four windows from the bottom of O′, sides + − − + | 128 blocks |
| A takes | the other windows, from the largest value down on the lighter side; two coins | 509 windows + 2 coins, remainder 0 |

**Identities** (LEAN, `Q4Identities.lean`; window a, a+g, a+g+h, a+2g+h):

    c^a (8c)^(a+2g+h) = (2c)^(a+g) (4c)^(a+g+h) · 2^(h+3g)          256 for g = h = 2
    (3c)^a (4c)^(a+2g+h) = c^(a+g) (2c)^(a+g+h) · 6^a · 2^(h+3g)
    6^a · 6^(a+3s) = 6^(a+s) · 6^(a+2s)                               the block + − − +
    2^(x+6) · 4^x = 8^(x+2)                                           column 1, n ≡ 0 (mod 16)

**Parities.** None in the main line: all window values are even powers of 2 and the table's
remainders are even, so the remainder before the coins is even (observed ≤ 8); two coins reach
every even value up to 20. The number of B-columns mod 4 decides whether one six
(windows 0, 2, 6 against 1, 3, 4) and one three (first and third O′-window against the second
V-window: s + (s + 16) = 2s + 16) are used; with the present table 26 of 32 classes use one.
The count of leftovers at the top of each run (lengths mod 4) and the alignment of the windows
at the two zone borders of O′ depend on n mod 32; this is the table.

Alignment (PAPER + TESTED, 46400 cases): with L members of O′ below the least cell 3c, cutting
from the bottom gives symmetric windows iff L ≡ 0, 2 (mod 4), or L ≡ 1 and the number of
B-columns is even.

**The lemma behind it** (LEAN, `Q4Parallelogram.lean`): if α·δ = β·γ and a + d = b + c′ then
α^a δ^d = β^b γ^c′ · (β/α)^(d−b) (γ/α)^(d−c′); the factor depends on the two shapes only.

**Positions and margins.** There are no position inequalities. The one capacity statement:
the windows of O′ and V that lie in blocks of four are at least as many as the B-columns.
At n = 4096: 892 against 512 (spare 380; O′ alone 124); least spare for n ∈ [4096, 12000]
step 5: 369 (`q4_margins.py`). Leading order: 7N/64 windows against N/16 columns.

**Tests.** `q4t.py` (rules + table, no search): every n ∈ [8, 12000]: 11887 ok, 106 failures,
last failure 154; 757 samples to 40000 and 65 to 300000: 0 failures; n = 10⁶ … 10⁶ + 31: 0
failures. `Q4Examples.lean`: the solutions for n = 64 and n = 93 against the specification,
no axioms.

**Concepts, before → after** (N's tags: moves / CHOICE / CONSTANT / EXCEPTION / HIDDEN):
free sixes 23 / 16 / 5 / 9 / 12 → Q4 8 / 5 / 2 / 3 + the table (32 rows of 4 kinds) / 5.
Gone: triples, fives, sixes, fold, slide, gaps, shifts, heads by height, re-cut, loose
exponent, square, window quad, nine position inequalities, n₀ = 4096. New: the cell 3c and
the second charge, + − − +, six and three, strays, the table.

**Five sentences.** (1) Sort the numbers into columns c, 2c, 4c, 8c, using 3c when 8c does
not exist, so that every column has four cells; the other numbers are the exponents, in three
arithmetic runs. (2) Four consecutive exponents on a column c, 2c, 4c, 8c — outer two against
inner two — cancel everything except a fixed power of two: 256 for consecutive odd numbers,
whatever the column. (3) So such columns cancel in pairs, one on each side. (4) On a column
c, 2c, 3c, 4c the same window leaves 6^a · 2^k, and four columns on equally spaced windows
cancel as + − − +, because a + (a + 3s) = (a + s) + (a + 2s). (5) The handful of exponents left
at the tops of the runs and the powers of two close by one fixed identity per residue of n
mod 32, and two columns with a reordered window pay the last even remainder.

**Lean obligations relative to `Free6/`.** New: the frame with the cell 3c as a partition of
1..2n (`LN/TileFrame` does not cover it); the layout as a permutation in 32 classes that
differ in constants; alignment at the zone borders; the block count; the sign-greedy
remainder; 32 row identities. Not needed: valuations (each tile is a ring identity
"left = right · 2^p · 6^q"), positions, covers of gaps, parity switch. I did not start it;
my guess is a development of the size of `Free6/`, simpler per file, plus the table.

## 3. B1 — even orders, no parity switch (PAPER + TESTED)

**Lemma.** For a tile on consecutive cells, D = Σ position·sign·exponent ≡ Σ of the positions of
its odd exponents (mod 2). *Proof.* Reduce each term mod 2. ∎

So D is even as soon as the odd exponents sit on positions with an even sum:

| tile | order, bottom to top | D |
|---|---|---|
| fold triple | s, v, b | −(2s + v) = −(4σ + 4a − 4), the same for all |
| slide triple (unchanged) | s′, v′, b′ | b′ − s′ = 4(c + h + ι), the same for all |
| 1-triple | 1, N − 2, N − 1 | −N |
| five | v, x, b + 4, x + 4, s | 2x + 2s − 2v + 4 |
| free six with a V-domino (unchanged) | x, x+2, w+4, w, x+6, x+4 | 2 − w |
| quad inside one chain (unchanged) | — | even |
| window quad; hole pair against a V-domino | the two odd exponents two cells apart | 2w + 6; 2(o − w) + 4 |

One restriction: a six made of six odd exponents has odd torque in every order (0 + … + 5 = 15).
So the sixes must take V-dominoes and the fives the re-cut pairs. N's builder does this, and
there are enough (v ≥ H + 1 is the field `w` of `Position6`).

*What it removes.* The parity switch (NARRATIVE Stage 12 and A6; U's F4 "the parity of Σ D must
be set by hand"). Both triple families now have constant torque, so each cancels in pairs.
*TESTED.* `b1.py --free6` = N's builder with four orders changed and the switch deleted (an odd
torque raises Fail): every n in [438, 8000], 0 failures (`data/b1_free6_438_8000.txt`); 865 samples to 40000 and 65
to 300000, 0 failures (`data/b1_free6_samples.txt`); on
[3, 437] it gives 329 passes, the same number as the unchanged builder.
*Lean obligations relative to `Free6/`.* `Layout`: three orders; delete `switch` and `core`;
`sixPairs := d4.take H`, `fivePairs := d4.drop H` (today the fives come first, so sixes can be
all odd). `Balance`: new D formulas; `hpar6` becomes "every block is even"; `hM6` is unchanged
(|D| ≤ 3N holds for the new orders); `hsmall6` and `BankSpec6` unchanged. `Cover`: exponent
lists up to permutation only. `Position`, `Parity`, `Pack`: unchanged.

## 4. Candidate SS — single slide, run fives (TESTED; verdict: relocates)

Details, layout, parities, margins and the adjustment-6 comparison: `CANDIDATE_SS.md`.
One motion (slide) and fives made of runs (x + (x + 2F) + (x + 4F) = y + v), no fold, no re-cut.
"Runs add up": 2 + 2 = 4 (triples), 2 + 2 + 2 = 2 + 4 (fives), 4 = 2 + 2 (sixes).
TESTED with B1 and the square rule p² ≤ 15N/16: every n ∈ [30, 12000]: last failure 489;
samples to 300000: 0 failures. Solutions at n = 32, 34, 48, 52, 94, 129 are LEAN against the
specification (`Example32.lean`, `Closeups.lean`); the identities and the parity lemma are LEAN
(`SSIdentities.lean`). It needs a trade in the packing (8 = 3 + 5 on one column) and a rule for
the slide's radius. Tally 23 / 14 / 6 / 8 / 12; without B1's share: CHOICE −1, CONSTANT +1.
That is relocation. I do not recommend moving the Lean target to SS. Its n = 32 example is the
smallest example of the old frame that shows slide, five, six and quads.

## 5. The dead leads inside the column frame, in one paragraph each

**Fold alone, slide alone (L1).** A triple holds one element of V. A fold s + v = b has
v < 3N/4; a slide s + b = v with b > N/2 has v > 3N/4. Each family owns half of V, ≈ N/16.
Columns of height exactly 3 number ⌊N/16⌋ + b₂; `counts.py` gives c₃ − |V ∩ (N/2, 3N/4)| ∈
{−1, 0, 1}, positive for 2086 of 5563 n, and T − |V_half| ≥ 2 for every n in [438, 6000].
**Window quad (L3).** Slide triples, O-dominoes, pairs of difference 4, run fives and free sixes
hold an even number of exponents ≡ 1 (mod 4); fold triples and quads o + o′ = v + v′ an odd
number. The parity of what is left follows n mod 16 (CL), so some tile of odd type must be used
conditionally. (h) could do it, but (h) is already spent on the slide's length.
**Count classes (L2).** No new device. The four behaviours are the four values of (|O| mod 2,
free V mod 2); CL's statement "the number 1 absorbs the odd tops" is already the uniform rule.
**Symmetry instead of the greedy (L4).** Runs cancel in pairs or fours (U §1.6), but a family of
odd length leaves one tile, and one fold triple outweighs the whole bank.

## 6. L5 — the threshold and the small cases

TESTED (N's `build.py --free6`, n ∈ [3, 437]): for n ≢ 1 (mod 4) the last failure is n = 122.
For n ≡ 1 (mod 4) the last failure that is not the square is n = 85; the 30 failures in
[209, 437] are all "the largest odd square ≤ n is not among the slide's free centres". So 438
is the square rule; everything else works from 123.

In Lean, n₀ = 4096 enters in three places: (1) `base_params` — `13 ≤ tl`, `63 ≤ p`,
`64·p ≤ n` — with the C3 bounds; (2) the constants of `pos_P4`, `pos_P5`, `pos_r4` (margins
400, 608, 400, chosen for 4096); (3) the hypothesis `4096 ≤ P.n` carried by `Params.Base` and
`Facts` in the cover and parity proofs (I did not audit which steps use it). The specs
`Position6`, `Parity6`, `BankSpec6` themselves are closed arithmetic in `params n`.

* *Analytic threshold lower.* CL's paper threshold is N ≥ 2000; the square needs N/12 against
  2.83√N, positive from N ≈ 1200. So a theorem for n ≥ 1024 looks reachable by re-tuning (1) and
  (2) — an estimate, not checked in Lean. It would cut the certificates from 4093 to 1021.
* *n ≥ 438 by the construction.* The window [438, n₁) needs the 17 spec fields evaluated in the
  kernel for each n, and (3) restated without 4096. That replaces 3658 certificates by 3658
  evaluations: the computation moves, it does not shrink.

Q4 for comparison: its rules with the table work from n = 155 (TESTED), and 46 smaller orders
from n = 93 pass.

Recommendation: do neither for the proof. State the facts in the explainer: proved from 4096,
the rules work from 438, and the cause of 438 is the square.
