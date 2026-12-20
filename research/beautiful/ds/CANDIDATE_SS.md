# CANDIDATE_SS — single slide + run fives (Agent DS, adjustment 6 §3 comparison)

Status: **TESTED** (exact check, no search, no fallback: every n ∈ [490, 12000] and samples to
300000). **LEAN** only for the identities and for six individual solutions (scratch files, see §6).
There is **no** Lean development of SS. Verdict of this file: SS is a correct-looking alternative
layout with one triple family; measured by N's tally it **relocates** complexity rather than
removing it (§3), so I do not recommend moving the Lean target to it. Its real gains are a
smaller worked example (n = 32, no exceptional device active) and fewer position inequalities.

Baseline: free sixes as written out by Agent N (`origin/exp/beauty-n:research/beautiful/n/PATH_FREE_SIXES.md`,
23 moves; CHOICE 16, CONSTANT 5, EXCEPTION 9, HIDDEN 12).

## 1. The construction

Same frame as free sixes (columns, tiles, torque, head tile by height mod 4, gadgets by n mod 8,
closure by dominoes, balance by scale and purse). Only the rigid tiles and their layout differ.
σ = least odd exponent, b₀ = σ + 2ε (ε = 1 when n ≡ 1 mod 4), T, F, H = numbers of columns of
usable height ≡ 3, 1, 2 (mod 4), ι = 1 when n ≡ 2 (mod 8).

| rule | statement |
|---|---|
| slide (all triples) | (s − δ) + (s + δ) = 2s. T_s triples; left ends = the T_s odd numbers from b₀, right ends = the T_s odd numbers from b₀ + 2δ, sums consecutive in V. Steps 2 + 2 = 4 |
| run fives | x + (x + 2F) + (x + 4F) = y + v. The 3F odd numbers right above the slide, the F members of V right above the slide's sums, and a run of F odd numbers y that the equation fixes. Steps 2 + 2 + 2 = 2 + 4. No member of S, no triple inside |
| sixes | free, as in free sixes: (w + 4) + x + (x + 4) = w + (x + 2) + (x + 6); V-dominoes from the bottom gap of V, blocks from the top of the gap under the y-run |
| (h′) | the slide needs an even number of triples. If T − ι is odd, the largest column of height ≡ 0 (mod 4), ≥ 8, takes a triple and a five instead of two quads (8 = 3 + 5): T_s = T − ι + h′, F := F + h′ |
| (d) | δ = the multiple of 4 among T_s, T_s + 2 |
| loose exponent, window quad, square pair, hole pair, 1-triple, 1^(2^t) | as in free sixes; the square is the largest odd p with p² ≤ 15N/16, e = σ |

Track O, bottom to top: [e] · left ends · gap (0 or 2) · right ends · fives' three runs ·
**gap A (exactly δ members, an identity)** · y-run · **gap B** (hole p², top N − 1).
Track V: [2e] · **gap W1 (δ/2 members)** · sums · fives' v · **gap W2** (z, N − 2).
Positions at n = 4096 and margins: `VERDICT.md` §3.

## 2. The comparison list of adjustment 6 §3

**Concepts eliminated.** (1) The fold family and with it "two families" (N's Move 9). (2) The
split a + c = m with its two requirements (Move 10). (3) Fives as stretched fold triples, hence
the demand for pairs of difference 4 by fives (Move 11). (4) The re-cut and the order of service
(Move 17). (5) The shift bit h.

**Concepts introduced.** (1) The run five (a second "runs add up" rule, k = 3 runs instead of 2).
(2) The trade (h′): the packing of one column depends on a parity of the layout. In free sixes
the packing layer never looks at the layout; here one column does. This crosses two layers and
is the main conceptual cost. (3) The rounding (d) of the radius. (4) A constant 15/16 for the
square (it must lie above the y-run, ≈ 0.78N, and below gap W2, ≈ 0.97N; "p² ≤ N" fails for
sporadic n up to at least 4857: the hole then meets the window quad, or p² = N − 1 is the loose
exponent).

**Retained unchanged.** Columns and heights; the three gadgets by n mod 8; the loose exponent
rule and its residue sets; free sixes; dominoes → quads; window quad with its two forms; hole
pair; balance (scale, purse, coin values); certificates for small n.

**Exceptions.** Eliminated: re-cut (and, with B1, the parity switch — independent of SS, see
`CANDIDATE_B1.md`). Introduced: the trade (h′). Net 0 (−1 with B1).

**Independent choices.** Eliminated: two families; where the slide ends in V; which triple
switches (B1). Introduced: which column trades. Changed, not removed: where the families sit;
the form and place of the fives; bit h → rule (d). Net −1 (−2 with B1).

**Hidden bookkeeping.** Eliminated: "an even number of dominoes on track O gives an even number
of pairs". Introduced: a column of height ≡ 0 (mod 4), ≥ 8 exists (clear for N ≥ 512; last missing at
n = 190).
Unchanged in kind: the parity of gap W2 needs the parity of F + T, i.e. the count of all
columns, exactly as the parity of W does in free sixes; the cover has about 10 + 6 blocks
instead of 14 + 8.

**Capacity inequalities: six instead of nine.**
1. C1 (the tight one): the fives' v end below the top of V with room for the window domino, z
   and N − 2: N − (v₀ + 4F) ≥ 16 (tested: true for every n ≥ 575; minimum 8 at n = 493, where
   the class of n needs less). Asymptotically the room is N/30 in value (N/120 members); free
   members left over: minimum 2 over 490 ≤ n ≤ 4096 (n = 490); 66 at n = 4096.
2. C2: the y-run ends below N with room for the hole: margin ≈ 0.11N members (min 87).
3. C3: sixes fit twice: 4H ≤ δ (V-dominoes of W1 and blocks of A are both δ/4): min 8, 69 at 4096.
4. C4: the square lies in gap B below W2: y₀ + 2F < p² < v₀ + 4F (min distances 16 and 33).
5. C5: a trade column exists.
6. C6: the slide's sums stay ≤ N: 3T_s ≤ N/4 − O(1) (room N/60 in triples; min 21).
Gap A = δ is an identity, not an inequality. The purse conditions are as in free sixes with the
slide's constant torque 2δ in the role of κ (2δ ≤ 10K: min margin 154; K min 29).
Free sixes' margins are larger in V (101 against 66 at n = 4096): SS is tighter where it is tight.

**Finite certificates.** Unchanged in kind. The untuned rules work for every n ≥ 490 tested
(free sixes: 438) and for 314 of the 487 values below 490. A Lean threshold would again be set
by the estimates, not by the rules.

**Smallest faithful worked example: n = 32** (free sixes: 39). Eight columns, all four shapes,
no exceptional device active, kernel-checked as a `Solution 32` (`Example32.lean`):

| column | tile | cells^exponents (L/R = side) | torque |
|---|---|---|---|
| 1 (cells 2..64) | six | 2^39 R, 4^41 L, 8^38 R, 16^34 L, 32^45 L, 64^43 R: 38 + 39 + 43 = 34 + 41 + 45 | +32 |
| 3 | five | 3^47 R, 6^33 L, 12^35 L, 24^37 L, 48^58 R: 33 + 35 + 37 = 47 + 58 | −18 |
| 5 | quad (coin) | 5^49 L, 10^53 R, 20^51 R, 40^55 L | +10 |
| 7 | quad (coin) | 7^57 R, 14^59 L, 28^61 L, 56^63 R | −8 |
| 9, 11, 13, 15 | slide triples | 23 + 31 = 54, 21 + 29 = 50, 19 + 27 = 46, 17 + 25 = 42 (δ = 4) | −8, −8, +8, −8 |
| cell 1 | loose | 1^62 | — |

Sum of torques 0. What n = 32 does not show, with the smallest n where it appears (each
kernel-checked as a `Solution n` in `Closeups.lean`): 1 + (N − 2) = N − 1: n = 34; δ = T_s + 2:
n = 48; window quad and loose exponent N − 1: n = 52; 1^(2^t): n = 94; trade (h′), square pair,
hole pair: n = 129 (square without hole pair: n = 141, TESTED only).

**Visual and pedagogical.** For: one picture for all triples — V is S doubled, and 2s is the sum
of the two odd numbers δ to the left and right of s; the fives are the same picture with three
runs; a first example with 16 powers and nothing exceptional. Against: the trade interrupts the
"stack: any order" step; the fives' y-run sits where an equation puts it (y₀ ≈ 3N/4), which is
less visible than "stretch a triple by 4".

**Lean status.** Identities and the parity lemma: `SSIdentities.lean` (kernel, standard axioms).
Solutions at n = 32, 34, 48, 52, 94, 129: kernel-checked against `PowerProducts.Solution`
(no axioms). Everything else TESTED. A development would need new `Layout`, `Cover` (about
10 + 6 blocks), `Parity`, `Position` (six fields) and a packing with one trade column — the size of
`Free6/`, on top of the unchanged `LN/` and count lemmas.

**Where the complexity moved.** From the layout into the packing (trade) and into one constant.
The two-family bookkeeping (how many from each family, where the slide ends, pairs for fives,
re-cut) is gone; in its place one column is packed differently when T − ι is odd, the radius is
rounded to a multiple of 4, and the square needs a tuned bound. The parity problem itself did
not shrink: free sixes steers three binary devices ((h), top, window), SS four ((h′), (d), top,
window). Why (h′) cannot be dropped inside SS: `VERDICT.md` §3 and `LOG.md` §8.

**Discovery story from the puzzle.** After columns and tiles: an odd column needs an odd tile,
the smallest is a + b = c. Which such sums come in bulk? The even exponents are exactly the
doubles 2s of the small odd ones, so write 2s = (s − δ) + (s + δ); to use every number once take
a block of centres and δ at least its length; the count 3T ≤ N/4 says the sums stay below N
(T ≈ N/15). The same idea with fives made from triples needs 3(T + F) ≤ N/4, and T + F ≈ N/12
makes that a coin toss (U's zero slack; `counts.py`: it fails for 2290 of 5563 n). So ask for a
five that spends no small number: three runs of odd numbers above N/2 add up, term by term, to
one run of odd and one run of even exponents, because 2 + 2 + 2 = 2 + 4. The rest is forced:
runs between the blocks must be even, which asks for T_s even, δ ≡ 0 (mod 4), and the devices
already known.

## 3. Tally against N's path (same tags, same strictness)

| move of N's path | free sixes | SS (+ B1) |
|---|---|---|
| 2, 3, 4, 5, 7, 8 (frame, gadgets, shapes) | CHOICE 4, EXCEPTION 3, CONSTANT 1, HIDDEN 4 | the same |
| 9 triples | CHOICE 2 (two families; where they sit) | CHOICE 1 (where the slide sits) |
| 10 how many | CHOICE 1 (slide ends at the top of V) | EXCEPTION 1 (trade), CHOICE 1 (which column), HIDDEN 1 (it exists) |
| 11 fives | CHOICE 2 | CHOICE 2 (three adjacent runs; right above the slide) |
| 12 sixes | CHOICE 1 | CHOICE 1 |
| 14 shifts | CHOICE 1 (bit h) | CHOICE 1 (rule d) |
| 15 loose exponent | EXCEPTION 1, CONSTANT 1, HIDDEN 1 | the same |
| 16 square | EXCEPTION 1, CHOICE 2, HIDDEN 1 | the same + CONSTANT 1 (15/16) |
| 17 serve | EXCEPTION 3, CHOICE 1, HIDDEN 1 | EXCEPTION 2 (window, two forms), CHOICE 1 (where sixes take) |
| 18, 19 cover, room | HIDDEN 2, CONSTANT 1 | the same (fewer blocks, six inequalities) |
| 21 balance | CONSTANT 2, EXCEPTION 1, CHOICE 2, HIDDEN 2 | CONSTANT 2, CHOICE 1, HIDDEN 2 (with B1) |
| 22 small n | HIDDEN 1 | the same |
| **total** | **23 moves; 16 / 5 / 9 / 12** | **23 moves; 14 / 6 / 8 / 12** |

Of the difference, −1 CHOICE and −1 EXCEPTION belong to B1 and apply to free sixes as well.
SS alone: CHOICE −1, CONSTANT +1, EXCEPTION 0, HIDDEN 0. That is relocation.

## 4. Test record

| implementation | range | failures | completion line / file |
|---|---|---|---|
| `ss.py`, square 15N/16, even orders | every n ∈ [30, 12000] | 146, last n = 489 | `data/ss_sq1516_even_30_12000.txt` (`COMPLETED`) |
| the same | n = 12001, 12038, … ≤ 40000; n = 40001, 44002, … ≤ 300000 | 0 | `data/ss_sq1516_even_samples.txt` |
| `ss.py`, square 7N/8 (first rule) | every n ∈ [30, 2000]; [2001, 12000]; samples to 300000 | 198 (last 869); 0; 0 | `data/ss_sweep_*.txt`, `data/ss_sample_*.txt` |
| Lean kernel, original `Solution n` | n = 32, 34, 48, 52, 94, 129 | 0 | `Example32.lean`, `Closeups.lean` |

Every run builds by rule only and checks the result against the original statement
(permutation of 1..2n; equality prime by prime, and by big-integer products for n ≤ 3000 in
single-n mode).

## 5. What blocks completion, and what I would combine it with

Nothing mathematical is known to block SS: the six inequalities of §2 follow from the count
estimates |T − N/15|, |F − N/60|, |H − N/120| = O(log N) that the verified proofs already have.
The smallest precise open statement is C1 with explicit constants:
**for every n ≥ 575, N − (2b₀ + 2δ + 4T_s + 4F) ≥ 16** (TESTED for every n ≤ 12000; no paper
proof written; it is N/30 − O(log N)). What blocks it as a *proof* is the missing Lean development, and the tally says
that development would not make the proof simpler.

Combine: B1 (even orders) with free sixes — that is the one change I recommend. From SS, take
the worked example n = 32 only if the explainer were rebuilt on SS; for the verified proof the
faithful example stays n = 39.
