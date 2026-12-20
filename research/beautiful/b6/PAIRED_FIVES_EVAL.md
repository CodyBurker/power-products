# PAIRED_FIVES_EVAL.md — evaluation of the owner's paired fives (Agent B, adjustment 6)

Status words: **LEAN** = kernel-checked here; **CAND** = paper argument; **TESTED** = exact
computation with the evidence record of §7. Nothing below is established except the LEAN items.
Baseline for every comparison: Free Sixes (FS), `Free6/Layout.lean`, Agent N's `build.py`.

**Decision: PURSUE** — as the layout change "every five in an identically balanced pair", best in
the form of candidate PAIRS (`CANDIDATE_PAIRS.md`), where the same idea also covers the sixes.
Not to be adopted before the layout is re-verified in Lean (§6 gives the cost).

## 1. The local identity — LEAN

`lean/PairedFives.lean` (commit cd438c1; `lake env lean`, no errors, no `sorry`; axioms
`propext`, `Classical.choice`, `Quot.sound` only). For all s, v, d, x with 2d ≤ v, b = s + v:

    A = [s,     −(b − d), v,      x,      −(x + d)]        pairA
    B = [s + d, −b,       v − 2d, x + 3d, −(x + 2d)]       pairB

| claim | theorem |
|---|---|
| both signed sums are 0 | `pairA_ssum`, `pairB_ssum` |
| D(A) = D(B) = v − s − x − 3d | `pairA_D`, `pairB_D`, `pair_same_D` |
| turning B over negates its torque; the pair balances at any two starting levels | `pairB_flip_D`, `pair_balance`, `pair_balance_at` |
| the ten exponents = the two triples {s, v ‖ s+v}, {s+d, v−2d ‖ s+v−d} and x, x+d, x+2d, x+3d, permuted; distinct if those are | `pair_exps`, `pair_nodup` |
| neighbours of the A-run (`aPairs`) are the case d = 2 | `fold_neighbours` |
| the note's example s = 45, v = 110, d = 2, x = 73, D = −14 | five `example`s by `decide` |

## 2. Every exponent at n = 87 (F = 2) — TESTED

N = 174. O = odd numbers 45..173 (65), V = 90, 94, …, 174 (22). `data/account_n87_*.txt` list every
column. z = 173 sits on the cell 1.

| block | FS | paired fives (d = 2) |
|---|---|---|
| fold s 45..55, v 90..110 | same | same |
| fold sums b = 145..155 | 145..151 for the triples; **157, 159 = b + 4 for the fives**; 153, 155 freed: the *domino island* | 145..155, all used as sums: fives 0 and 1 **exchange** 155 and 153 |
| slide s′ 57..71, b′ 89..103, v′ 146..174 | same | same |
| free O | 73..87, 105..143, **{153, 155}**, 161..171 | 73..87, 105..143, 157..171 (three runs, lengths 8, 20, 8) |
| W = 114..142 (four V-dominoes) | two for the fives, two for the sixes: **nothing left** | none for the fives |
| fives | {45, 110, 142 ‖ 159, 138}, {47, 106, 134 ‖ 157, 130}: D = −91 and +77, into the greedy | A = [45, −153, 110, 73, −75], B = [47, −155, 106, 79, −77], D = −14 each, opposite sides: **0** |
| re-cut coins | 0 here (1301 of the 1329 n built in 150..1500 need some) | never |

Old shifted sums: gone. The domino: gone (the b-block is one run). Parity switch: not needed at
n = 87 in either version. Unused triples: fold 2..5 (torques 35, 41, 47, 53) and the 8 slide
triples (all 32) — they balance among themselves, §5. Short runs: one pair needs four
consecutive odd numbers; always available when FS has a coin. Odd F: §4.

With paired sixes as well (`lean/PairedSixes.lean`, LEAN: twelve consecutive odd numbers are two
sixes of equal torque 16 − x): sixes [105, −107, 109, −111, −113, 117] and
[115, −121, −125, 123, 127, −119], D = −89 each; W is two V-coins; **every tile of n = 87 is
balanced by an identity**: 4 slide pairs (32 − 32), fold + − − + (35 − 41 − 47 + 53 = 0), the two
fives, the two sixes, all coins in the zero order. Total torque 0 with no greedy, no bank, no
switch (`data/account_n87_cut.txt`, exact check OK).

## 3. d = 2 or d = 4; odd progressions or the W run — CAND

* **d = 2, neighbours (i, i+1), a coin x, x+2, x+4, x+6 of odd numbers.** Two odd numbers per five
  (as FS), taken from the coins, which are plentiful (≈ 0.05 N). The fives stop competing with the
  sixes for W. This is the variant tested.
* **d = 4, indices two apart, W as the source.** x, x+4, x+8, x+12 are two V-dominoes: one
  V-domino per five, exactly FS's consumption, so the shortage that forces the re-cut stays.
* **d = 4, indices (0,2), (1,3), odd numbers of step 4.** x, x+4, x+8, x+12 and the interleaved
  x+2, x+6, x+10, x+14 serve two pairs from eight consecutive odd numbers — the same consumption
  as d = 2, but fives come in fours, so F mod 4 gives three exceptional cases instead of one.
  One example checked by hand: s = 45, v = 110, d = 4, x = 114 gives A = [45, −151, 110, 114, −118],
  B = [49, −155, 102, 126, −122], D = −61 each (the Lean theorem covers all d). Not swept.

Verdict: d = 2 with a coin. d = 4 has no advantage found.

## 4. The cost: the parity of F — TESTED in three forms

A lone five cannot contain a complete fold triple (s + v − b = 0 would force the two other
exponents to be equal), so an odd F needs something else. Three ways, all implemented in
`scripts/build_pf.py`:

| mode | rule for odd F (and odd H) | 39..4200, FS balance | re-cuts |
|---|---|---|---|
| `fs` (reference; N's `build.py`: 70 failures, last 437) | — | 68 failures in 39..1500, last 437 | 1342 of 1462 n |
| `overlay` | fold triple 0 is one old FS five (b₀ + 4, one pair of difference 4) | 62 failures, **last 437** | **0** |
| `pairs` | overlay + sixes in pairs (three coins → two sixes), one old six if H is odd | 71 failures, **last 437** | **0** |
| `cut` | **no old tile**: if H is odd one column of height 6 takes two triples; if F is odd one column of height 8 takes a triple and a five | 128 failures, **last 525** | **0** |

All failures above n = 150 in `overlay`/`pairs` are FS's own square failures (p² not free), the
same n as in FS. In `cut` the last failure is also a square failure (n = 521, 525): two more
triples per cut move the blocks slightly.

`overlay` keeps every FS concept alive for one tile (b + 4, pair of difference 4, domino island
{b₀, b₀ + 2}); `cut` removes them all and pays with two packing exceptions.

## 5. Does the exchange extend, and does it reduce the greedy? — LEAN identities, TESTED globally

* **Sixes** (new): `sixA x`, `sixB x` — twelve consecutive numbers of one parity split into two
  sixes, B the mirror image of A as a signed set, D(A) = D(B) = 16 − x. LEAN
  (`six_balance_at`, `six_exps`, `six_nodup`). No V-domino, no pair of difference 4.
* **Triples**: the slide triples all have D = b′ − s′ (`slide_D_const`); the fold triples in the
  order (−b, v, s) all have D = v + 2s (`aPairs_D_const`); two of one run balance
  (`slide_pair_balance`, `fold_pair_balance`). LEAN.
* **Coins**: zero order (FS, LEAN).
* So every family balances two by two. What is left is the **lone set**: a fold or slide triple
  when their number is odd, the 1-triple (n ≡ 2 mod 8), and the quads that are not coins (two
  dominoes from different runs; the window quad). TESTED (`scripts/lone.py 526 4200 cut`): the lone
  set has 0–5 tiles; it is **empty for every n ≡ 7 (mod 16)** (230 of 3675 n; n = 87, 135, 151 are
  small instances); the least signed sum of the lone torques is of order N (median 0.76 N, max
  1.21 N at n = 542). A residual of order N from a bounded number of tiles therefore remains and
  needs one adjustable device: FS's greedy + bank still works on the reduced list (table above),
  or the triples as one ruler (`CANDIDATE_PAIRS.md` §2 (b): the fold torques continue the slide
  torque in steps of 6; rules work from n = 603; E15).
* With the balance "identities only" (any other tile with torque is an error) the construction
  is exact for every n ≡ 7 (mod 16) from 135, every n ≡ 14 from 222 and, with the slide shifted
  by 4, every n ≡ 8 from 216, up to 4200 (E14). For these n the greedy, the bank and the parity
  switch are **eliminated**; for the other 13 classes they are *reduced* to a bounded lone set.

## 6. Cost against `Free6/Layout.lean` and `Slide/Layout.lean` — CAND

Definitions that disappear in mode `cut` (in `overlay` they stay, applied to at most one tile):
`fives`/`aFives`/`fiveBlock` (b + 4), `domStart` and the piece `(domStart, 1)` of the O-runs,
`pairs4` as a supply for head tiles, `recuts`, `d4`, `fivePairs`, `sixPairs`, `freeSix`, and the
inequality behind `recuts` (W long enough for F + H pairs). `sixBlocks` becomes "the first 3H/2
blocks, three consecutive per pair", the fives take the next F/2 blocks.

New: `pairA`/`pairB` on `aPairs` two by two (done locally), `sixA`/`sixB` (done locally), two
packing exceptions (height 6 → 3 + 3, height 8 → 3 + 5) which change m by 2 each and therefore
a by 4 and c by −2 in every block boundary, and one supply inequality "⌊F/2⌋ + 3H/2 blocks, the
sixes' in threes inside one run" (≈ N/48 needed of ≈ N/19; W is no longer needed by any head tile).

Lean work if adopted: the layout (`Slide/Layout.lean` 341 lines, `Free6/Layout.lean` ~170), the
cover/position proofs that mention the fives' blocks (`Slide/Cover*.lean`, `Position.lean`, about
1500 lines) and the count lemma with the two cuts would be redone; the frame, closure, greedy and
bank are reused unchanged. This is a rewrite of the layout layer, not a patch.

## 7. Evidence records

All runs: `/home/user/power-products/.venv/bin/python`, one core, no search, no fallback; every
success is checked by `build.verify` (the pairs are a permutation of 1..2n and the two products
agree, by exact prime-exponent comparison; n = 87 also by big-integer products).

| # | command (in `b6/scripts`) | implementation commit | range | result / completion line |
|---|---|---|---|---|
| E1 | `build_pf.py 39 4200 overlay -q` | 17d7974 | 39..4200 | `4100 ok, 62 failures, last failure 437; n with re-cuts: 0` (`data/sweep_pf_39_4200.txt`) |
| E2 | `build_pf.py 39 4200 pairs -q` | 17d7974 | 39..4200 | `4091 ok, 71 failures, last failure 437; n with re-cuts: 0` |
| E3 | `build_pf.py 39 1500 fs -q` | 17d7974 | 39..1500 | `1394 ok, 68 failures, last failure 437; n with re-cuts: 1342` |
| E4 | `build_pf.py 39 4200 cut -q` | 8269cb1 | 39..4200 | `4034 ok, 128 failures, last failure 525; n with re-cuts: 0` (`data/sweep_cut_39_4200.txt`) |
| E5 | `build_pf.py 39 4200 cut steelyard -q` | 8269cb1 | 39..4200 | `3892 ok, 270 failures, last failure 858` |
| E6 | `build_pf.py 39 4200 pairs steelyard -q`, `… overlay steelyard -q` | b5b5cca | 39..4200 | last failure 874 / 858 (`data/sweep_pf_steelyard_39_4200.txt`) |
| E7 | `lone.py 526 4200 cut` | 8269cb1 | 526..4200 | lone set sizes 0:230, 1:459, 2:690, 3:918, 4:1149, 5:229; empty exactly for n ≡ 7 mod 16 in the range |
| E8 | `account.py 87 fs / overlay / cut` | 8269cb1 | n = 87 | exact check OK, `data/account_n87_*.txt` |
| E14 | `build_pf.py 39 4200 cut identities -q`; `… identities hx1 -q` | 5b9138d | 39..4200 | `509 ok` (n ≡ 7: 256, n ≡ 14: 253); with `hx1`: `254 ok` (all n ≡ 8) (`data/sweep_identities_39_4200.txt`) |
| E15 | `build_pf.py 39 4200 cut ruler -q` | 5b9138d | 39..4200 | `3995 ok, 167 failures, last failure 602; n with re-cuts: 0` (`data/sweep_ruler_39_4200.txt`) |
| E9 | `paired_sixes.py O12` (exhaustive over splits and orders) | 17d7974 | 12 consecutive odd numbers | 144 zero-sum splits, 31076 (split, order) hits with D(A) = ±D(B) identically; `W2+O10`: none |

Failure count of the verification itself: 0 (no built solution failed the exact check).

## 8. Summary for the scorecard

* Local identity: **LEAN**. Extension to sixes and triples: **LEAN** (local).
* Global rule that disappears: the re-cut (and with `cut`: the shifted sums, the domino island,
  the pairs of difference 4 as a supply, the V-domino inside a six). **TESTED**, not proved.
* Price: the parity of F (and of H): one old tile, or one cut column each.
* Balance: the paired tiles carry no torque; for n ≡ 7, 8, 14 (mod 16) nothing is left to
  balance (TESTED exactly); otherwise a bounded lone set of order-N torques remains, absorbed by
  FS's greedy and bank or by one ruler and one coin.
* **Pursue**; smallest blocking statement in `CANDIDATE_PAIRS.md` §7.
