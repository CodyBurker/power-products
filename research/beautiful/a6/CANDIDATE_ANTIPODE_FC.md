# CANDIDATE — ANTIPODE + FREE COLUMN (Agent A2, adjustment 6)

Status: rules **CAND**; builder **TESTED** (exact, no search; §4); new local identities **LEAN**
(`lean/AntipodeFC.lean`, 6 statements); not a Lean proof of the conjecture. It reuses the verified
frame, C's free column (crumbs, `FC/`), K's closure and coin change (`k6/scripts/coins_fc.py`), and
from Antipode the pairing, the diagonal and the loaded pairs. Implementation `scripts/antipode_fc.py`.

## 1. The rules (only d = #cells − #exponents ∈ {−1, 0, +1}; no n mod 8 or 16)

1. **Count.** d = +1: the cell 2^t is a crumb. d = −1: (p²)^n = p^(2n), p the largest odd number
   with p² ≤ 3n/2 (C's square, the form of `FC.solution_of_crumbs`); column p starts at 2p.
2. **Antipodes.** The remaining odd exponents o₀, …, N−1 (hole p² allowed); if their progression
   has odd length its top N−1 is left free. Pair from the outside in, sum C = o₀ + top.
3. **Diagonal.** Each pair whose difference is a free even exponent v gives x + v = x̄ (≤ T of them;
   never binding for n ≥ 109). Count a ≈ N/16. Order (x̄, v, x): torque **C** for every triple.
4. **Loaded pairs.** The top F + 2H small numbers whose pair is intact and double free:
   five {2x, x̄ ‖ x, y, ȳ} (y: the innermost pairs above S), six {2x, x̄, y ‖ x, ȳ, 2y}.
5. **The missing triples** (k = T − a ≈ N/240 + O(1), always > 0 for n ≥ 109): one small slide
   x + (x + D) = 2x + D, D = 2k rounded up to a multiple of 4, its y-run ending just below the
   loaded numbers. Torque D. (`--scan`: minimal triples x + (x+4) = 2(x+2), torque 4; same
   threshold but up to 51 V-runs.)
6. **Closure** (C/K): everything unused is free — a broken pair's widow included; free runs are
   cut into coins from the bottom, a rest of 2 is a domino, dominoes pair into quads, the odd one
   out and single rests are crumbs; crumbs on column 1 (largest on the cell 1, sides alternate).
7. **Signs.** Every family + − − + (a linear family cancels in each foursome); coins torque 0.
8. **Change.** R = what is left. (i) notes: round(R/2C) diagonal triples change side, |R| ≤ C;
   (ii) **re-orders**: while R is odd or beyond coin range, one diagonal triple goes from torque C
   to 2C − 3x (change C − 3x, odd, ≈ N/8…N/2), x the nearest; (iii) coins in orders 10, 8, 6.

**Deleted from Antipode:** §F (loose rule, 1 + (N−2) = N−1, 1^(2^t), the class table), the parity
law (the open outermost pair), the count of minimal triples by n mod 8, the echo quads and widows
(a widow is just a free number), the sevens, "any two pairs form a quad" (no longer used: quads
are coins), the greedy over all tiles and the bank. **What remains of greedy/bank/switch:** the bank
→ K's coin change; the parity switch → the first re-order (`diag_reorder_odd`); the greedy → at
most 4 re-orders (observed 0–3 for n ≥ 4096), each "the triple whose C − 3x is nearest".

## 2. Worked examples (the rule works for n = 21, 22, 30, 35, 42, 43, 46, 57 below 60; none ≤ 20)

**Smallest, n = 21** (d = −1): 25^21 = 5^42; odd row 11…41 without 21, 25; C = 52; diagonal
11 + 30 = 41, 13 + 26 = 39, 15 + 22 = 37 (a = T = 3, no slide); coin 27‖29‖31‖33; crumbs
38, 35, 34, 23, 19, 17 fill column 1 (1 … 32); one note, one re-order. Exact check OK:

    1^38 4^34 6^27 10^37 12^33 14^26 16^19 18^30 25^21 28^13 36^11
    = 2^35 3^29 5^42 7^39 8^23 9^41 20^15 24^31 32^17 40^22

**Richest small one, n = 30** (all devices but six and square): N = 60, d = +1, O = 17…59, C = 76, T = 4, F = 1, H = 0. Diagonal: 17 + 42 = 59, 19 + 38 = 57,
21 + 34 = 55 (a = 3). Five: 58 + 47 = 29 + 31 + 45. Slide (k = 1, D = 4): 23 + 27 = 50. Coin
33‖35‖37‖39; domino quad {41, 43 | 49, 51}; crumbs 54, 53, 46, 32 (= 2^t), 25 on 1, 2, 4, 8, 16.
Change: 2 notes, 1 re-order, 0 coins. Exact check OK:

    1^54 3^58 4^46 6^47 9^23 10^33 14^41 16^25 20^39 22^21 26^38 28^51 30^42 36^27 44^34 52^19 60^17
    = 2^53 5^35 7^43 8^32 11^55 12^29 13^57 15^59 18^50 24^31 40^37 48^45 56^49

## 3. Comparison (adjustment 6 §3) — against Free Sixes (FS) and K's coins+crumbs (K)

| item | Antipode+FC | vs FS | vs K |
|---|---|---|---|
| concepts eliminated | fold/slide split a, c, h; intervals, gap parities, window, hole pair, re-cut; loose table; 1-triple; 1^(2^t); n mod 8 | all of these | — (K eliminates the same) |
| concepts introduced | antipodal pair, sum C; diagonal; loaded pair (flip-and-double); crumbs; re-order | 5 | K: linear family/foursome, crumbs, notes. **+2** (pair/C, re-order); the diagonal and the slide are two triple families where K has one |
| exceptions (N's tags) | square (d = −1); 2^t crumb (d = +1); odd progression → top free; odd one out of a run; odd R → re-order | 9 → 5 | K 4. **+1** (the odd progression) |
| independent choices | columns; bases; p; crumb order/sides; outside-in + top dropped; outermost diagonal; loaded = top of S; plain = innermost; five shape; six = consecutive loaded; slide place, D; coins from bottom; signs; nearest-x re-order; coin orders | 16 → ≈ 15 | K ≈ 12. **+3** |
| hidden bookkeeping | base count; T, F, H with log errors; a ≈ N/16 and k = T − a > 0; crumbs ≤ 10 (O-runs ≤ 7, V-runs ≤ 3 observed); cover of ≈ 12 intervals (diagonal both ends + doubles, loaded + partners + doubles, plain pairs, slide x/y/w, free runs); R bound; notes ≤ triples on a side; re-order and coin capacity | 12 → ≈ 11 | K ≈ 9. **+2** |
| capacity inequalities | (1) F + 2H loaded above the diagonal zone (≈ N/30 of ≈ N/16); (2) F plain pairs above S (N/60 of N/16); (3) slide 2k + D ≤ middle zone (≈ N/60 of ≈ N/32); (4) crumbs ≤ t − 2; (5) notes; (6) re-orders ≤ 4 cover |R| ≤ C ≈ 1.25N; (7) coin capacity ≈ 0.42N ≥ rest; (8) square p² in a free stretch | 9 → 8 | K 6 (one tight: N/127). Ours have slack ≥ N/32 except (6)–(7), which are tight by design |
| certificates | rule works for every n ∈ [109, 12000] + sparse/2-powers (§4); 65 failures ≤ 108 | FS 438 | K 181; **better threshold** |
| smallest example | n = 21 (then 22, 30) | FS 39 | K n = 11. **worse; nothing ≤ 20** (notes 2C are too coarse for 1–3 triples) |
| visual | the folded odd row; triples are vertical coincidences (difference = even exponent); fives/sixes pick up their own double | better | K's three parallel strips are one picture too; ours needs the fold *and* a small strip |
| Lean | local identities LEAN (`Antipode.lean` 19, `AntipodeFC.lean` 6); layout/cover/room/balance CAND | — | K: identities LEAN + 4 examples by `decide` |
| complexity moved | out of the odd track (pairing makes triples/fives/sixes canonical) into the **change**: one triple torque is C ≈ 1.25N, not K's Δ ≈ N/7.5 | | |

**Tally (N's rules, author's draft, not cold):** square 3.0 (identity, p, hole → widow), loose 1.25,
crumbs 2.75, odd progression 1, frame 3.5, triples 4.5 (pairing, diagonal, slide k and D), fives/sixes
4.0, runs/cover 2.0, scale 8.0 (signs, notes 2C, re-orders, nearest x, bound 4, coins), room/small n
5.0: **≈ 35** (FS 42, C 34.5, K ≈ 28). By column: moves ≈ 20, choices ≈ 15, constants 4, exceptions 5,
hidden ≈ 11.

## 4. Evidence (`data/EVIDENCE.md` E11–E13)

Implementation `scripts/antipode_fc.py` (commit 8c01d98), no search, no fallback, `Fail` on any
violated obligation; verifier `build_n.verify` (permutation of 1..2n, prime-by-prime equality).
* every n ∈ 3..12000: 11936 ok, 62 failures, all ≤ 108 (board 2, square 5, slide room 12, notes 14,
  re-orders 32). **Every n ∈ [109, 12000] passes** (K: [181, 12000]; FS rules: from 438).
* around 2^14, 2^16 (43 values): 0 failures; sparse sample 12001 + 4999i to 10⁶ (198 values): 0 failures.
* n ≥ 4096: re-orders 0–3, O-runs ≤ 7, V-runs ≤ 3, crumbs ≤ 10 except **n = 10417, 11441: 11 crumbs** (E13).

## 5. Verdict

**Antipode+FC is not simpler than K's three strips; it needs more residual devices.** Precisely:
(1) *two* triple families where K has one: the diagonal holds a ≈ N/16 triples (at most N/16 by
any orientation, O2 of `CANDIDATE_ANTIPODE.md`) while the columns need T ≈ N/15, so a second
family (a K-slide of k ≈ N/240) is unavoidable; (2) *two* change denominations where K has one:
the only constant torques of a diagonal triple are ±C (`diag_orders`), so notes are 2C ≈ 2.5N
and leave up to C ≈ 1.25N, more than the coins pay (10·#O-coins ≈ 0.42N, measured at n = 4096, 8000, 12000); a re-order stage (≤ 4 triples,
nearest x) is needed — a residual greedy; (3) one more parity exception (odd progression). It is
better on threshold (109 vs 181) and its fold picture is a genuine visual asset; it is worse on
the smallest example (21 vs 11). Best use: the diagonal as the *picture* of where triples come
from; K's strips as the *proof*.

## 6. Lean plan (through `FC.solution_of_crumbs`, `exp/fc-lean`)

Inputs: `p` = `Slide.sqp n` (same square), `cr` = crumbs. **First blocker:** `room_of_le` and
`torque_le_of_le_ten` assume r ≤ 10, and n = 10417, 11441 have 11 crumbs; `Room` itself (r + 3 ≤ t + 1)
still holds, so a `room_of_le` with r ≤ t − 2 (and a torque bound for r ≤ log₂ N crumbs) is needed,
or fewer runs (the generic bound `length_crumbsOf_le` gives #Os + #Vs + 4 ≈ 14 here);
T3 = diagonal ++ slide (`c3`), T5 fives, T6 sixes, Q = coins ++ domino quads (`closure_shed_runs`);
`hexps` = cover of ≈ 12 intervals (antipode pairs via `antipodePairs_perm`); scale: `hF`… as in
`Free6/Balance` but with fixed signs + notes + re-orders + coins, so the greedy hypotheses `hg`
are replaced by an explicit remainder bound — `solution_of_inventory_offset` still asks for the
greedy form, so either the re-order stage is expressed as a greedy over the diagonal triples
(torques C − 3x ∈ (N/8, N/2): the baseline's `hg` shape), or a K-style `coin_change` frame is used.
