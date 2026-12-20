# A6 LOG — Agent A (adjustment 6): conservation-preserving construction

Branch `exp/adj6-a-conserve`. Status words: LEAN / CAND / TESTED. Times UTC, 2026-12-20.

## 04:37–05:00 Reading + first paper round (all CAND until tested)

Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, N's ONE_PAGE / PATH_FREE_SIXES, OBSTRUCTIONS, DISCOVERIES.

Ideas found on paper, in the order they appeared:

1. **A block of triples is a triple of blocks.** Three runs X, Y (odd) and W (track V) of the same
   length k whose *centres* are zero-sum (c(X) + c(Y) = c(W), or c(X) + c(W) = c(Y)) split into k
   triples. k = 2: an "aligned six" = two triples; k = 4: three coins = 4 triples = 2 sixes =
   3 quads = (5, 4, 3). So 6 → 3 + 3, 6 + 4 → 5 + 5 (swap the two v's of adjacent triples and pay
   the misalignment ±2 with two dominoes) are coverage-preserving local exchanges.
   But: "every gap is even" is exactly "all blocks are aligned to one domino grid" — this
   rephrases gap management, it does not remove it.

2. **Antipodal pairing (the main lead).** Let O' = the odd exponents to be tiled, an even number
   2P of consecutive odd numbers o_0 < … < o_{2P−1}. Pair them from the outside in:
   {o_i, o_{2P−1−i}}. All pairs have the same sum C; the differences are 4P−2, 4P−6, …, 6, 2:
   **every number ≡ 2 (mod 4) up to the maximum, exactly once**. Track V consists of numbers
   ≡ 2 (mod 4). So every v ∈ V with v ≤ D0 := o_{2P−1} − o_0 meets exactly one antipodal pair
   with difference v: a triple {x, v ‖ C − x}. And *any two* other pairs form a quad (equal sums).
   The odd track never has to be cut into runs: no gaps, no gap parities on O.
   The phase condition "the differences are ≡ 2 mod 4" is the same as "|O'| is even", which is the
   forced parity law (every tile has an even number of odd exponents).

3. **Flip-and-double.** V = 2·S. In any tile, an element y ∈ S may be moved to the other side
   while 2y is added on its old side: (+y) → (−y, +2y). The signed sum is unchanged and the size
   grows by one. So quad → five → six by spending the "tokens" 2y of its small elements.
   Five = {x, x̄, y ‖ ȳ, 2y}; six = {2x, x̄, y ‖ x, ȳ, 2y}; coin + one flip = five.

4. Parity: with tiles triple (1 pair + 1 V), Q (2 pairs), X = free six (2 adjacent pairs +
   V-domino) and flips, the cell count gives |O'| − 2a' + |V left| ≡ 0 (mod 4) automatically;
   so the only possible defect is "one pair and one V-domino left over" (one bit).

Next: exact computation of the counts (a vs number of 3-columns, parity classes), then a builder
with exact verification.

## 05:00–05:20 Builder and first sweep (TESTED)

* `scripts/antipode.py`: rules only, exact check with N's verifier. First version (G-chain at the
  bottom of the inner zone with an offset bit, square with a forced G) — class 1 failed (a stray
  double 2p²). Fixes: (i) square gadget e = p² − 4, the two widows (4 apart) against the V-domino
  {2p² − 4, 2p²}: one form for both square classes; (ii) the chain of minimal triples sits right
  below the flip zone, so the free doubles are one run and the offset bit disappears.
* Sweep 3..3000: every n ≥ 622 passes (exact); 187 failures below, all "no room".
  Class table (a − c3, released, extra G) by n mod 8: (0,0,0) (0,0,0) (−1,1,2) (−1,1,2) (0,1,1)
  (1,1,0) (−1,0,1) (−1,0,1).
* INITIAL.md written.

## 05:20–05:30 Foundational identities in Lean (LEAN)

`lean/Antipode.lean` (imports `LN.TileFrame`; checked with
`cd …/worktrees/audit-slide && lake env lean …/a6/lean/Antipode.lean`, no errors, no sorry; axioms
⊆ {propext, Quot.sound}): `antipode_diff`, `antipode_sum`, `ssum_append`, `ssum_neg`,
`tile_of_pieces`, `pair_piece`, `loaded_piece`, `flip_double`, `diag_ssum`, `diag_D`, `diag_D'`,
`quad_ssum`, `quad_D`, `five_ssum`, `six_ssum`, `minimal_ssum`, `minimal_D`, `echo_ssum`,
`widows_apart`. These are local identities only; the global inventory is TESTED, not LEAN.

## 05:20–05:27 UTC — block-order torques (negative for the greedy), candidate file

* Scratch test (not in repo): tiles written as "piece block above piece block" have torques that
  depend only on the tile type (diagonal triple (x̄, v, x): C; six: −3C; quad of neighbouring
  pairs: −2C − 2; five: y − 2C). With these orders the baseline balance (parity switch + greedy +
  bank) FAILS its hypothesis for most n (808 failures in 622..1499; e.g. n = 700:
  1748 > 380 + 1020): no small change left. TESTED negative. The constant torques are a lead for
  a pair-cancellation balance (Agent B), not for the greedy. Committed builder keeps its orders.
* `CANDIDATE_ANTIPODE.md` written (comparison of adjustment 6 §3, draft tally 20/12/3/5/11
  against 23/16/5/9/12, where the complexity moved, open points O1–O3).
* Sweep 3..20000 still running (PID 28681).

## 05:27–05:36 UTC — parity law, closed-form counts, proof sketch; sweep to 20000 done

* The release bit is a law: a₁ = a − ((W − a) mod 2) (number of diagonal triples has the parity
  of the number of whole pairs); it does not look at the demand. Builder changed to the law;
  identical output to the old rule on 3..1500 (0 differences, same 187 failures).
* Closed forms by n = 8q + r (PAPER, `PROOF_SKETCH.md` §2): a = q + (0,0,−1,0,0,1,0,0),
  c3 = q + (0,0,1,1,0,0,1,1), W = 3q + (0,−2,0,1,1,0,2,2), released (0,0,1,1,1,1,0,0),
  minimal triples k = T7 + (0,0,2,2,1,0,1,1). TESTED: `scripts/counts_check.py 16 2000000`:
  1999985 ok, 0 failures; builder against closed forms on 128..1199 and 5000..5016: 1027 built,
  0 mismatches.
* Free doubles = one run of length ≡ 0 mod 4: PAPER (`PROOF_SKETCH.md` §3), from the base count
  and the parity law.
* Sweep run 1 (builder as of commit 1ba26b1, old release rule), n = 3..20000:
  `range 3..20000: 19811 ok, 187 failures; last failure 621` (`data/sweep_3_20000_run1.txt`).
* `PROOF_SKETCH.md` written: every obligation with status LEAN / PAPER / TESTED / OPEN. The only
  OPEN ones are the room inequalities R1, R3, R4.

## 05:36–05:58 UTC — sevens (variant ANTIPODE-7), general flip, more Lean

* Correction of an earlier claim ("pieces give only sizes 4, 5, 6"): the double of a loaded pair
  can itself be flipped, paid by its two neighbours 2x − 4, 2x + 4. This gives a piece of size 5
  and a seven as a single tile: {2x−4, 2x+4, x̄ ‖ 2x, x, y, ȳ}. General move: an element changes
  sides if something worth twice it takes its old side (LEAN `flip_pay`). Five, six, seven = a
  quad of two pairs flipped once or twice.
* `scripts/antipode7.py`: heads 3 (diagonal) / 5 / 6 / 7 (flipped quads); minimal triples only
  for the class deficit T − a₁ = (0,0,2,2,1,0,1,1)[n mod 8]. Exact sweep 3..4000:
  `range 3..4000: 3821 ok, 177 failures; last failure 621` (`data/sweep7_3_4000.txt`).
  Sweep to 20000 running.
* Forced: in the classes 2, 3, 6, 7 mod 8 at least one sum-type triple is needed (difference-type
  triples ≤ a < number of 3-columns). So the minimal triple cannot disappear completely inside
  the frame.
* Lean: `antipodePairs_perm`, `antipodePairs_sum`, `antipodePairs_diff`, `diagonal_tile`,
  `tiles_of_two_pairs`, `flip_pay`, `pay_double`, `pay_neighbours`, `fat_piece`, `seven_ssum`
  added to `lean/Antipode.lean`; file checks, no sorry, axioms ⊆ {propext, Quot.sound}.
* Large sample (`scripts/sample_large.py`, main builder): 328 values of n up to 1000007
  (16 at 1e5, 8 at 1e6, 304 pseudo-random in (20000, 400000)): 328 ok, 0 failures.
* Lead, not pursued: column 1 carries no odd prime, so it could hold O(log N) non-zero-sum
  leftovers (frame change; for the synthesis with Agent C).

## 05:58–06:04 UTC — sweeps complete, evidence records, room as arithmetic

* Main builder, final code (commit 7c1ce30), n = 3..20000:
  `range 3..20000: 19811 ok, 187 failures; last failure 621`. Sparse sample to n = 1000007:
  328 ok, 0 failures.
* Variant with sevens (commit 84bd4f4), n = 3..20000:
  `range 3..20000: 19821 ok, 177 failures; last failure 621`; same sparse sample: 0 failures.
* R1 and R4 written as arithmetic statements (`scripts/room_check.py`), checked for
  64 ≤ n ≤ 2·10⁶: last failures n = 190 (R1) and n = 621 (R4); they agree with the builder's
  failures. Paper bound: R1 for N ≥ 2400.
* `data/EVIDENCE.md` holds the records E1–E10. `CANDIDATE_ANTIPODE.md` §0: answer to the owner's
  question property by property.

## Agent A2 (2026-12-20): ANTIPODE + FREE COLUMN

* `scripts/antipode_fc.py`: Antipode's pairing/diagonal/loaded pairs + C's crumbs + K's closure and
  coin change. Deleted: §F, parity law, class table, echo quads, sevens, greedy, bank. TESTED every
  n ∈ [109, 12000] (E11), smallest n = 21. Missing triples (k = T − a ≈ N/240): minimal-triple scan
  (many V-runs) replaced by one small slide (V-runs ≤ 3).
* Balance: notes 2C are coarse (only ±C is a constant torque of a diagonal triple: LEAN
  `diag_orders`); a re-order stage (≤ 4 triples, C → 2C − 3x) is needed before the coins. Verdict
  in `CANDIDATE_ANTIPODE_FC.md` §5: more residual devices than K (two triple families, two change
  denominations, one more parity exception); better threshold (109 vs 181).
* `lean/AntipodeFC.lean`: 6 identities, LEAN (axioms ⊆ {propext, Classical.choice, Quot.sound}).
