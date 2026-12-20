# Coins: smallest n of the current Lean pipeline, and the gap to K's paper rules (agent EX)

Pipeline = `Coins/Layout.lean` + `FC.solution_of_crumbs_unsorted` as of `exp/fc-lean` @ 9facc66
(offset greedy). Status words as in `CHARTER.md`: nothing below is LEAN; all of it is **TESTED**.
The verified example (`example_main`) is postponed until LF's balance by rule is on the remote,
as the orchestrator asked.

## 1. Where the current pipeline yields a valid solution (TESTED)

How this was evaluated:
* `lake env lean --run Coins/TestLayout.lean dump lo 126 | python3 scripts/fc_verify.py` gives the
  exact end-to-end check (LF's tools). It covers n = 3..506.
* `TestLayout check` lists the failing hypotheses of `FC.solution_of_crumbs_unsorted` (M = 6N).
* Cross-check at n = 11, 32, 48, 49, 55: Lean `#eval` of `ExampleCoins.okC`, i.e. the same
  definitions assembled as in the proof, with the balance witnesses computed by
  `ExampleCoins/Basic.lean`. It agrees: `okC = true` at all five.

| quantity | smallest n | evaluated range |
|---|---|---|
| the pipeline's output is a valid solution | **11** | 3..506 (413 of 498 values in 3..500 pass) |
| ditto, and every hypothesis of `solution_of_crumbs_unsorted` holds with the weakest bound `M = max\|D\|` | **83** | 3..299 |
| ditto, with the proof's `M = 6N` | **278** | 3..506 |

The output fails for every n from 12 to 47 except 32, and also for 50–54, 56–58, 62, 66–70, 72–74, 77, 78, 81, 82, 90, 103, 106, 108, 110, 126, 136, 140, 142, 158, 175, 178, 186, 206, 222, 242, 250, 271, 302, 366 and 398. Where they fail, the cause is mostly "bank: residual unreachable": the greedy, started at the crumbs' torque E, leaves more than the bank can pay.

Smaller n (first failing step from `fc_verify`, then the failing hypotheses):

| n | first failing step | failing hypotheses |
|---|---|---|
| 3 | bank: remainder −11 | pos, room, hK, hsmall, hE, hpar |
| 4 | bank: remainder −25 | pos, room, hK, hsmall, hE, hpar |
| 5 | square: p is not a column ≥ 3 | pos, room, hK, hsmall, hE, hpar |
| 6 | column 1: too many crumbs | pos, room, hexps, hK, hg, hsmall, hE |
| 7 | bank: remainder −48 | room, hK, hg, hsmall, hE |
| 8 | bank: remainder −70 | room, hK, hg, hsmall, hE |
| 9 | column 1: usable height 2 not ≡ 0 (mod 4) | pos, room, hexps, hK, hsmall, hE, hpar |
| 10 | column 1: too many crumbs | pos, room, hexps, hK, hg, hsmall, hE |

### n = 11: the output of the Lean definitions

    4^17 · 8^19 · 3^7 · 12^11 · 5^9 · 20^13 · 1^14  =  2^15 · 16^21 · 6^18 · 10^22

This equation is valid. K's displayed n = 11 has a different arrangement:
1^14·4^15·8^21·5^7·20^11·6^22 = 2^17·16^19·10^18·3^9·12^13.

The Lean pipeline produces it, but **not as an instance of the verified theorem**: `hK`
(bank ≥ 2 coins), `hg` and `hsmall` fail. The bank is empty (K = 0), and the greedy happens to
leave residual 0.

## 2. The gap between K's rules (§2 of `CANDIDATE_COINS.md`) and the Lean rules

The layout is the same: families, runs, coins, crumbs, `d`, square, switch. The differences:

1. **Crumb sides.**
   * K: the crumbs alternate sides on column 1.
   * Lean: `FC.crumbPiece j e` always puts e on the left. The offset `E = Σ j·cr[j]` is therefore
     always positive and grows quickly: E = 106 at n = 32, 206 at n = 48. The scale must absorb it
     (`hE`), and at small n it cannot.
2. **How the signs are chosen.**
   * K: fixed signs + − + − per family; then notes (k = round(R/2Δ) triples change side); then
     change (coins in the orders 10, 8, 6).
   * Lean: the frame's greedy, run in order of decreasing |D| and started at E, then the bank.
     Its sufficient hypotheses (`hK` ≥ 2 coins, `hg`, `hsmall`, `hE`) are what fail for small n,
     even where the output happens to balance (n = 11, 32, 48, …).
3. **Block orders.** Lean uses the frame's `pairBlock` orders, so a V-coin has torque 16 instead
   of 0 and sits on the scale; K leaves it at torque 0.
4. **Bound M.** `hsmall` with `M = 6N` is a device of the proof only and does not affect the
   output. It costs n < 278; with `M = max|D|` the cost is n < 83.

### Smallest change that would make n = 11 an instance (described, not made)

**(a) Generic, no change to the layout.** Add to `FC/` a frame theorem that takes the signs and
coins as data, instead of deriving them by the greedy:

    solution_of_crumbs_signs … (s : List ℤ) (cs : List ℤ)
      (hbal : (zipWith orientB s F).map D sum + E + Σ D(apOrderFor xs cs) = 0)

Its proof is `solution_of_columns_choice`, exactly as at the end of
`FC.balance_blocks_offset`. With it, the Lean output at n = 11 becomes an instance by `decide`; so does every valid output whose
structural hypotheses (room, counts, `hexps`) hold. This drops `hK`, `hg`, `hsmall` and `hE` for
the concrete n. The general ∀n proof is unchanged.

**(b) K's own display at n = 11.** This additionally needs K's balance:
* crumbs on alternating sides, i.e. a signed `crumbPiece`, so that E alternates;
* fixed family signs;
* notes and change.

This is what LF is formalizing now. After (a), the remaining difference at n = 11 is the side of the single crumb 14 and
the orientation of the two triples. In K's version the triples cancel (+4, −4) and the coin pays 0.

## Files (branch `exp/example-coins`)

* `ExampleCoins/Basic.lean`: the balance witnesses with offset, and `sortDesc_eq`. Built.
* `ExampleCoins/Pipeline.lean`: `okC n`, the proof's objects assembled. Built.
* `research/beautiful/example/CoinsGen.lean`: generator of the verified example and minimality
  files. It is a draft: not yet run, and it is to be adapted to the rule-based balance.
* `research/beautiful/example/CoinsSearch.lean`: a sweep by `#eval`. It is too slow and was
  replaced by the harness above.
