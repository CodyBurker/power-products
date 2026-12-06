# Referee log (agent R, branch `exp/binary-referee`)

Job: falsify. Severity: FATAL / GAP / MINOR / CLEARED. "CLEARED" lists exactly what was tested.
(The harness refused a separate REPORT.md for a sub-agent, so the numbered findings live here,
followed by the dated log.)

Tools (all untrusted Python, exact integer arithmetic): `lean_defs.py` (independent transcription
of `Obligations.lean`), `check_e1.py` (E1 output → `Layout`, evaluates every `LayoutOK` field),
`probe1.py` (size distribution, true completeness), `e1_uniform.py` (verbatim copy of
`origin/exp/elegant-proof:research/elegant/uniform.py` at ec8c44f).

Sample S1 = {4096..4103, 5396..5400, 8190..8194, 16383..16386} ∪ 12 random n ≤ 10^5 (3 per residue
mod 4: 83340, 14528, 40944, 91169, 47085, 76765, 51042, 56266, 37538, 8467, 64939, 88411).

## Findings

### 1. GAP — single-`w` coin bank is not met by E1's construction for about half of all n
- Object: `origin/exp/binary-final:research/binary_final/Obligations.lean` (c5e6c24), fields
  `bank4`, `bankW`, `wRange`, `maxBound` of `LayoutOK` (= hypotheses of
  `BinaryFinal.smaller_of_bank`).
- Test: `check_e1.py --sample` (log `sample_v1.log`), groups in the `BinaryFinal.lean` orders
  (`t1A`, `tri`, `five`, `quad`, `six`, `sq13_coin1`, `sq14_coin2`), junk in E1's order.
- Outcome (TESTED): the largest size is always a junk cell `pos·e` (≈ 7N..13N). The only defect
  value with enough copies to cover it is the T2 defect `w = 2h` (t ≈ 0.026N copies,
  2h ≈ 0.1146N), and `wRange` then needs `4m + 4 ≥ 2h`. E1's greedy domino pairing has two
  alignments:
  - good (n = 4096, 4101..4103, 5397..5400, 8190..8192, 16383, 16384, 14528, 40944, 47085, 76765):
    m ≈ 0.031N, `4m+4 = 1.06..1.09 × 2h`; all eleven fields hold.
  - bad (n = 4097..4100, 5396, 8193, 8194, 16385, 16386, 83340, 91169, 51042, 56266, 37538, 8467,
    64939, 88411): m ≈ 0.0218N, `4m+4 ≈ 0.75 × 2h`; ≈ N/85 quads have defect 14 instead of 4.
    Example n = 4097: m = 168, 4m+4 = 676 < 2h = 940; best admissible w = 14 (t = 96) gives
    bound 2020 < max size 53604. `wRange`/`maxBound` cannot both hold for any (m, t, w).
- The true completeness hypothesis of `complete_of_smaller` (every d ≤ 1 + Σ strictly smaller)
  holds at the 26 n probed (`probe1.py`). So the design is fine; the bank shape is too narrow,
  and even in the good alignment the slack is only 6–9 %.
- Fixes: (a) a second bank level `t1×w1` then `t2×w2` (`w2 ≤ 4m+4+t1·w1`); natural `w1 = 8` from
  the fives in the order `(x+2, y, v, y+4, x)` (defect −8 identically; ≈ N/64 fives, so
  `8·#F ≈ 0.125N > 2h`, independent of domino alignment); (b) a deterministic closed-form domino
  pairing with provably `m ≥ h/2 − 1`; (c) use the `complete_of_smaller` hypothesis directly.
- Not tested: whether another ordering of E1's groups yields more defect-4 items (PAPER, by hand:
  a quad of two equal-difference dominoes has x-independent defects only `|q−p−2d|`, `q−p+2d`,
  `2(q−p)−d`; a five only 0, 6, 8, 10; so no).

### 2. CLEARED (on sample only) — `len`, `ghost` (v1, 3j), `zero`, `cover`, `bank1`, `bank2`, `parity`
- Object: same file, same commit; `O1_baseEnum` instance at the same n.
- Test: exact evaluation at all 34 n of S1. `parity` needs one T1 switch (`t1B`) at about half
  of the n; a T1 group always existed.
- Outcome (TESTED): all hold at all 34 n. `O1_baseEnum` (both sides enumerated) holds at all 34 n.
- Not tested: any n outside S1; the v2 interface (square gadget), see later entries.

## Dated log

### 2026-12-06 20:36 UTC — start
- Branch `exp/binary-referee` from origin/master. Sources read: `Obligations.lean`, `BinaryFinal.lean`
  (binary-final c5e6c24), `uniform.py`, `absorb.py`, `SCORECARD.md` (elegant-proof ec8c44f).
- Wrote `lean_defs.py` (transcription of the Lean interface) and `check_e1.py`.

### 20:50 UTC — target 1, first pass (v1 interface)
- TESTED (34 n, S1): findings 1 and 2 above. Finding 1 reported to main.
- PAPER (by hand): x-independent defects of a five `{y, y+4 | x, x+2, v}` are 0, ±6, ±8, ±10
  (position of v must be 2; the pairs {x, x+2}, {y, y+4} take {0,4} and {1,3});
  order `(x+2, y, v, y+4, x)` gives −8.
