# D6 LOG — Agent D (structural bounds and small cases), adjustment 6

Branch `exp/adj6-d-bounds`, directory `research/beautiful/d6/`. Status words: LEAN / CAND / TESTED.

## 2026-12-20 04:40 UTC — setup
- Read MISSION_ADJUSTMENT_6, ADJ6_BRIEF, Free6 README/Spec/Position/Layout, Slide Layout/Position.
- `scripts/f6.py`: literal Python port of the Lean Free Sixes rules (`Slide/Layout.lean` +
  `Free6/Layout.lean`, truncated Nat arithmetic), the nine `Position6` fields, five `Parity6`
  fields, `CountSpec`, `BankSpec6`, and the 17 hypotheses of `solution_of_inventory_unsorted`
  plus the greedy hypothesis `hg` (N's `works`).
- `scripts/crosscheck.py`: compared with N's Lean evaluation (`data/lean_rules_work_3_4095.txt`,
  copied from origin/exp/beauty-n, produced by `n/lean/Dump.lean` on the Lean definitions):
  **4093 values n = 3..4095, 0 mismatches** in `works` and in the full list of failing
  hypotheses/specs (`data/crosscheck_3_4095.txt`). TESTED. So the port is faithful on that range.
- `scripts/classify.py` → `data/classify_3_4095.csv`: 104 failures (as N), first failing spec
  field: sq 33, r4 26, c_pos 19, F_lt_a 8, w 7, BankSpec6 6, room 4, r23 1.

## 04:50 UTC — sweep 4096..20000 complete; slack forms; thresholds
- `data/classify_4096_20000.csv`: no failure of any spec field or hypothesis for 438 ≤ n ≤ 20000. TESTED.
- h = [n mod 8 < 4] for all 8 ≤ n ≤ 20000. TESTED.
- `scripts/slack.py`: exact closed forms of the slacks of c_pos, F_lt_a, r23, r4, w, sq in
  (n, m, F, H, flags); 0 mismatches n ≤ 6000 (honest range). Constants γ(n mod 8) tabulated.
- `scripts/counts.py`: 12 m_raw = N − N mod 8 + 12 b2 + 8 Σ_{i≥3} (−1)^i b_i; F, H as
  alternating series of A_L = ⌊N/2^{L+1}⌋ + b_L. N ≤ 40000, 0 mismatches. TESTED.
- `scripts/thresholds.py` → `data/thresholds.txt`.
- FAILURES.md, INITIAL.md (partial) written.

## ~06:00 UTC — LEAN: lower thresholds for the position and bank layers
- `lean/LowPosition.lean` (checked with `lake env lean` in the audit-slide tree, 14 s; axioms
  propext, Classical.choice, Quot.sound; no sorry):
  * `linear_fields`: the six linear fields of `Position6` (c_pos, F_lt_a, r23, room, r4, w) for
    every n ≥ 664, from `Slide.params_counts` (Lemma C3, valid for all n) and `tl ≤ 10 + N/1024`.
  * `position6_low : ∀ n ≥ 2048, Free6.PositionSpec6 n` and
    `bankspec6_low : ∀ n ≥ 2048, Free6.BankSpec6 n` (vs n ≥ 4096 in `position_obl6`, `bank_obl6`).
    Binding inequality at 2048: the bank/AP-block budget `4(c+h+ι) + 20 + 5(F+H) + 10H ≤
    10(⌊|R23|/4⌋ + ⌊|R4|/4⌋)` (slack ≈ n/12 − 115 − 5.75·tl with C3 bounds; numerically
    its C3-worst case fails last at n = 1661).
- An earlier attempt (nlinarith for sq, omega over the whole context) timed out at 15 min;
  fixed by `linarith only` and cleared omega contexts.
- Python `scripts/build_mod.py` (N's builder + rule modification `sq23`) started; see below.
