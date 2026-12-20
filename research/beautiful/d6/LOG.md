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
