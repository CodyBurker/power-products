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

## 05:15 UTC — LEAN: lower thresholds for the position and bank layers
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

## 05:25 UTC — rule modifications (TESTED, exact sweeps, no search)
- `scripts/gen.py`: the closure of Free Sixes computed generically from the free set (maximal
  runs). `gen.py check 3 4095`: identical lists (apA, left2, pairs4, window) and identical
  `works` to the Lean port at all 3993 n with Position6 — 0 mismatches. TESTED.
- Modifications (each a rule, deterministic; evaluated by the frame hypotheses incl. hg):
  * `sq23`: when p² < r1Start (n ≡ 1 mod 4), flip slide (h) — then R23, not R1, is the odd run
    (c + h, κ, W unchanged) — and put the square at the largest odd square inside R23 (outside
    the window cells x0−1..x0+5; `sqwin` drops that exclusion).
  * `hk`: generalised slide (h): h := h − 2k (k least with |R4| ≥ 0), or h + 2k when R23 starts
    above x0. Moves 2k triples between the fold and slide runs; c + h, κ = 4(c+h+ι), all parities
    unchanged.
- Results n = 3..4095 (`data/rules_*.txt`): Lean rules 104 failures (last 437); hk 88 (last 437);
  sq23 76 (last 265); sq23+hk 55 (last 265); sq23+hk+sqwin **54 failures: every n ≤ 63 except
  36, 39, 52, 54, 55, 58, 59, 61, 62, and n = 73, 265**.

## 05:40 UTC — consolidation, candidate
- INEQUALITIES.md: inventory of the Lean capacity inequalities; exact slack table; one free
  parameter (slide h ∈ ℤ) with invariant Σ = slack(r23) + slack(r4) (TESTED n = 200..3000);
  window of the fold length a ≈ [n/24, n/8] (`scripts/slide_window.py`, non-empty for every
  60 ≤ n ≤ 1200); thresholds C3 / intrinsic / exact; LEAN results; blocking statement.
- CANDIDATE_STEERED.md: hk + sq23 (+ sqwin). Regenerated `data/rules_*` with the final code:
  Lean 104 / hk 84 / sq23 76 / sq23+hk 55 / sq23+hk+sqwin 54 failures (largest 437, 437, 265, 265, 265).
- Negative: `center` (a := nearest n/12) breaks the square at n = odd squares (289, 361, 441, 729,
  2025, 2601, …): R1 shrinks when h goes down.
- Inspection (CAND): Pack/Board use n₀ = 4096 only via height(col 1) ≥ 13, p ≥ 63, 8p ≤ 2n
  (`Slide/Pack.lean`, `Slide/Board.lean`); Parity via `Facts.hn`; all true far below 2048.

## 05:40 UTC — wrap-up
- Considered formalizing the self-similar count m(N) = m(⌊N/4⌋) + #odd(N/8, N/4] in Lean:
  not done — `Slide/Count.lean` already proves C3 by a geometric sum of the same strength, so it
  would be an explainer-friendly restatement, not a simplification.
- Open for a Lean agent: lower `n₀` in Pack/Board/Parity/Cover (used only via height(1) ≥ 13,
  p ≥ 63, 8p ≤ 2n, `Facts.hn`) to 2048 and combine with `position6_low`, `bankspec6_low` →
  `free6_solutions` for n ≥ 2048 (certificates 3..2047). Sharper split of `bank_core` would go
  to ≈ 770 (square estimate) and then 575 (r23 with C3).

## 2026-12-20 round 2
- FC (C free column): fields port, 0 mismatches vs build_fc n<=8000; Lean FCPosition.lean (fc_position n>=512, fc_square n>=2688). FC_FIELDS.md. Stopped on retarget.
- K coins: k_fields.py exact slacks (0 mismatches n<=6000), thresholds C3 I1 746 / I2 421 / I3 314; Lean KRoom.lean (k_room n>=1024, k_room_sq, change, offset n>=3072). K_ROOM.md.
