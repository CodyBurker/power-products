# D6 — INITIAL report of Agent D (structural bounds and small cases)

Branch `exp/adj6-d-bounds`, directory `research/beautiful/d6/`. Partial; updated as work goes on.
Status words: LEAN / CAND / TESTED.

## What was done

1. **A faithful executable copy of the Lean rules** (`scripts/f6.py`), cross-checked against
   N's Lean evaluation: n = 3..4095, 0 mismatches in `works` and in every failing
   hypothesis/spec (TESTED, `data/crosscheck_3_4095.txt`).
2. **Classification of all failures** n = 3..20000 (`FAILURES.md`, `data/classify_*.csv`,
   `data/failures_table.md`). TESTED.
3. **Exact slack forms** of the position fields and an **exact digit formula** for the count m
   (`scripts/slack.py`, `scripts/counts.py`, `scripts/thresholds.py`; `INEQUALITIES.md`). TESTED.

## Findings so far

* **The specs are true from n = 438 on.** For 438 ≤ n ≤ 20000 every field of `Position6`,
  `Parity6`, `CountSpec`, `BankSpec6` and every hypothesis of the frame theorem holds (TESTED);
  for n ≥ 4096 they are LEAN. So the Lean threshold 4096 is a property of the *proof of the
  inequalities* (linearised log bound `tl ≤ 12 + N/8192`, margins such as `c ≥ 96`), not of the
  construction.
* **One cause dominates the small cases**: of the 104 failures (all ≤ 437), every one in
  [123, 437] is "the square p² is not in R1". R1 is an interval of width ≈ n/6 just below n and
  consecutive odd squares are ≈ 4√n apart, so the square rule *must* fail for some n ≡ 1 (mod 4)
  below ≈ 576 — an obstruction of the rule "hole in R1", not of the construction.
  The remaining 71 failures are ≤ 122: r4 (fold run too long, mainly n ≡ 2 mod 8, where the
  1-triple costs a constant 15), and tiny boards (empty C-run, < 2 coins, …).
* **The position inequalities are run lengths.** Each linear field of `Position6` is the length
  of one free run, and equals exactly
  `α·n + (linear in E, E_F, E_H) + γ(n mod 8)`, with E = 12m − 2n, E_F = 60F − 2n,
  E_H = 120H − 2n, α ∈ {1/6, 1/10, 1/20} (TESTED identities, 0 mismatches n ≤ 6000). The two
  binding ones bound m from both sides: **r23 ⇔ m ≳ 3N/40, r4 ⇔ m ≲ 3N/32** — the whole
  position layer says "the number of odd-height columns is within N/120 of N/12", plus the
  square field and the bank.
* **Intrinsic counts**: 12·m_raw = N − (N mod 8) + 12·b₂ + 8·Σ_{i≥3} (−1)^i b_i (b_i the binary
  digits of N; TESTED N ≤ 40000), equivalently m(N) = m(⌊N/4⌋) + #{odd k ∈ (N/8, N/4]}
  (the board minus its two bottom rows is the board of N/4).
* **Thresholds** (last n where the worst case violates a field), from the exact slack forms:
  with Lean's own C3 bounds: r23 575, F_lt_a 463, r4 418, w 357, c_pos 106, sq (with
  n − p² ≤ 4p + 3) 769; with the intrinsic digit bound: 175, 151, 178, 127, 66, 661; exact:
  85, 61, 122, 59, 42, 437. So **the same specs could be proved in Lean from n ≈ 770 with the
  existing count bounds**, and certificates would be needed only below that (vs 4096 now).

## In progress / next

* LEAN: the linear Position6 fields for n ≥ n₁ ≈ 600 from `params_counts` (no new count theory).
* Rule modifications (exact sweeps, no search): square allowed in R23 with slide (h) choosing
  the odd run; bank condition `hg` instead of `BankSpec6`; report the exceptional list.
