# D6 — FAILURES: why the Free Sixes rules fail for small n (Agent D, adjustment 6)

Status: **TESTED** (exact evaluation of the Lean definitions, no search, no fallback).

## Evidence record

* Implementation: `d6/scripts/f6.py` — literal port of `Slide/Layout.lean` + `Free6/Layout.lean`
  (exp/free6-lean @ 2307610; truncated Nat subtraction, floor division, list definitions
  verbatim), `Position6` (9 fields, Lean order), `Parity6` (5 fields), `CountSpec`, `BankSpec6`,
  and the hypotheses of `solution_of_inventory_unsorted` with the greedy hypothesis `hg` tested
  directly (= N's `works` in `n/lean/Dump.lean`).
* Faithfulness: `d6/scripts/crosscheck.py` against N's Lean evaluation
  `data/lean_rules_work_3_4095.txt` (from origin/exp/beauty-n, produced by `lake env lean --run`
  on the Lean definitions): n = 3..4095, 4093 values, **0 mismatches** in `works` and in the full
  list of failing hypotheses/specs (`data/crosscheck_3_4095.txt`).
* Sweep: `d6/scripts/classify.py`, n = 3..4095 (`data/classify_3_4095.csv`) and
  n = 4096..20000 (`data/classify_4096_20000.csv`); one line per n: works, first failing spec
  field, all failing fields, failing hypotheses, m, F, H, c, a, h, K. Completed (19998 lines).
* Search/fallback: none. Verification method: the hypotheses of the LEAN frame theorem
  `solution_of_inventory_unsorted` (so "works" means: the Lean theorem would produce a solution).

## Result

* **104 failures, all n ≤ 437** (as N found). For **438 ≤ n ≤ 20000 every spec field
  (Position6, Parity6, CountSpec, BankSpec6) and every hypothesis holds**: the specs of the Lean
  proof are *true* from n = 438 on; the threshold 4096 of `free6_solutions` is an artifact of
  the proof method, not of the construction (see `INEQUALITIES.md`).
* Last n at which each item fails (over all n, also where the rules still work): hnum 437,
  sq 437, BankSpec6 234, r4 122, hsmall 118, quads 114, c6 114, r23 85, hK 63, hg 63, F_lt_a 61,
  c3 61, w 59, blocks 53, c5 46, c_pos 42, room 33, r1 25, wp 25, pairs 23, r23p 12, huse 9,
  hcount 5. Parity6 never fails unless Position6 fails (consistent with `ParityObl6`).
* Side fact (TESTED, n = 8..20000): slide (h) is not a choice: **h = [n mod 8 ∈ {0,1,2,3}]**
  (h = (S + m + ι) mod 2, and the parity of m is forced by the cell count). CAND argument:
  Σ_k use(k) = 3(m − F) + 5F + 6H + 4Q ≡ m (mod 2) and Σ_k use(k) = #bases − 1 − ε − [n ≡ 6 mod 8]
  with #bases = n, n − 1, n + 1, n for n ≡ 0, 1, 2, 3 (mod 4) (`card_bases_mod4`, LEAN); so m mod 2,
  and S = (τ − σ)/2 + 1 mod 2, are functions of n mod 8 (the m-parity rule checked for
  8 ≤ n < 5000, 0 failures).

## Families (by the first failing spec field) and their causes

| family | # | n | mod 8 | cause (one sentence) |
|---|---|---|---|---|
| **sq** | 33 | 41, 65–77, 97–117, 153–165, 209–221, 265–285, 345–357, 425–437 | 1, 5 | The square must sit in R1, which is the top **n/6 − E/6 − 5/2** of (n/2, n] (E = 12m − 2n), but odd squares are 4p + 4 ≈ 4√n apart: for n ≡ 1 (mod 4) lying 4–16 below an odd square (p+2)² ∈ {225, 289, 361, 441, …}, the previous odd square p² falls below R1 (into the C-run s′). |
| **r4** | 26 | 23–122 | 0, 2, 3, 4, 6, 7 (all ≡ 2 up to 122) | The fold run is too long: the top of the fives' b + 4 block, 3σ + 4a, passes N − 1 − 2θ; the slack is n/6 − 2E/3 + γ₄ with γ₄ = −15 for n ≡ 2 (mod 8) (the 1-triple takes N − 2, N − 1 and θ = 1), so it needs n ≳ 90 + 4E. |
| **c_pos** | 19 | 3–42 | all | Empty C-run: c = S − m − ε − h − ι ≈ n/12 is ≤ 0 for tiny boards (slack n/6 − E/6 + γ_c, γ_c down to −7). |
| **F_lt_a** | 8 | 9–61 | 1, 4, 5, 7 | The A-run has no triple left for the parity switch after the F fives: a − F − 1 = (n/10 + E/3 − E_F/30 + γ_a)/2 < 0. |
| **w** | 7 | 32–56 | 0, 1, 3, 5 | W too short for the window domino: c + h + ι − 2H − zv − 2 = n/20 − E/12 − E_H/60 + γ_w < 0 (this field still carries the slide design's 2H, see Free6/README). |
| **BankSpec6** | 6 | 22, 44, 47, 57, 60, 63 | 1, 4, 6, 7 | Fewer than two coins in the bank (hK): R23 ∪ R4 hold fewer than recuts + H + 2 AP blocks. |
| **room** | 4 | 13–33 | 1, 5 | The window quad's O-partners (≤ x0 + 5) pass bLow − 2 (R23 too short), tiny n. |
| **r23** | 1 | 85 | 5 | R23 starts above x0 (q < 0): x0 − r23Start − 1 = n/6 + 5E/6 + γ₂₃ < 0 at an n with very negative E. |

Every failure in [123, 437] is `sq`; every failure with n ≢ 1 (mod 4) is ≤ 122; every failure
≤ 63 except 28, 41, 46, 62 (r4 or sq) involves a bank of < 2 coins or one of the fields
c_pos, F_lt_a, w, room (a run of negative length). Full table (every failing n, all failing
fields and hypotheses, m, F, H, c, a, K): `data/failures_table.md`.

## What the failures are *not*

* None is a parity failure (Parity6 fails only together with Position6).
* None is a balance failure for n > 63: `hg` (the greedy hypothesis itself) holds for every
  n ≥ 64; BankSpec6 (a *sufficient* condition, quadratic `6n ≤ 10K + 4c(c+h+ι)`) fails up to
  234 but is never the reason the rules fail beyond 63.
* None is a cover (`hnum`) failure on its own: `hnum` fails only when a position field fails.
