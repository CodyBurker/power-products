# COUNT log (agent COUNT, `BinaryDesign/Count.lean`)

## 2026-12-19
- LEAN: `runs_sum` — closed form of `Σ runCount` over the free runs:
  `Σ runCount + 13 + 2ζ + 3(m−F) + 5F + 6H + ε + ⌊(n+1)/2⌋ = n + 2⌊(n+2)/4⌋` (n ≥ 4096).
  Proof: per-run additive count lemmas `rc2_of`/`rc4_of` (lo ≤ hi, d ∣ hi − lo from
  `designL_ineqs_D`, `designL_psq`, σ/τ by residue `sig_tau_res`), arithmetic core
  `runs_sum_core` on plain variables (one omega). Needs `maxHeartbeats 1000000` (whole file ~15 s).
- Lesson: one big omega over the unfolded definitions times out (2^k subtraction splits); push
  every truncated subtraction into a small lemma with additive conclusion first.
- NEXT: `designL_count` from `runs_sum` + `designL_cut_junk` + `designL_cell_count_D` + `Cover.sum_colLen`.
