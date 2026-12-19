# RUNCUT log (agent RUNCUT, sprint 2)

## 2026-12-19
- LEAN: `BinaryDesign/RunCut.lean`: `designL_runCut (n) (hn : 4096 ≤ n) : RunCutSpec n`
  (axioms: propext, Classical.choice, Quot.sound). `hn` unused. Helpers: `mem_gExps`,
  `gExps_append`, `run_cover` (one run, step 2 or 4, via `x = lo + d·i` and omega),
  `pairUp_cover` (structural recursion following `pairUp`).
- Next: `BinaryDesign/Glue.lean` (`designL_open_of_specs`, `binary_of_specs`).
