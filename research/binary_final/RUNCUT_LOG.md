# RUNCUT log (agent RUNCUT, sprint 2)

## 2026-12-19
- LEAN: `BinaryDesign/RunCut.lean`: `designL_runCut (n) (hn : 4096 ≤ n) : RunCutSpec n`
  (axioms: propext, Classical.choice, Quot.sound). `hn` unused. Helpers: `mem_gExps`,
  `gExps_append`, `run_cover` (one run, step 2 or 4, via `x = lo + d·i` and omega),
  `pairUp_cover` (structural recursion following `pairUp`).
- Next: `BinaryDesign/Glue.lean` (`designL_open_of_specs`, `binary_of_specs`).
- LEAN: `BinaryDesign/Glue.lean` (imports RunCut only; not Count/Intervals):
  `designL_open_of_specs (n) (hn) (hC : CountSpec n) (hI : IntervalsSpec n) (hR : RunCutSpec n) : DesignLOpen n`
  and `binary_of_specs (hC : ∀ n ≥ 4096, CountSpec n) (hI : ∀ n ≥ 4096, IntervalsSpec n) : BinaryTheorem`
  (axioms: propext, Classical.choice, Quot.sound). Helpers: `junk1_length`
  (|junk1| = |junkRaw| + 4(|allq| − qNeed)), `gExps_ctrs_sub`, `gExps_atoms_sub`,
  `mem_partExps_of_{groups,junk1,atoms,allq,junkRaw}`, `hole_mem_junkRaw`, `one_mem_junkRaw`,
  `designL_surj`. `lake build BinaryDesign.Glue` OK.
- OPEN (other agents): `CountSpec n`, `IntervalsSpec n` for n ≥ 4096. Once proven, BinaryTheorem =
  `binary_of_specs count_spec intervals_spec`.
