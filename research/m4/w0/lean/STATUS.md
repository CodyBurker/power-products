# W0 H2 status (branch w0/lean-small)

## Proven (Lean, axioms propext/Classical.choice/Quot.sound only)
- `GreedySigns.lean` (compiles in about 14 s, no sorry): `greedy_signs`, `target_bound_greedy3/2`,
  `targetSpecG3/2`, `tsig3 : TSig ![310,44,43,44]`, `tsig2 : TSig ![310,221,25,26]`,
  `zSpecW_of_tsig`, `zSpecW_greedy3 : ZSpecW twinlessNB 44 43 44`,
  `zSpecW_greedy2 : ZSpecW twinlessNB 221 25 26`.
- `RunPatch.lean` (compiles in about 22 s): run tables `smallW_ok`/`bigW_ok` (decide +kernel),
  `assemble`, and `runSpec` for the case with no gap > 10.

## Open
- `RunPatch.lean`: in `runSpec`, the case with exactly one gap b in 11..20 is still `sorry`.
  A draft proof is in `big_case_wip.lean.txt`. It fails on the parity `split_ifs`/omega step and
  hits simp timeouts on `set B`.

## Next step
Fix the big case:
- Use by_cases on b % 2 with `unfold extrasOf cB gOdd gEven`.
- Replace `set B` with `obtain ⟨B, hB⟩ : ∃ B, B = [...]`.
Then update notes.md §2 and send the final report.
