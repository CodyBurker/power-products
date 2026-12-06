# LOG: paper agent P (branch `exp/paper`, directory `research/paper/`)

Labels: CONJ, TESTED (range), PAPER, LEAN (file, theorem, axioms).

## 2026-12-06 — setup and first draft

- Branch `exp/paper` created from `origin/master` (`d08f601`).
- Read `Binary.lean` (exp/elegant-proof `ec8c44f`), `Absorber1D.lean` and `absorber.md`
  (exp/elegant-absorber `58e959a`), `results.md`, `ideas.md`, `proof_draft.md`, the E1 log and
  scorecard, `uniform.py`, `FINAL_PROOF.md`, `research/literature.md`.
- LEAN (re-checked here with `lake env lean`, one file at a time):
  `Binary.lean`: `column_design_balanced`, `designOK_balanced`, `designOK1_balanced` print
  `[propext, Classical.choice, Quot.sound]`; `prodPow_mul_split`, `prodPow_column` print `[propext]`.
  `Absorber1D.lean`: `complete_reach`, `absorber`, `solution_of_items2`, `binary_absorber`,
  `binary_absorber_124`, `even_sizes_iff`, `sq13_coin1`, `sq14_coin2`, `sq14_coin7`,
  `absorber_dirs` print `[propext, Classical.choice, Quot.sound]`.
- TeX: installed TeX Live from apt (needs `apt-get update` first). `paper.tex` compiles with
  pdflatex; `paper.pdf` is committed.

## 2026-12-06 — change of priority (coordinator)

- The paper now follows the Lean proof. Only Lean-certified statements are printed as results.
  Section 2 is a placeholder with a definition of what the construction must deliver
  (the hypotheses of `binary_absorber`); it claims nothing.
- LEAN (new): `research/paper/BaseCount.lean`, `not_inB0_iff`, `card_E0`, `card_B0`,
  `card_B0_mod4`; axioms `[propext, Classical.choice, Quot.sound]` for all four. This is R1 of
  `results.md`, which was PAPER/TESTED before.
- `LEAN_MAP.md`: every numbered statement of the paper with its Lean theorem, and empty rows for
  the statements Section 2 will need.
- `NOTES.md`: mismatches between the informal description and Lean. The main ones: the reduction
  is an implication, not an equivalence; column 1 is free in (Z) but its groups must satisfy the
  absorber's size bound; the 3j fix (`designOK1_balanced`) is not connected to `binary_absorber`.
- Stopped as instructed. Resume when the Lean theorem for Section 2 exists: fill the empty rows
  of `LEAN_MAP.md`, then write Section 2 from the Lean statements.

## Dead ends

- None.
