# SCORECARD: the paper (2026-12-06)

## State

`paper.tex` / `paper.pdf`: 6 pages, a draft marked as such on the title, in the abstract and in a
status box. It contains only statements that are Lean-certified, plus one definition
(Definition 2.1) of what the missing construction must deliver.

| Part | Content | Level |
|---|---|---|
| Introduction | problem, source, main theorem, idea, role of Lean | main theorem LEAN on master (`power_products_proven`, the long proof) |
| Section 1 | column lemma, groups, reduction, count of the base set, extra base 3j | LEAN (`Binary.lean`, `Absorber1D.lean`, `BaseCount.lean`) |
| Section 2 | zero-sum partition | **not written**; awaits a Lean theorem |
| Section 3 | complete sequences, absorber, coins 1/2/4, parity, coin examples | LEAN (`Absorber1D.lean`) |
| Section 4 | n ≤ 5397 | LEAN on master (`solution_of_le_5397`) |
| Section 5 | what Lean checks and what it does not | — |

What the new argument proves so far: Proposition 3.4 (`binary_absorber`): a family of column
groups with (U), (Z), (C), (P) yields a solution.

## Essential ideas in the written part

1. Columns k·2^i: equal exponent sums per column cancel every odd part.
2. Groups can be flipped; the 2-adic balance is a signed-sum problem.
3. A complete sequence of defect sizes with even sum reaches 0.

Exceptional cases so far: n ≤ 5397 by certificates; the residues n ≡ 1, 2 (mod 4) need a
correction of the base set (Lemma 1.6), to be handled in Section 2.
Constants so far: none besides 5397.

## Open

- Section 2 and rows 2.2–2.12 of `LEAN_MAP.md`.
- The assembly theorem (second proof of `PowerProductConjecture`).
- The link between the 3j fix and the absorber (`NOTES.md` §4).
- Check the three literature references (`NOTES.md` §9).

## Dead ends

- None.
