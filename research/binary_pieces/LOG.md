# LOG: agent P on `exp/binary-pieces` (`research/binary_pieces/`)

Labels: CONJ, TESTED, PAPER, LEAN (file, theorem, axioms).

## 2026-12-06 — family pieces (WIP, paused)

- Branch from `origin/master`. Read `Obligations.lean` (exp/binary-final), `Cover.lean`
  (exp/binary-cover), `uniform.py` (exp/elegant-proof), GRAPH.md.
- Coordinator updates applied: interface v2 (square gadget: T1 with one index removed, no `≠ 3j`
  conditions); only the surjective direction is needed (`cover_of_surj`), so no Nodup and no
  disjointness lemmas.
- `Families.lean`: T1, T1' (one index removed), T2, F (ascending and descending), runs, dominoes,
  quads. Compile status and the list of checked theorems: HANDOFF.md, first section.
- Three checks were run. Check 1: seven lemmas failed (one wrong Mathlib name, missing residue
  hypotheses with real counterexamples). Check 2: one lemma failed (`fdesc_cases` needs
  `4J ≤ X + 4`; counterexample `x = 1`). Check 3: see HANDOFF.md.
- Paused by the coordinator (quota). Next steps: HANDOFF.md, section RESUME.

## Dead ends

- None.
