# Independent check of the explainer (2026-12-20 ≈ 08:45 UTC)

Reviewer: a fresh agent (Opus) who did not write the script; read-only. Object:
`EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`, `STORYBOARD.md`, `explainer/` on exp/explainer-coins
@ 4f8d8d9, against exp/fc-lean 87324ff, exp/example-coins a12a6ee, LEAN_MAP §0d/§4b.
Scripts: `nums.py` (independent recomputation of every number from the Lean literals),
`chk_names.py` (every declaration named in the scene notes).

**Verdict: ready after the listed fixes.** No spoken number wrong; all ≈ 240 Lean names exist in
the files given; the narrated rules match the Lean definitions; runtime 26:37 confirmed.

Issues sent back to the author:
1. S17 note + MANIM S17 data — ERROR: sides of the switched triple reversed ((82 R, 35 L, 47 L)
   instead of 82 L, 35 R, 47 R; old contribution −12 needs (35 R, 82 L, 47 R)).
2. S15 L3 — overclaim: "the one place where the argument needs n large" (capacity and ≤ 10
   crumbs need it too; small failures are misattributed).
3. S20 L4 — overclaim: "every n from 181 up, as far as anyone has tested" (tested [181, 1200]
   and samples; proved from 4096).
4. S13 L5 — overclaim: "never more than ten crumbs" (needs n ≥ 4096 in Lean).
5. S21 L2 — overclaim: "every claim matched to a named step" (false given the UNSUPPORTED list).
6. S21 L1 — "word for word" → "precisely".
7. MANIM S13 — negative coin orders must use mirrored sides (Lean `flipB`).
8. MANIM S11 vs script S11 — "5 steps" vs "six steps".
9. S10 note — file of `apBlock` is `LN/Closure.lean`.
10. S02 note refers to a line S20 does not contain.
UNSUPPORTED flags: #1, #2 fine as motivation; #3, #4, #5 to be reworded; three more claims
(issues 2, 4, 6) were missing from the list.
Pedagogy: motivate "largest crumb at the bottom, sides alternating" (S08); show notes and
change on n = 22 before the parity wall (S16–S17); pose the fives/sixes as a question (S12).
