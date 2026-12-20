# STATUS — where the beautiful-proof program stands (orchestrator, kept current)

Mission: `MISSION.md` (owner's text, verbatim) + `MISSION_ADJUSTMENT_1.md` (owner, verbatim,
after round 1). Synthesis: `SYNTHESIS_1.md` (read this first after the mission). Plan:
`RESEARCH_PLAN.md`. Results: `DISCOVERIES.md`, `CONJECTURES.md`, `OBSTRUCTIONS.md`. Evaluation:
`ELEGANCE_SCORECARD.md`, `BEST_PROOF.md`, `STORYBOARD.md`, `DEPENDENCIES.md`. Resuming after a
reset: `HANDOFF.md`. Rules for agents: `RULES.md`.

Last update: 2026-12-20 ~00:45 UTC.

## Phase
Round 1 (exploration) done for B, F, H; A, C, D, E, G have pushed substantial results.
Phase 2 (synthesis) written: `SYNTHESIS_1.md` — the three-layer frame *tiles / clock / ladder*.
Round 2 starting with the owner's adjusted allocation.

## The picture in five lines
1. A solution = (T) a tiling of the exponent set by zero-sum tiles of sizes 3, 4, 5, + (C) the
   numbers of 3s and 5s fit the column heights (Agent B's clock criterion), + (L) Σ D(T) = 0.
2. The three layers are independent (tiles keep their balance wherever they sit).
3. (L) is solved by a ladder of AP quads (G's 0, ±3d, ±4d, ±5d), which replicates under doubling.
4. Doubling Φ acts on the whole board; everything doubles except O(1) elements at the four ends
   of the exponent chains and one tear per block of binary 1s (handled by layer C with a reserve).
5. Open: supply (T) explicitly (O1, L-lite in the frame) and recursively (O2, eight transitions).

## Round 2 roster (owner's allocation: 35 recursion / 35 L-lite / 15 alternatives / 10 review / 5 synthesis)
| Agent | Task (SYNTHESIS_1 §6) | Branch |
|---|---|---|
| G | O1: Theorem G (2n ≥ 6352, PAPER outline + TESTED; g/TILING.md). Round 3: Tiling v3 in pure frame form (column 1 ordinary, C's balance as black box, self-contained) → g/TILING3.md | exp/beauty-g |
| F | done: frame attacked (class rules corrected), forcedness chain C1–C11 (f/ROUND2.md, 50d8dc0); idle | exp/beauty-f |
| D, D2 | O2 done as far as Tier B: Run Lemma, 16 rows PAPER (N' mod 8/16, N' > 148), counts γ (K_p = 2, K_q = 4), terminal lemma for n ≡ 1 (64 cases), End Lemma partly (d/END_LEMMA.md, d/TERMINAL.md, 57eb450); idle | exp/beauty-d |
| X (new) | O4 end-to-end hybrid engine, exact checks, long random chains | exp/beauty-x |
| C | O3 balance layer: DONE on paper (c/BALANCE.md, 8835d80); idle | exp/beauty-c |
| E | O6: round 2 reported (V is the currency; no better representation found); idle | exp/beauty-e |
| H | O5 done: review (discard gap found), N = 64 worked example, storyboard v1, scores (h/REVIEW_ROUND2.md, b97178b); idle | exp/beauty-h |
| B | exact packing theorem E + exact reserve theorem R done on paper (b/EXACT.md, 71ec6a7); idle | exp/beauty-b |
| A | round 1 complete; idle | exp/beauty-a |

| R (new) | adversarial review of B/C/D layers done (r/SUMMARY.md, a502c72): cores confirmed, 2 errors + gaps in D's invariant, D5 substantial; idle | exp/beauty-r |

## Old obligations still being closed (certified proofs; not part of the research)
- Certificate library build (main checkout, at n ≈ 2970 of 4099 at 23:21 UTC) → compile
  `PowerProductsBinary.lean`, run `scripts/check_binary.sh --full` in the exp/binary-final
  worktree, merge to master.
- Design L paper: complete 16-page first draft, `paper/` on exp/binary-final (fe75fcb); needs
  author name, repository URL, final `\leanstatus`.

## Next steps for the orchestrator
1. Collect round-2 reports; check the ladder/balance lemma and the first explicit tiling myself.
2. When O1 has a complete PAPER proof: adversarial review (H, F), rewrite BEST_PROOF.md, start
   the manuscript and the Lean plan (frame lemma on top of `BinaryDesign/Compose.lean`).
3. Close the old obligations when the certificate build finishes.
