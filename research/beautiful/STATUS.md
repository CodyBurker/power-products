# STATUS — where the beautiful-proof program stands (orchestrator, kept current)

Mission: `MISSION.md` (owner's text, verbatim) + `MISSION_ADJUSTMENT_1.md` and `MISSION_ADJUSTMENT_2.md` (owner,
verbatim; the second is the current strategy). Synthesis: `SYNTHESIS_1.md` (read this first after the mission). Plan:
`RESEARCH_PLAN.md`. Results: `DISCOVERIES.md`, `CONJECTURES.md`, `OBSTRUCTIONS.md`. Evaluation:
`ELEGANCE_SCORECARD.md`, `BEST_PROOF.md`, `STORYBOARD.md`, `DEPENDENCIES.md`. Resuming after a
reset: `HANDOFF.md`. Rules for agents: `RULES.md`.

Last update: 2026-12-20 ~01:40 UTC.

## Phase
Round 4, under the owner's **strategic adjustment 2** (2026-12-20): Tiling v3 (Agent G's explicit
tiling in the frame) is the primary target; milestones in order
**M1** resolve and explain the observed v3 failures → **M2** rigorous universal closure lemma →
**M3** complete, independently reviewed explicit proof → **M4** compress to the smallest natural
collection of ideas → **M5** self-contained manuscript and storyboard → **M6** end-to-end Lean
formalization against the original specification. Then continue towards Tier A/S.
Current milestone: **M1/M2 in progress** (nothing in M1–M6 is reached yet).

## The picture in five lines (unchanged; SYNTHESIS_1.md)
1. A solution = (T) a tiling of the exponent set by zero-sum tiles of sizes 3, 4, 5, 6, + (C) the
   tiles stack exactly on the column heights, + (L) Σ D(T) = 0.
2. The three layers are independent (tiles keep their balance wherever they sit).
3. (L): greedy mirroring + a ladder/bank of AP quads (PAPER: c/BALANCE.md; LEAN core: g/Bank.lean).
4. (C): exact packing Theorem E (PAPER, b/EXACT.md); the explicit design needs only "one head tile
   by L mod 4, then quads".
5. (T): explicit = Tiling v3 (g/TILING3.md: families PAPER for N ≥ 6352, closure of the free set
   TESTED + sketch = **the open obligation**); recursive = explanation, Tier B, not closed.

## What the orchestrator found about the closure (2026-12-20, PAPER, short)
* **Class invariant.** A quad of four odd numbers with a + b = c + d has an even number of
  elements ≡ 1 (mod 4); a mixed quad a + b = y + y′ (y, y′ ∈ V) has exactly one; a + y = b + y′
  has 0 or 2. So in any quad tiling of the free set, #{free odd x ≡ 1 mod 4} ≡ number of sum-type
  mixed quads (mod 2). G's "remaining gap" (two odd runs of the same class far apart) is this
  invariant: no larger repair menu or search radius can remove it.
* **Even runs close in three lines**: dominoes; two dominoes of one chain are a quad; one left
  over in each chain = a V-domino {w, w+4} around the O-domino {w+1, w+3}.
* Hence the closure problem is exactly a **parity design problem**: choose the block boundaries
  (one-step shifts like G's h) so that every free run is even; the square, the 1-triple and z are
  the only perturbations left. Status: analysis PAPER; the parity rule itself OPEN (G, CL).

## Round 4 roster (owner's suggested allocation: 35 v3 closure + square / 25 geometric
## explanation + structure / 20 recursive invariants / 10 adversarial review / 10 Lean)
| Agent | Model | Task | Branch | State |
|---|---|---|---|---|
| G | Opus | complete explicit v3 proof with a rigorous closure RULE (no fallback search); M1–M3 | exp/beauty-g | running |
| SQ (new) | Opus | square selection (adjustment 2 §2, all seven items): reproduce the 21 failures at bb02613, sweep canonical rules without fallback, why an admissible square exists | exp/beauty-sq | running |
| CL (new) | Fable | geometric closure programme (§3): general closure theorem + invariants; prevent odd runs by construction; layouts with fewer free runs | exp/beauty-cl | running |
| U (new) | Fable | unifying structure (§5): common cancellation theorem, coordinates, symmetry, minimal conceptual core, generality test | exp/beauty-u | running |
| LN (new) | Opus | Lean frame: DONE and re-checked (b18ade1): `solution_of_tiling`, `solution_of_columns`, `balance_blocks`, `packing`, `solution_of_columns_balanced` (ΣD = 0 derived), instances n = 16, 32 — all LEAN. Next (after M2): the v3 layout and `hnum` | exp/beauty-ln | idle |
| X | Opus | recursion at reduced priority: the six resource questions of §4, conservation laws, final report | exp/beauty-x | running, wrapping up |
| R, F | Opus | adversarial review of the complete v3 proof — to be resumed when G's closure rule is written | exp/beauty-r, -f | idle |
| H | Opus | explanatory acceptance test of §7 (five sentences, one page, worked example, exceptional rules, "what would a viewer invent") on the v3 candidate — to be resumed after M2 | exp/beauty-h | idle |
| A, B, C, D, D2, E | Opus | results recorded (DISCOVERIES.md, SYNTHESIS_1 §8–9); not resumed (owner's suggested re-assignments replaced by fresh agents with focused briefs: cheaper than reloading large old contexts) | exp/beauty-a…e | idle |

Decisions that differ from the owner's suggested assignments (owner invited this): fresh agents
SQ/CL/U instead of reusing A/B/E/C (their contexts are long and about other layers; their results
are distilled in the briefs); the two conceptual agents run on Fable (owner, 2026-12-20: "switch
sub agents to fable where it will benefit"); H's storyboard work waits for a stable candidate.

## Certified proofs (not part of the research; never modified)
* Master: W1, `power_products_proven` (LEAN, all n ≥ 3).
* **Design L is now completely LEAN on `exp/binary-final` (e06c2c2)**:
  `PowerProducts.power_products_binary : PowerProductConjecture` compiled against the
  certificates ≤ 4099, and `scripts/check_binary.sh --full` passed on 2026-12-20 01:05 UTC
  (13 files, 375 theorems, axioms within {propext, Classical.choice, Quot.sound}).
  Not yet merged to master (needs `scripts/check.sh` on the merge, i.e. the full certificate
  build to 5397; the background build was stopped at n ≈ 4126 to free the machine for agents).
* Design L paper: `paper/power_products.pdf` on exp/binary-final (16 pages; Lean status sentence
  updated); still needs author name and repository URL from the owner.

## Next steps for the orchestrator
1. Collect SQ, CL, G reports → decide the closure rule and the square rule (M1, M2); have G write
   the complete proof (M3); then R/F review, H acceptance test.
2. Rewrite BEST_PROOF.md and ELEGANCE_SCORECARD.md for the v3 candidate after M3; start the
   manuscript (M5) and the Lean plan on LN's frame theorem (M6).
3. Merge exp/binary-final to master when machine time allows the full check.
4. Stop before the owner's deadline (assumed Mon 2026-12-21 03:00 UTC) with everything pushed.
