# HANDOFF — how to resume the beautiful-proof program after a context reset or a new session

1. Read `MISSION.md`, `MISSION_ADJUSTMENT_1.md`, `MISSION_ADJUSTMENT_2.md` and `MISSION_ADJUSTMENT_3.md` (verbatim owner texts; the latest is the current strategy), then `SYNTHESIS_1.md`,
   `STATUS.md`, `RESEARCH_PLAN.md`, then
   `DISCOVERIES.md`, `CONJECTURES.md`, `OBSTRUCTIONS.md`, `ELEGANCE_SCORECARD.md`, `BEST_PROOF.md`.
2. `git fetch --all --prune`; the agents' work is on `origin/exp/beauty-a` … `exp/beauty-h`, each
   with `research/beautiful/<x>/LOG.md` and `SUMMARY.md` (read the SUMMARY files first:
   `git show origin/exp/beauty-<x>:research/beautiful/<x>/SUMMARY.md`).
3. Sub-agents do not survive a session loss. Relaunch an agent from its branch with a brief that
   says: read RULES.md, MISSION.md (its section), its own LOG.md and SUMMARY.md, and the central
   files; continue from "what I would do next". Briefs used at launch are paraphrased in
   RESEARCH_PLAN.md (portfolio) and MISSION §6–§13.
4. The orchestrator is a researcher too (MISSION §16): review the actual mathematics, synthesize
   across agents, update the central files after every round, commit and push to master
   (documentation only; code and experiments stay on exp/ branches until checked).
5. Certified proofs: never modify. Master holds W1 (`power_products_proven`). Design L is on
   `exp/binary-final` (`BinaryDesign/`, `scripts/check_binary.sh`, `paper/`); see
   `research/binary_final/HANDOFF.md` there, and "Old obligations" in STATUS.md.
6. Owner constraints: usage limits (the owner states a deadline per session; stop before it),
   push after every commit, no pull requests unless asked, full Lean certification before any
   claim of "proved", hands-on work on sub-agents with the main session orchestrating.
