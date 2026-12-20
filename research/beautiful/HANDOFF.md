# HANDOFF — how to resume the beautiful-proof program after a context reset or a new session

Read [adjustment 5](MISSION_ADJUSTMENT_5.md) on every restart. Resume at the first unfinished
milestone, including the post-Free Sixes elegance review. Counting solutions is deferred.

1. Read `MISSION.md`, `MISSION_ADJUSTMENT_1.md` … `MISSION_ADJUSTMENT_4.md` (verbatim owner texts; 3 and 4 cover: convergence, and **Lean-first**), `COMPARISON.md`, `LEAN_MAP.md`, then `SYNTHESIS_1.md`,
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
7. Lean-first (MISSION_ADJUSTMENT_4): the Lean development of the new proof lives on `exp/slide-lean`
   in the shared worktree `.claude/worktrees/slide-lean` (libraries `LN/` = frame and generic
   lemmas, `Slide/` = the slide design; `Slide/README.md` is its handoff; lock for commits:
   `flock /home/user/power-products/.git/slide.lock`). A fresh machine needs `.lake/packages` linked
   and the PowerProducts + Certs ≤ 4099 oleans (see RULES.md "Machine"). Every claim's Lean status
   is in `LEAN_MAP.md`; nothing is called proved before its row says LEAN.


## Operational lessons of 2026-12-20 (read before running Lean agents)
* Agents with an isolated worktree cannot write or run git in the shared worktree
  `.claude/worktrees/slide-lean`; they work in their own worktree on a local branch tracking
  `origin/exp/slide-lean` (or `origin/exp/free6-lean`), copy the small LN/Slide build outputs
  (never the Certs build: disk), merge origin before each push. `flock .git/…` fails in a worktree
  (`.git` is a file); plain git works.
* 15 GB RAM: a Lean process near 11 GB is killed (exit 137). `omega` takes every hypothesis in
  context: keep disjunctions out, case-split on flags first, lemmas for an arbitrary `P : Params`
  with a facts structure (never unfold `params n` inside a proof). One build at a time per agent.
* "LEAN" in a commit message is not evidence. Evidence = `scripts/check_slide.sh` (later
  `--full`, and `scripts/check_free6.sh`) passing at that head, run after the last edit; the
  orchestrator re-runs it before recording LEAN in LEAN_MAP.md.
* Agent ids for resuming (this session only): LA ae52fd22b3a78c51f, LN a582764a83b795016,
  LC a0f4c18e96da059ed, LF a1580e2d48514a5b7, G aaf86ce7e9d5ba792, CL a0057917f8c6711e0,
  RV a598b7f344d5f9484, N ab681f9ee7c1c968a.

## Adjustment 6 (2026-12-20 ≈ 04:50 UTC) — for the next session

Read `MISSION_ADJUSTMENT_6.md`, `ADJ6_BRIEF.md`, the table in `STATUS.md`. Agents A, B, C, D, K
work on branches exp/adj6-{a-conserve,b-symmetry,c-uniform,d-bounds,k-coins} in
`research/beautiful/{a6,b6,c6,d6,k6}`; DS on exp/beauty-ds; N on exp/beauty-n. Each pushes
`INITIAL.md` first. The orchestrator's own lead is `orch/COIN_GRID.md` (not to be shown to
A–D and DS before the synthesis round). Paired fives: B reads it after its own first report;
nobody else before synthesis. Old agent worktrees (first portfolio, binary designs) were removed
to free disk; all their branches are on the remote.
Agent ids of this session (resumable with SendMessage while the session lives): A af2dfa9533d40bdbf,
B a6db6eec9a978b799, C a4b6ddb4242f1f62a, D aaa318dfb6a8d87b7, K ac61a403eb4b8a764,
DS a74bceaa0f19fe29d, N ab681f9ee7c1c968a; idle: LA ae52fd22b3a78c51f, LN a582764a83b795016,
LC a0f4c18e96da059ed, LF a1580e2d48514a5b7, EX a0e013df757c195e4.

Budget rule since 2026-12-20 ≈ 06:15 UTC (owner): sub-agents on Opus only, few at a time, narrow
briefs. Opus agents of this phase: LF a1580e2d48514a5b7 (Coins Lean), D aaa318dfb6a8d87b7,
A2 a820c23d1f1a43f95, C2 a65eb387482e37a36. State of the review: `SYNTHESIS_2.md`.

## After checkpoint S2 (2026-12-20 ≈ 08:25 UTC) — state for the next session
* **Decision** (`SYNTHESIS_3.md`, `ELEGANCE_SCORECARD.md` "M4 DECISION"): the chosen verified
  proof is *coins, crumbs, change balanced by rule*: `power_products_coins_notes`,
  exp/fc-lean @ 87324ff (audit `scripts/check_coinsn.sh --full`; LEAN_MAP §0d); worked example
  exp/example-coins @ a12a6ee (`Example/CoinsRule.lean`; LEAN_MAP §4b; n = 11 smallest instance,
  close-ups 14, 22, 37, 48). Exploration under adjustment 6 is closed.
* **Texts to derive production from:** `n/PATH_COINS_RULE.md` (exp/beauty-n 592be75),
  `CoinsN/README.md` (exp/fc-lean), `example/COINS_EXAMPLE.md` (exp/example-coins),
  `review/cold_coins_rule/README.md` (defects of the text to repair), `SYNTHESIS_3.md`.
* **Unverified candidate on record:** columns of four with a tray, exp/adj6-q4-rule e7808d6
  (`q4/RULE.md`, `q4/TRAY2.md`), on DS's exp/beauty-ds 984facb.
* **Production done and on master (≈ 08:52 UTC):** `paper/power_products.pdf` (22 pages, source,
  `check_paper.py`; refereed, `review/referee_paper/`), `EXPLAINER_SCRIPT.md` (22 scenes, 27:44),
  `MANIM_PLAN.md`, `STORYBOARD.md`, `explainer/` (checked, `review/explainer_check/`); LEAN_MAP §4c;
  `BEST_PROOF.md` rewritten.
* **Left for the owner / a next session:** (1) a timed human read-through of the script;
  (2) the author name in `paper/power_products.tex` (`\paperauthor`); (3) whether to merge
  `LN/`, `FC/`, `Coins/`, `CoinsN/` into master's verified library (not done: master's library
  and `scripts/check.sh` were left exactly as they are); (4) whether to spend effort on a Lean
  verification of "columns of four with a tray" (needs a new frame; `q4/RULE.md`, `q4/TRAY2.md`);
  (5) counting distinct solutions stays deferred by the owner.
* Audit tree `.claude/worktrees/audit-slide` is at exp/fc-lean 87324ff with everything built.
* Sub-agents on Opus only (owner, budget); few at a time; the orchestrator re-runs every audit.
