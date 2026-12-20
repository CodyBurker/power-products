# AGENTS.md — operating notes for agents working in this repository

`CHARTER.md` is authoritative on integrity, git and documentation rules. The research order is
the one in `research/plan_review.md`, adopted by the owner on 2026-12-05.

## CURRENT MISSION (owner, 2026-12-19): find a beautiful proof

Read [strategic adjustment 6](research/beautiful/MISSION_ADJUSTMENT_6.md) (latest: reopen focused
exploration of the remaining sources of complexity before production; agents A, B, C, DS, D;
common brief `research/beautiful/ADJ6_BRIEF.md`) and [strategic adjustment 5](research/beautiful/MISSION_ADJUSTMENT_5.md) for current
priorities. Finish Free Sixes in Lean and review elegance before explainer production.
Defer counting distinct solutions until the owner reopens it.

**State on 2026-12-20 ≈ 08:50 UTC** (read `research/beautiful/SYNTHESIS_3.md` and the last section of
`research/beautiful/HANDOFF.md`): the review of adjustment 6 is closed; the chosen verified proof is
"coins, crumbs, change" balanced by rule (`power_products_coins_notes`, `exp/fc-lean` @ 87324ff; example
`exp/example-coins` @ a12a6ee); the paper (`research/beautiful/paper/power_products.pdf`), the explainer
script, the Manim plan and the storyboard are on master. Open items are listed in HANDOFF.md.

The conjecture is proven in Lean (master, `power_products_proven`; and the binary Design L,
`exp/binary-final`). The standing mission is now **`research/beautiful/MISSION.md`** (the owner's
text, verbatim): discover a substantially more elegant proof (target Tier A, stretch Tier S), fit
for a 3Blue1Brown-style explainer, with a portfolio of research agents A–H. Read it first, then
`research/beautiful/MISSION_ADJUSTMENT_1.md`, `MISSION_ADJUSTMENT_2.md` and `MISSION_ADJUSTMENT_3.md` (owner's strategic adjustments,
verbatim; the second makes Tiling v3 the primary target and sets milestones M1–M6; the third asks for
convergence: compare G's and CL's constructions, a general parity/graph closure theorem, closing all
obligations, the Lean inventory theorem as integration target, compression, and the decision report A–D)
and `MISSION_ADJUSTMENT_4.md` (**Lean-first**: nothing is established until kernel-checked; paper proofs are
candidate arguments; M6 Lean verification comes before M5 manuscript; claim ↔ theorem map in
`research/beautiful/LEAN_MAP.md`; the Lean development of the new proof is on `exp/slide-lean`),
`SYNTHESIS_1.md` (the three-layer frame: tiles / clock / ladder), `HANDOFF.md` and `STATUS.md` (the orchestrator's running state; the central
directory also holds RESEARCH_PLAN, DISCOVERIES, CONJECTURES, OBSTRUCTIONS, ELEGANCE_SCORECARD,
DEPENDENCIES, BEST_PROOF, STORYBOARD), and keep them current. Never modify or compromise the certified proofs.
After a context compaction or in a new session: re-read MISSION.md, HANDOFF.md and STATUS.md before doing anything else.

## Start here (every session)

1. `git fetch --all --prune`, then `git branch -r` and `git log --oneline --all -n 20 --decorate`.
   Another agent may have pushed since you last looked. The default branch is `master`.
2. Read `PROGRESS.md`, then `research/plan_review.md`, then the tail of `RESEARCH_LOG.md`.
3. Pick the first unclaimed step in `PROGRESS.md`, write your branch in its row, commit, push.

## Surviving a sudden stop

Sessions are run until the owner's credits run out, with no warning and no clean shutdown. The
next agent has only what is on GitHub. Therefore:

- Push after **every** commit. Never hold more than about 20 minutes of uncommitted work.
- Update `PROGRESS.md` and append to `RESEARCH_LOG.md` in the same commit as the work, not later.
- Long computations write results incrementally to `data/` and are committed while they run;
  a sweep that dies must leave its finished part on the remote.
- Insights go into the repo (log, `OPEN_QUESTIONS.md`, `research/`) the moment they exist.
- Record dead ends in `research/failed_approaches.md` (create it at the first one).

## Branches

- `master`: coherent, checked state only. After each verified step:
  `git fetch origin && git merge origin/master && scripts/check.sh && git push origin HEAD:master`.
  Fast-forward or merge only; never force-push, never rewrite.
- Session or task branches hold work in progress; experiments go on `exp/<topic>`. Push them all.
- Sub-agents share one working tree: give each a disjoint set of files. **Each sub-agent commits
  and pushes its own files itself** (owner, 2026-12-06), at least every 15–20 minutes and after
  every meaningful result, with
  `flock .git/agent.lock bash -c 'git add <its dir> && git commit -m "…" -- <its dir> && git push origin HEAD:<session branch>'`.
  Sub-agents push only to the session branch, never to `master`; the supervising agent merges to
  `master` after `scripts/check.sh`. Put this in every sub-agent brief.

## Environment

- Toolchain: Lean 4.36.0 via elan (`lean-toolchain`); Mathlib pinned at tag `v4.36.0`.
- Fresh machine: install elan (see README), then `lake exe cache get && lake build`.
  Never let Lake rebuild Mathlib from source: if `lake build` starts compiling `Mathlib.*`, stop and
  rerun `lake exe cache get`.
- Python: 3.13; `python3 -m venv .venv && .venv/bin/pip install -r requirements.txt` (sympy pinned).
- Single-file checks: `lake env lean path/to/File.lean` (needed for anything importing Mathlib).

## Before every commit of verified Lean code

Run `scripts/check.sh`. It fails on: a changed `PowerProducts.lean` (checksum in `SHA256SUMS`),
build errors, `sorry` / `admit` / `native_decide` / `axiom` / `implemented_by` / `@[extern]` in the
verified library (`PowerProducts.lean`, `PowerProducts/**`), any theorem depending on axioms
beyond `propext`, `Classical.choice`, `Quot.sound`, or a broken Python certifier.

## Layout rules

- `PowerProducts.lean` is the immutable specification. Never edit it; new modules go in
  `PowerProducts/` and import it.
- Unverified or experimental Lean goes in `research/scratch/` (not part of the Lake library) or on
  an experiment branch.
- Python tools are untrusted discovery aids; only Lean results count as PROVEN.

## Long sweeps and stored solutions

- `scripts/sweep_and_push.sh "<n values>"` runs `scripts/cube_construct.py` per n, saves each
  verified solution as `data/cube_solutions/n<NNNNN>.json.gz` (fields n, lhs, rhs, method, …),
  appends a summary line to `data/cube_sweep.csv`, and commits + pushes at least every
  `PUSH_EVERY` seconds (default 300). It skips n already saved, so it can simply be restarted.
- While such a sweep runs, wrap your own git commands in `flock .git/agent.lock …` to avoid
  index-lock clashes with its automatic commits.
- Check stored solutions with `scripts/verify.py`-style exact checks before relying on them; they
  are COMPUTATIONALLY VERIFIED, not Lean-verified.
