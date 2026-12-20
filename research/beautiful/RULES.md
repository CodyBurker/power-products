# Rules for the research agents of the beautiful-proof program

Read `research/beautiful/MISSION.md` (your section and §1–§5) and `research/beautiful/STATUS.md`, `DISCOVERIES.md`, `CONJECTURES.md`, `OBSTRUCTIONS.md`
(research map, hints) before starting.

## Integrity
- Never modify or weaken the certified proofs: `PowerProducts.lean`, `PowerProducts/`, `Certs/`,
  `PowerProductsFinal.lean`, `BinaryDesign/`, `PowerProductsBinary.lean`. Work only in your own
  directory `research/beautiful/<x>/`.
- Label every claim: LEAN (kernel-checked; `#print axioms` shows only propext, Classical.choice,
  Quot.sound; no sorry/admit/native_decide/axiom), PAPER (complete hand proof written in your
  files), TESTED (computation; state the exact range and the script), CONJECTURE, OPEN, REFUTED or obstruction (impossibility:
  state the assumptions precisely; do not generalize a failed construction into a failed
  approach). Never upgrade a label without the evidence. Keep three things separate: elegance,
  mathematical confidence, formalization status.
- Independently verify (by your own script or proof) any earlier claim you build on. Do not
  repeat an earlier failed search unless you name the new idea that changes its assumptions.
- Use computation as a discovery instrument: every search must end in a human-readable statement
  (a pattern, a conjecture with its tested range, or the exact reason of failure).

## Lean-first (owner, 2026-12-20, MISSION_ADJUSTMENT_4.md)
- A result is *established* only when the Lean kernel has checked it. PAPER means "candidate
  argument awaiting formal verification"; TESTED means "discovery tool". Say so in every summary.
- Formalize foundational results early, especially those other agents depend on. Every claim you
  make gets a row in `research/beautiful/LEAN_MAP.md` (through your SUMMARY): Lean name or
  "CANDIDATE". A simplification replaces an established result only after it is itself LEAN.
- Lean work for the new proof happens in the shared worktree
  `/home/user/power-products/.claude/worktrees/slide-lean` (branch `exp/slide-lean`): own only the
  files assigned to you; commit only those, under
  `flock /home/user/power-products/.git/slide.lock`; read `Slide/README.md` first.

## Branch, files, cadence (sessions can die without warning)
- You work in your own git worktree on your own branch `exp/beauty-<x>` (create it from the
  current HEAD: `git checkout -b exp/beauty-<x>`), and push with
  `git push -q origin HEAD:exp/beauty-<x>` after every meaningful result and at least every
  15–20 minutes. Never push to `master` or another agent's branch, never force-push, no PRs.
- Keep `research/beautiful/<x>/LOG.md` (dated entries, newest last: what was tried, what was
  found, dead ends with reasons) and `research/beautiful/<x>/SUMMARY.md` (at most ~2 pages,
  always current: the best statements you have, each with its label; the open questions; what
  you would do next). A successor must be able to continue from GitHub alone.
- Commit messages end with the attribution lines your own instructions give you, plus
  `Claude-Session: https://claude.ai/code/session_01H563APhxShmEAJZf6ZMGvQ`.

## Machine
- 4 cores, 15 GB, shared by eight agents and a background Lean build. One process at a time per
  agent; every search with an explicit time limit (a few minutes); no multi-process pools.
- Python: `/home/user/power-products/.venv/bin/python` (3.13, ortools 9.15 for CP-SAT, sympy).
- Earlier material on other branches: read with `git show origin/<branch>:<path>` (e.g.
  `origin/exp/elegant-induction:research/elegant_induction/{LOG.md,Split.lean,atoms.py,doubling.py}`,
  `origin/exp/elegant-proof:research/elegant/{results.md,ideas.md,proof_draft.md,binary_families.py}`,
  `origin/exp/binary-final:research/binary_final/ref/PROOF.md`, `origin/exp/binary-final:BinaryDesign/*.lean`,
  `origin/exp/binary-final:paper/power_products.tex`).
- Lean (only for results worth formalizing; Lean 4.36.0, Mathlib v4.36.0): in your worktree,
  `mkdir -p .lake && ln -sfn /home/user/power-products/.lake/packages .lake/packages`, then
  `export PATH=$HOME/.elan/bin:$PATH; lake env lean research/beautiful/<x>/File.lean` for a
  single file importing Mathlib (and `PowerProducts.Basic` after
  `cp -rn /home/user/power-products/.lake/build .lake/`). Never let Lake rebuild Mathlib; never
  run `lake update`, `lake clean` or `lake exe cache get`.

## What to deliver
The mission asks for understanding, not just existence: prefer a statement that explains why
over a construction that merely works. Your final message (and SUMMARY.md) must give: (1) your
strongest results, each with label and file; (2) the exact obstructions met; (3) the candidate
proof architecture you believe in most, scored honestly on the mission's scorecard (§3);
(4) what the other agents should know; (5) branch and last commit hash.
