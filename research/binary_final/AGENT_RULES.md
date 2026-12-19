# Rules for every agent of sprint 2 (2026-12-19/20)

Worktree (shared by all agents): `/home/user/power-products/.claude/worktrees/agent-a1661d142dc322ffc`,
branch `exp/binary-final`. Work ONLY there. Each agent owns the files named in its brief and
edits nothing else (ask the main session if another file must change).

## Goal of the sprint
(a) Finish the elegant proof in Lean: `∀ n ≥ 4096, DesignLOpen n`, hence `BinaryTheorem`, hence
(with the kernel-checked certificates for 3 ≤ n ≤ 4095) the unchanged `PowerProductConjecture`.
(b) A human-readable, publish-ready PDF of the proof.

## Hard rules (owner)
- Never edit `PowerProducts.lean` (immutable spec) or anything under `PowerProducts/`, `Certs/`,
  `PowerProductsFinal.lean` (the existing proof must stay untouched).
- No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `@[extern]`, no `decide` on big
  instances as a substitute for proof, no weakening of statements. Only the axioms `propext`,
  `Classical.choice`, `Quot.sound`. End every file with `#print axioms` for its main theorems.
- Labels in everything you write: LEAN (kernel-checked, axioms printed), TESTED (numerical),
  PAPER (hand proof), OPEN. Never call something proven that is not LEAN.
- Never force-push, never rewrite history, never push to `master`, no pull requests.

## Commit and push (sessions can die without warning)
After every meaningful result and at least every 15-20 minutes:
```
cd /home/user/power-products/.claude/worktrees/agent-a1661d142dc322ffc
flock .git-agent.lock bash -c 'git add <your files> && git commit -q -m "<msg>" -- <your files> && git push -q origin HEAD:exp/binary-final'
```
(If the push is rejected because the remote moved: `git fetch origin exp/binary-final && git merge --no-edit FETCH_HEAD`, then push again.)
Commit only your own files (`-- <paths>`). A file that does not compile may be committed only with
`WIP` in the commit message and a comment at the failing spot; never leave `sorry` in a file that
other files import. Keep a short dated log in your `*_LOG.md` (what is LEAN, what is next) and
commit it with the work, so that a successor can resume from GitHub alone.
End commit messages with the attribution lines your own instructions give you, plus
`Claude-Session: https://claude.ai/code/session_01H563APhxShmEAJZf6ZMGvQ`.

## Lean tooling
```
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/power-products/.claude/worktrees/agent-a1661d142dc322ffc
lake env lean BinaryDesign/YourFile.lean          # check one file against the built library (seconds)
lake build BinaryDesign.YourFile                  # build its .olean so that others can import it
```
- The library `BinaryDesign` (Compose, DesignL, Cover, Demand, Final, Spec) is built. NEVER let
  Lake rebuild Mathlib (`.lake/packages` is a symlink to the main checkout; if you see
  `Mathlib.*` compiling, stop). Do not run `lake update`, `lake clean`, `lake exe cache get`.
- The machine has 4 cores and 15 GB shared by 5 agents and a background certificate build.
  Compile one file at a time; keep files small (split a file that takes > 2 minutes); do not
  start long `#eval`s inside library files (put tests in `research/binary_final/tests/`).
- Definitions: `BinaryDesign/DesignL.lean` (namespace `PowerProducts.DesignL`); L2's copies in
  `BinaryDesign/Demand.lean` (namespace `PowerProducts.BinaryDemand`) agree with them by `rfl`
  (`sig`, `tau`, `cD`, `aD`, `runs`, `runCount`, `qNeed`, ... : `show`/`rfl`/`change` converts).
  EXCEPTION: the recursive `pairUp` (hence `junkRaw`, `looses`) is not `rfl`-equal; use
  `DesignL.pairUp_eq`, `DesignL.junkRaw_eq` (Count.lean).
- Paper proof: `research/binary_final/ref/PROOF.md` (Design L v4), reference implementation
  `ref/verify.py`; state and routes: `research/binary_final/HANDOFF.md`; statements to prove:
  `BinaryDesign/Spec.lean`.
- Arithmetic with floors: unfold the parameters (`sig`, `tau`, `cD`, `aD`, `x0`, …) and use
  `omega`; products of two variables must be made atoms first (`set`/`generalize`).
  Useful ready lemmas in Demand.lean: `designL_ineqs_D`, `designL_chains`, `sig_tau_bounds`,
  `designL_counts_D`, `designL_cell_count_D`, `total_cells`, `designL_cut`, `designL_cut_junk`,
  `designL_junk_le`, `designL_J`, `colLen_one`, `pD_col`, `designL_psq`.

## If you get stuck
Test the statement numerically first (Lean `#eval` on Bool versions or Python) before a long proof
attempt. If a spec statement is false or needs a hypothesis, stop and report it. Record dead ends
in your log. When done, your final message must list: theorem names, file, axioms printed,
commit hash, and anything still OPEN.
