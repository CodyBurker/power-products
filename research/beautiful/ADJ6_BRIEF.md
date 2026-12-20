# ADJ6_BRIEF — common brief for the research agents of strategic adjustment 6

(Orchestrator, 2026-12-20. Read `MISSION_ADJUSTMENT_6.md` in full first; it is the owner's text and
it defines your direction. This file gives the facts, the baseline and the working rules.)

## 0. The problem and what counts

`PowerProducts.lean` (immutable): for every n ≥ 3, split 1..2n into n ordered pairs (base, exponent),
put the powers on two sides, equal products. Three kernel-checked proofs exist (certificates +
W1 on master; three-slide `power_products_slide` on exp/slide-lean 1d9d65b; Free Sixes
`power_products_free6` on exp/free6-lean 2307610). **We already have a proof; take mathematical
risks.** Wanted: a perspective from which several of the technical problems below become
consequences of one simple principle, fit for a 3Blue1Brown-style explanation.

Status words, always: **LEAN** (kernel-checked, axioms ⊆ {propext, Classical.choice, Quot.sound},
no sorry) / **CAND** (paper argument) / **TESTED** (computation, with an evidence record).
Nothing is established until LEAN. A finite sweep is never a substitute for the general argument.

## 1. The verified frame (you may reuse it, or replace it — say which)

N = 2n. Write x = 2^j·m (m odd): cell at level j of column m.
* Bases: all cells of columns with ≥ 3 cells (m ≤ N/4). Exponents: O = odd numbers in (N/4, N]
  and V = {x ≡ 2 mod 4, x > N/2}; S = O ∩ (N/4, N/2] = {σ, σ+2, …, τ}; V = 2·S.
  #bases − n = 0, −1, +1, 0 for n ≡ 0, 1, 2, 3 (mod 4).
* Tile: a signed zero-sum set of exponents on consecutive cells of one column; torque
  D = Σ (offset in the tile)·(signed exponent), independent of the position; turning the tile over
  (exchanging the sides) negates D. **A partition of the exponents into tiles that stack exactly
  on the columns, with Σ D = 0, is a solution** (LEAN: `LN/TileFrame.lean`, `LN/Columns.lean`,
  `LN/Inventory.lean`, `LN/Assemble.lean`; frame theorem `solution_of_inventory…`; any new
  construction that produces such an inventory gets its end-to-end Lean proof cheaply).
* Packing used so far: usable height L of a column ≡ 0, 1, 2, 3 (mod 4) → head tile of size
  0, 5, 6, 3, then quads. Counts of columns with L odd / ≡ 1 / ≡ 2: m ≈ N/12, F ≈ N/60, H ≈ N/120.
* Known tiles: triple {s, v ‖ b} (two odd, one in V); quad of two equal-length dominoes; "coin" =
  four consecutive odd numbers {x, x+6 ‖ x+2, x+4}, eight orders give D ∈ {0, ±6, ±8, ±10};
  five = triple with b + 4 paid by a pair of difference 4; free six = V-domino {w, w+4} + coin.
* The cell 1 can hold any exponent (1^z). The square (p²)^e = p^(2e) turns the exponent p² into a base.

Read: `git show origin/exp/beauty-n:research/beautiful/n/ONE_PAGE.md` (one page),
`…/n/PATH_FREE_SIXES.md` (the discovery path of the baseline, 23 moves) and
`…/n/data/path_tally.md`; `git show origin/exp/free6-lean:Free6/Layout.lean`, `Free6/README.md`;
Lean sources of the frame: `git show origin/exp/free6-lean:LN/<File>.lean`
(TileFrame, Columns, Balance, Inventory, Families, Closure, ClosureExplicit, Greedy, Counting).

## 2. The baseline to beat: Free Sixes (strongest verified construction)

Tally of its discovery path (Agent N): **23 moves, 16 choices, 5 constants, 9 exceptions,
12 pieces of hidden work** (and 8 "missing motivations"). Its mechanisms: two triple families
(fold s + v = b, slide s′ + b′ = v′) with split a/c and parity bit h; fives from fold triples;
free sixes; five free runs R1, R23, R4, W and a domino; closure by dominoes → pairs → quads with
re-cuts, a window quad (form bit), hole and hole pair for the square; class rules by n mod 8
(square for n ≡ 1 mod 4 with hole pair iff n ≡ 1 mod 8, 1-triple for n ≡ 2 mod 8, 1^(2^t) for
n ≡ 6 mod 8, loose exponent z); balance by greedy mirroring + bank of coins + parity switch;
position inequalities (threshold n ≥ 4096 in Lean, certificates below; the rules themselves work
with no search for 3989 of the 4093 values n ≤ 4095 and for every n ≥ 438 tested).

## 3. Before you repeat something

`research/beautiful/OBSTRUCTIONS.md`, `DISCOVERIES.md`, `research/failed_approaches.md` (if
present) record what failed and under which assumptions. Repeat a failed idea only with a
genuinely different assumption, and say which.

## 4. Independence (owner, adjustment 6 §2)

Until the orchestrator opens the synthesis round, do **not** read: the directories of the other
adjustment-6 agents (`research/beautiful/a6`, `b6`, `c6`, `d6`, `k6`, `orch`), `research/beautiful/ds`
and branch exp/beauty-ds, and `research/beautiful/PAIRED_FIVES.md` (Agent B: only after your
independent first report is pushed, as your own brief says). The baseline material of §1–§3 is
shared ground.

## 5. Working rules

* Your own worktree; `git fetch origin && git checkout -b <your branch> origin/master`, work only
  in `<your directory>`, and **commit and push yourself every 15–20 minutes and after every
  result**: `git add <dir> && git commit -m "…" -- <dir> && git push -u origin HEAD:<your branch>`.
  Never push to master. Never force-push. Sessions can stop without warning: only what is on the
  remote survives. Keep `<dir>/LOG.md` current (what was tried, result, status word).
* Never edit `PowerProducts.lean`, `PowerProducts/`, `Certs/`, `PowerProductsFinal.lean`, or the
  files of the verified proofs (LN/, Slide/, Free6/, Example/, BinaryDesign/). New Lean goes in
  your directory. No sorry / admit / native_decide / axiom / implemented_by / @[extern].
* Python: `/home/user/power-products/.venv/bin/python`. Exact verifier and builder of the
  baseline: `git show origin/exp/beauty-n:research/beautiful/n/scripts/build.py` (copy it into your
  directory; `verify` checks "permutation of 1..2n" and prime-by-prime equality exactly).
* Lean (Lean 4.36.0, Mathlib v4.36.0): `export PATH=$HOME/.elan/bin:$PATH`; check a single file with
  `cd /home/user/power-products/.claude/worktrees/audit-slide && lake env lean /abs/path/File.lean`
  (that tree has Mathlib, LN, Slide, Free6, Example built; read-only for you: no `lake build`,
  no git there). Never run `lake update`, `lake clean`, `lake exe cache get`. The machine has
  15 GB and 4 cores shared by ≈ 7 agents: check `free -g` first, one Lean process at a time,
  keep `omega` contexts small (use `clear`/small lemmas), sweeps on one core (`nice`).
  Formalize a foundational identity early (a 20-line file), not a whole development.
* Every computational claim gets an evidence record: implementation + commit, parameters, range,
  search/fallback allowed or not, verification method, failure count, completion line.
* Validate global inventory and coverage by exact check (a sweep over n, no search) before
  investing in Lean beyond the foundational identities.

## 6. Deliverables

1. `<dir>/INITIAL.md` — pushed by **≈ 08:30 UTC** (earlier is better; partial is fine): what you
   explored, your best perspective or candidate, precise obstructions and negative results.
2. For every serious candidate, `<dir>/CANDIDATE_<name>.md` with the comparison of adjustment 6 §3
   against Free Sixes: concepts eliminated / introduced; exceptions eliminated / introduced;
   independent choices; hidden bookkeeping and obligations; number and nature of capacity
   inequalities; dependence on finite certificates; smallest faithful worked example; visual and
   pedagogical advantages; Lean status; **where complexity moved**; and a discovery story (how a
   curious viewer would find it from the puzzle). Use N's tally (moves / choices / constants /
   exceptions / hidden work). Shorter notation, renamed machinery, hidden case distinctions and
   Lean line counts do not count as simplification.
3. Your final message to the orchestrator: ≤ 400 words — result, status words, files, the smallest
   precise statement that blocks completion (if any), and what you would combine it with.
A proof that something is unavoidable under precise assumptions is a result too.
