# STATUS — where the beautiful-proof program stands (orchestrator, kept current)

Mission: `MISSION.md` (owner's text, verbatim) + `MISSION_ADJUSTMENT_1.md`, `_2.md`, `_3.md` (owner,
verbatim; supplemented by Lean-first adjustment 4 and [current priorities](MISSION_ADJUSTMENT_5.md)). Candidate selection: `COMPARISON.md`. Synthesis: `SYNTHESIS_1.md` (read this first after the mission). Plan:
`RESEARCH_PLAN.md`. Results: `DISCOVERIES.md`, `CONJECTURES.md`, `OBSTRUCTIONS.md`. Evaluation:
`ELEGANCE_SCORECARD.md`, `BEST_PROOF.md`, `STORYBOARD.md`, `DEPENDENCIES.md`. Resuming after a
reset: `HANDOFF.md`. Rules for agents: `RULES.md`.

Last update: 2026-12-20 ~04:10 UTC.

**Pending M4 review.** After DS's independent pass, assess
[paired fives](PAIRED_FIVES.md) at the next checkpoint and record the
decision in `ELEGANCE_SCORECARD.md`. The local exchange awaits Lean verification.

## Lean-first (owner, MISSION_ADJUSTMENT_4, 2026-12-20 ~02:10 UTC)
Nothing below is *established* unless LEAN_MAP.md says LEAN. Milestone order is now
M1 ✓ → M2 (generic closure LEAN; parity statement candidate) → M3 blueprint → **M6 Lean end-to-end**
→ M4 compression (re-verified) → M5 manuscript. Lean development: branch `exp/slide-lean`, shared
worktree; agents LA (architect, Fable: layout, specs, glue, coverage), LC (Opus: Lemma C3), LN
(Opus: generic lemmas), CL (Fable: parity theorem in Lean after its sweep); G writes the blueprint
with threshold n₀ = 4096; RV reviews; N continues only as a discovery aid. U finished (8547b38:
UNIFY.md, Parallelogram.lean LEAN; verdict Tier B, 65/100, ≈ 72–75 once closure is a short theorem).

## Strategic adjustment 6 (owner, 2026-12-20 ≈ 04:25 UTC) — in force

`MISSION_ADJUSTMENT_6.md` (verbatim). Focused exploration is reopened before any production;
M5 / M5a are deferred until this review is complete; counting stays deferred.
Baseline to beat: Free Sixes, discovery-path tally 23 moves / 16 choices / 5 constants /
9 exceptions / 12 hidden work (N, `path_tally.md` on exp/beauty-n).

| Agent | Direction | Model | Branch / directory | Priority |
|---|---|---|---|---|
| A | conservation-preserving construction (complete partition + local exchanges) | Fable | exp/adj6-a-conserve, `a6/` | highest |
| B | symmetry-first balancing (reads PAIRED_FIVES.md only after its own first report; then the Lean lemma) | Fable | exp/adj6-b-symmetry, `b6/` | high |
| C | uniform counting and exceptions (square, hole, loose exponent, the number 1; necessity proofs) | Fable | exp/adj6-c-uniform, `c6/` | high |
| DS | unified tile generation, Single-slide (eliminates / retains / introduces / relocates) | Fable | exp/beauty-ds, `ds/` | continue |
| D | structural bounds and small cases | Opus | exp/adj6-d-bounds, `d6/` | secondary |
| K | orchestrator's lead `orch/COIN_GRID.md` (tiles in fours from whole coins; + − − + balance) | Fable | exp/adj6-k-coins, `k6/` | lead, kept from A–D and DS until synthesis |
| N | discovery path; the same tally for every candidate | Fable | exp/beauty-n | parallel |

**05:45 UTC — first results.** C: FREE COLUMN candidate (column 1 needs no zero sums; leftovers go
there; only d ∈ {−1, 0, +1} remains; rules work for every n ≥ 150 tested; Lean single files
checked by the orchestrator) — see `ELEGANCE_SCORECARD.md`. N: tally method and ranking by
mechanism (exp/beauty-n 4625d8e). Lean fork `exp/fc-lean` started with the generic parts (LF).

**05:55 UTC.** D (exp/adj6-d-bounds 52ce0ad, `d6/`): all Free Sixes specs hold from n = 438
(TESTED to 20000; the 4096 comes from the proofs, not the construction); the 104 failures
classified (33 square below R1 — every failure in [123, 437]; 26 fold run too long; rest tiny
boards); `LowPosition.lean` (D's single file; not re-checked by the orchestrator yet): position +
bank specs for n ≥ 2048. D now redoes this for the free column. LF: FC stage 1 on exp/fc-lean
46e5683 — `FC/Frame.lean`, `FC/Crumbs.lean`, `FC/Shed.lean`; orchestrator's fresh `lake build FC`
passed, `FC.solution_of_crumbs : … → Nonempty (Solution n)` on the standard axioms (generic
part LEAN; layout, cover, position, balance of the candidate are stage 2, started).

**06:20 UTC — checkpoint S1 held early: `SYNTHESIS_2.md`.** Lean target: K's "coins, crumbs,
change" (`Coins/` on exp/fc-lean, LF; room inequalities D). A: Antipode + free column. B, C:
balance in the free-column world. N: independent tally. DS still independent. S2 ≈ 12:00 UTC.

**≈ 06:15 UTC — budget: owner asked to switch sub-agents to Opus.** All Fable agents (A, B, C, N,
DS) were stopped; their work is pushed (DS's uncommitted files saved by the orchestrator as
exp/beauty-ds 984facb; DS also has a second candidate Q4 and a VERDICT.md, to be read at S2).
Running now, all Opus: LF (`Coins/` on exp/fc-lean), D (room inequalities of K's design),
A2 (Antipode + free column, exp/adj6-a-conserve), C2 (fine weight on K's design + frame theorem,
exp/adj6-c-uniform). Not relaunched for now: B (pairs + free column balance), N (independent
tally — one Opus pass at S2), DS. (The S1 time above should read ≈ 06:05 UTC.)

**07:00 UTC — `power_products_coins : PowerProductConjecture` is LEAN** (exp/fc-lean 9facc66;
orchestrator's `scripts/check_coins.sh --full --closed` passed; `LEAN_MAP.md` §0c). A2: Antipode +
free column is not simpler (not pursued). C2: fine weight removes the parity switch but loses the
small example (deferred). Next: worked example from the Lean definitions of `Coins/` (M4a
recheck), N-style tally and discovery path of the verified coins proof, M4 decision, S2.

Common brief: `ADJ6_BRIEF.md`. Independence until the **first synthesis checkpoint (S1): when the
first reports are in, target 09:00 UTC**; then cross-sharing and the combinations of adjustment 6 §2.
At each checkpoint: is further research likely to remove a concept, an exception or a substantial
obligation? Record in `ELEGANCE_SCORECARD.md`.

## Where we are (04:10 UTC) — under strategic adjustment 5
* **M6 done.** Three-slide baseline: `power_products_slide : PowerProductConjecture`, exp/slide-lean
  1d9d65b, full audit passed twice (shared build; from-scratch rebuild by the orchestrator).
* **Free Sixes verified.** `power_products_free6 : PowerProductConjecture`, exp/free6-lean 2307610,
  `scripts/check_free6.sh --full` passed in the orchestrator's fresh checkout. Records with commit,
  command, result, axioms: LEAN_MAP.md §0. Caveat: Free6 still imports the reusable half of Slide.
* **Now: M4 elegance review** (three-slide vs free sixes, same worked example; cold reviewer;
  hidden-work count; decision in ELEGANCE_SCORECARD.md) — in parallel:
  - EX (Opus, exp/example-lean): M4a, smallest faithful Lean-verified worked example (n = 39 first,
    then smaller n / variants), animator's trace;
  - DS (Fable, exp/beauty-ds): is a deeper, simpler construction realistically discoverable?
    (free fives, one triple family, uniform count exceptions, window quad, balance, threshold);
  - discovery paths of both verified versions derived from the Lean definitions (N resumed),
    then fresh cold reviewers.
* **M4a verified (≈ 04:15 UTC, both candidate versions; to be tied to the chosen one after M4)**:
  exp/example-lean 8814d8d, `Example.Slide39.example_main` / `Example.Free6_39.example_main`;
  n = 39 is the proved minimum for the exact rules (n ≤ 20 impossible for this pipeline; n = 22
  only as a labelled sign variant without fives and sixes); close-ups at 78, 80, 81, 130 / 54, 81;
  animator's trace `research/beautiful/example/TRACE.md` on that branch. LEAN_MAP.md §4a.
* Then M5 (manuscript, storyboard) and M5a (`EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`) from the chosen
  verified version. Counting distinct solutions: deferred by the owner.
* Machine: 15 GB RAM shared; a Lean process near 11 GB is killed; light proofs, one build at a time.

## Phase
Round 5, under the owner's **strategic adjustment 3** (convergence, unification, compression).
Milestones (adjustment 2): **M1 done** (the v3 failures are explained: run parities are a
function of n mod 8/16 and were uncontrolled; class invariant; two independent search-free
constructions exist), **M2 in review** (CL's closure Theorems 3–4, PAPER; adversarial review RV
running), **M3 in progress** (complete proof `g/PROOF.md` for n ≥ 5398), M4–M6 not reached.
Decision report A–D of adjustment 3 §11 is due at the end of this round; at present:
A (complete improved proof) no — obligations P1–P6 of COMPARISON.md §3 open;
B (understandable without extensive casework) not yet judged — agent N;
C (suitable for animation) not yet judged — agent N;
D (formalizable in the existing Lean framework) — interface LEAN (`solution_of_inventory`),
construction-specific part not started.

## Selection (COMPARISON.md)
**Primary: CL's slide design** — v3.0 interval layout; every free run made even by three
one-step slides (h: one triple changes family; t: the other form of the window identity;
top: the top exponent N − 1 is the loose one); square = largest odd p² ≤ n, a hole in the odd
run R1; all closing quads local. **Fallback: G's v3.1** (flush layout, 8-row residue table,
long-range P-host quad), preserved, not developed.

## The picture in six lines
1. A solution = (T) a tiling of the exponent set (two chains: O odd, V ≡ 2 mod 4) by zero-sum
   tiles of sizes 3, 4, 5, 6, + (C) tiles stacked exactly on the columns, + (L) Σ D = 0.
2. Layers C and L and the frame are LEAN (exp/beauty-ln): `solution_of_inventory` takes the
   tiles as one inventory, assigns head tiles by height mod 4, derives the quad count and Σ D = 0.
3. Tiles are parallelograms in the (exponent, level) plane; odd primes see the projection
   (zero sum), the prime 2 sees the polar form aq + bp (Agent U's Lemma P, PAPER).
4. Families are runs (AP + AP = AP): A-triples s + v = b (a fold: s_i + b_i constant),
   C-triples s′ + b′ = v′ (a slide), fives, sixes; they occupy intervals of the two chains.
5. Closure: a quad is a centrally symmetric 4-set, so an even run closes by dominoes; the tiling
   group is Z/4 ⊕ Z/2 (CL Theorem 2); run parities depend only on n mod 8 and three slides make
   them all even (CL Theorem 4); one window quad is forced when the type law demands it.
6. The recursion (doubling map Φ) is an explanation with conservation laws, not a proof
   (Agent X's final report: closes along some chains only with a two-sided reserve).

## Round 5 roster (owner's suggested allocation 25 / 20 / 15 / 15 / 15 / 10)
| Agent | Model | Task | Branch | State |
|---|---|---|---|---|
| G | Opus | 25%: complete proof of the PRIMARY for n ≥ 5398 (`g/PROOF.md` + `proof_check.py`); reconcile the v3.1 sweep record | exp/beauty-g | running |
| CL | Fable | 20%: F₂ / slide-graph formulation of the parity mechanism; general closure theorem with parity / geometric / arithmetic feasibility separated; finish sweeps | exp/beauty-cl | running |
| RV (new) | Opus | 15%: adversarial review of the slide design: re-implementation from the text alone, proof audit, counterexample search, thresholds at N ≥ 10796 | exp/beauty-rv | running |
| LN | Opus | 15%: dependency map construction → `solution_of_inventory`; Lean closure theorem (even runs → quads), Theorem 5, Lemma C3 | exp/beauty-ln | running |
| N (new) | Fable | 15%: discovery narrative from first principles (cold start, then the construction): five sentences, one page, narrative with arbitrary-step list, worked example, storyboard, concept inventory; verdict on B and C | exp/beauty-n | running |
| U | Fable | unifying structure (parallelogram lemma, ruler board, fold/slide; UNIFY.md pushed; finishing) | exp/beauty-u | running |
| SQ | Opus | DONE (84823af): square rule = largest odd p² ≤ n with R1 odd; Lemma SQ (PAPER, N₀ = 1540); hole pair iff n ≡ 1 (mod 8) | exp/beauty-sq | finished |
| X | Opus | DONE (422aaef), the 10% recursive share: engine, chains to N = 526296, obstructions X1–X5, conservation laws C1–C5; recursion kept as explanation | exp/beauty-x | finished |
| A–F, D2, H, R | Opus | earlier rounds; idle (H's storyboard and R's review roles are taken over by N and RV with fresh eyes) | | idle |

After G's PROOF.md: compression round (adjustment 3 §8, minimalists) on the complete proof,
using U's and N's findings; then the A–D decision report.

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

**07:12 UTC — independent review of the verified coins proof (N2, exp/beauty-n 72333a6).** Tally of
the proof *as verified*: 21 moves / 17 choices / 3 constants / 5 exceptions / 11 hidden = **36**
(Free Sixes 42; the designer's ≈ 28 counted the paper balance, which Lean does not yet use).
Recommendation: adopt coins over Free Sixes; stop broad exploration; continue the balance, the
example, a cold review, and one bounded look at Q4's table. Recorded in `ELEGANCE_SCORECARD.md`
(table, where complexity moved, decisions). Running: **LF** (Opus) — balance by rule ("notes and
change") as a second root theorem on exp/fc-lean; **EX** (Opus) — `example/COINS_GAP.md` on
exp/example-coins, then the verified example after LF. Next checkpoint S2 ≈ 12:00 UTC.

**07:15 UTC — EX's gap note** (`example/COINS_GAP.md`, exp/example-coins c8d4f99; TESTED, not LEAN).
The Lean pipeline at 9facc66 first outputs a valid solution at n = 11, but not as an instance of
the theorem (bank empty, hK and hg fail; the greedy ends at 0 by chance); all hypotheses of
`solution_of_crumbs_unsorted` hold from n = 83 with M = max|D| and from n = 278 with the proof's
M = 6N. Gap to the paper rules: one-sided crumbs, greedy + bank instead of signs + notes + change,
V-coin torque 16 instead of 0, the M bound. EX waits for LF's balance by rule.
**Agent Q** (Opus, exp/adj6-q4-rule, `q4/`): one bounded attempt (≈ 2.5 h) at a uniform rule for
the end game of DS's Q4 (columns of four) in place of its searched 32-row table, with the
free-column principle as lead; or the precise obstruction.

**07:35 UTC — agent Q: Q4's table has a rule** (exp/adj6-q4-rule 85ae493, `q4/RULE.md`; TESTED,
not LEAN; re-run by the orchestrator on [60, 4000]: last failure n = 120). Free tray 1 … 2^K
(K = 3, 4, 5, 6 by n mod 4, top root dropped for n ≡ 2, 3), crumb walk, one j-switch, one parity
swap, halving signs; the three and the six are unavoidable in that frame. Agent's count ≈ 31, no
table. Leading unverified candidate; its Lean verification (new frame) is NOT started — budget.
Recorded in the scorecard. Running: LF (balance by rule). Idle: EX (waits for LF), Q, N2, D.

**08:05 UTC — `power_products_coins_notes` is LEAN** (exp/fc-lean 87324ff; orchestrator's run of
`scripts/check_coinsn.sh --full`: ALL COINSN CHECKS PASSED, 115 theorems, standard axioms, no
greedy constant in the dependencies of `CoinsN.rule_solutions`; log
`data/audit_coinsn_87324ff.log`; LEAN_MAP §0d). The balance told (signs, notes, change) is the
balance verified; n = 11, 14, 37, 39, 181 are kernel-checked instances (`CoinsN/Small.lean`).
Next: EX — the displayed example tied to these definitions and the smallest instance (M4a);
then S2 and the M4 decision.

**08:10 UTC — recount of the rule-balanced version: 38** (22/19/3/5/11; N2, exp/beauty-n 592be75,
`PATH_COINS_RULE.md`); flat against the greedy version, 4 below Free Sixes. Running: EX (verified
example on `CoinsN/`, exp/example-coins), cold reviewer (reads only `PATH_COINS_RULE.md`; notes in
the session scratchpad, to be copied to `research/beautiful/review/`). Idle: LF, Q, N2, D.

**08:17 UTC — worked example for the chosen version is LEAN** (exp/example-coins a12a6ee,
`Example/CoinsRule.lean`; re-checked by the orchestrator; LEAN_MAP §4b). n = 11 is the smallest
order at which the rule's hypotheses hold (`Small.rule_min`), with the displayed equation
1^14·3^7·4^15·8^21·10^22·12^11 = 2^17·5^9·6^18·16^19·20^13; close-ups n = 14, 22, 37, 48.
n = 11 shows almost no mechanism; n = 48 is the first order showing all. Waiting: cold review.

**08:20 UTC — cold review done** (`review/cold_coins_rule/`): 22 moves graded D 10 / C 8 / F 4 /
N 0; builder from the text alone reproduces the Lean success set; list of text defects for the
manuscript. Running: Q round 2 (remove the three and the six of Q4 with a roomier tray; ≤ 75
min). Then S2 and the M4 decision.

**08:25 UTC — checkpoint S2 held; M4 decision recorded** (`SYNTHESIS_3.md`, scorecard). Chosen:
coins, crumbs, change balanced by rule (exp/fc-lean 87324ff, example exp/example-coins a12a6ee).
Exploration under adjustment 6 closed; Q4 with a tray (exp/adj6-q4-rule e7808d6, TESTED from
512) stays on record as the leading unverified candidate. **Now: production** — manuscript PDF,
storyboard, EXPLAINER_SCRIPT.md, MANIM_PLAN.md, derived from the verified proof.

**08:30 UTC — production started** (both Opus, own worktrees): **M** — manuscript, LaTeX + PDF,
exp/paper-coins, `research/beautiful/paper/` (with `check_paper.py`, a builder from the paper's
own statement); **E** — `EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`, `STORYBOARD.md`,
exp/explainer-coins. Both derive from exp/fc-lean 87324ff, exp/example-coins a12a6ee,
`n/PATH_COINS_RULE.md` and the cold review's defect list. On return: orchestrator checks the PDF,
re-runs `check_paper.py`, has the script's Lean references checked, then merges the documents
into master.

**08:47 UTC — explainer merged to master** (exp/explainer-coins 6cf0580): `EXPLAINER_SCRIPT.md`
(22 scenes, 27:44 by `explainer/timing.py`), `MANIM_PLAN.md`, `STORYBOARD.md`, `explainer/`
(data from the verified literals, cue sheet). Independent check done and its ten issues fixed
(`review/explainer_check/REVIEW.md`); orchestrator re-ran `make_data.py` (its assertions on
every quoted tile pass) and `timing.py`. Open: a timed human read-through (cannot be done by an
agent). Paper: referee report in `review/referee_paper/REPORT.md`; M is applying the fixes.

**08:52 UTC — paper merged to master** (exp/paper-coins 870595d): `paper/power_products.pdf`,
22 pages, with source and `check_paper.py`. Referee pass (no mathematical error in the main
line; 17 issues) applied; orchestrator rebuilt the PDF from source (clean), re-ran
`check_paper.py` (all pass), read the layout and tray sections. Author line is a placeholder for
the owner; no e-mail in the paper. `BEST_PROOF.md` and LEAN_MAP §4c updated.
**Deliverables of adjustment 5/6 now on master:** chosen verified proof (branches), example,
scorecard decision, paper, explainer script + Manim plan + storyboard. Open: timed human
read-through of the script; author name; (optional) merging `CoinsN/` into master's verified
library; Q4-with-tray Lean verification (not started).
