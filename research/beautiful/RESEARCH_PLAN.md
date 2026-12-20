# RESEARCH PLAN (orchestrator; MISSION §4, §14)

## Current priorities

Follow [strategic adjustment 5](MISSION_ADJUSTMENT_5.md) before earlier schedules.
Finish Free Sixes in Lean, then run the M4 elegance review against three-slide.
Continue until further changes yield diminishing returns for a viewer learning
the proof. Record the decision before M4a (verified example), M5 (narrative
and storyboard) and M5a (recording script and animation plan). Defer counting
distinct solutions until the owner reopens that question.

**Next M4 checkpoint.** After DS reports its independent findings, review
[paired fives](PAIRED_FIVES.md) before selecting the proof. Record whether
the exchange simplifies the whole construction in `ELEGANCE_SCORECARD.md`.
This is an open lead awaiting Lean verification.

## Phases
1. Exploration (started 2026-12-19 ~22:55 UTC): eight independent agents, first round, no
   cross-talk except Agent F's FOUNDATIONS.md (verified statements of the doubling facts).
2. Synthesis: the orchestrator reads every SUMMARY.md, writes the cross-agent picture into
   DISCOVERIES / CONJECTURES / OBSTRUCTIONS, looks for the unifying abstraction, and resumes
   agents with each other's established results. Combinations to try (MISSION §14): tile
   rearrangements + translation invariance; inventories + recursive feasibility; automatic
   balance + boundary corrections; finite-state induction + local repairs; alternative
   representations + obstructions.
3. Generalization: turn observations into precise statements with weakest hypotheses and
   complete proofs (all residues, all boundaries).
4. Adversarial review: independent reviewers attack each candidate (checklist of MISSION §14,
   Phase 4); Agent H's three explanations and scorecard.
5. Formalization: reusable lemmas early (Split.lean exists); end-to-end Lean against the
   immutable spec only once a construction is stable.

## Portfolio (allocation per MISSION §4; adjusted as evidence develops)
| Agent | Direction (MISSION §) | Branch | Log |
|---|---|---|---|
| A | Local tile rearrangements (§6) | exp/beauty-a | research/beautiful/a/LOG.md |
| B | Global tile inventory (§7) | exp/beauty-b | research/beautiful/b/LOG.md |
| C | Automatic power-of-two balance (§8) | exp/beauty-c | research/beautiful/c/LOG.md |
| D | Strong induction, finite states (§9) | exp/beauty-d | research/beautiful/d/LOG.md |
| E | Alternative representations (§10) | exp/beauty-e | research/beautiful/e/LOG.md |
| F | Structural impossibility (§11) | exp/beauty-f | research/beautiful/f/LOG.md |
| G | Simplification of Design L (§12) | exp/beauty-g | research/beautiful/g/LOG.md |
| H | Exposition and independent review (§13, cut off) | exp/beauty-h | research/beautiful/h/LOG.md |

Each agent keeps `research/beautiful/<x>/SUMMARY.md` (continuously updated findings).


Round protocol: each agent works until it has a substantial first-round result, updates its
SUMMARY.md, pushes, and reports; the orchestrator then synthesizes and resumes it with new input
(agents can be resumed with their context intact while this session lives; after a session loss,
relaunch from the branch: LOG.md + SUMMARY.md are the handoff).

## Working hypothesis (to be attacked, not assumed)
The four properties of MISSION §5 are one recursive structure: a solution is a packing of
translation-invariant zero-sum tiles into binary columns; the split x ↦ 2x ± d(x) doubles the
tile inventory exactly; the column demands double up to digit corrections; a reserve of
flexible columns absorbs the corrections; opposite orientations of siblings make the 2-adic
balance cheap; residues and N → 2N + 2 are states of a small automaton.


## Round 2 (2026-12-20; owner's MISSION_ADJUSTMENT_1.md; reasoning in SYNTHESIS_1 §7)
Allocation: 35% recursion (D, X), 35% L-lite and simplification (G, F), 15% alternatives (E),
10% obstructions and review (F, H), 5% synthesis (orchestrator, H). Open problems O1–O6 and the
roster are in SYNTHESIS_1 §6 and STATUS.md. Working hypothesis replaced by the frame
(SYNTHESIS_1 §1): tiles / clock / ladder; L-lite and the recursion both supply the tiling.
Order of value: O1 gives the first complete simplified proof (baseline); O2 gives the
explanation and is the Tier A/S target; neither is dropped when the other succeeds.


## Round 4 (2026-12-20; owner's MISSION_ADJUSTMENT_2.md)
Primary target: Tiling v3 (explicit tiling in the frame). Milestones M1–M6 (STATUS.md).
Allocation (owner's suggestion, adopted): 35% v3 closure and square selection (G, SQ, CL);
25% geometric explanation and structural generalization (CL's general theorem, U);
20% recursive invariants (X: the six resource questions, conservation laws; then results kept
as explanation if the recursion needs more machinery than the explicit proof);
10% adversarial review (R, F after M2); 10% Lean of stable components (LN: frame theorem).
Orchestrator's working hypothesis for M2 (to be attacked): closure is a parity design problem —
make every free run even by one-step boundary shifts; then closure is "dominoes + one nested
pair"; the residue obstruction is the class invariant mod 4 (STATUS.md). The square should be a
hole absorbed by one local quad, with a canonical choice explained by where odd squares are
(spacing ≤ 4√N + 4, always ≡ 1 mod 8).
Acceptance test for every serious candidate (adjustment 2 §7): five-sentence explanation,
one-page sketch, small worked example, complete proof or explicit gap list, storyboard,
accounting of every exceptional rule; plus: which definitions a viewer would invent, which steps
feel arbitrary, which constants have structural explanations, reconstructible from few diagrams,
what is remembered a month later. No score may hide complexity behind named lemmas.


## Round 5 (2026-12-20; owner's MISSION_ADJUSTMENT_3.md: convergence, unification, compression)
No new broad exploration. Selection made on evidence (COMPARISON.md): primary = CL's slide
design, fallback = G's v3.1. Allocation: 25% complete proof of the primary at the conservative
threshold n ≥ 5398 (G); 20% parity as linear algebra over F₂ / slide graph / general closure
theorem with the three questions separated (CL); 15% independent review and counterexample
search, including a re-implementation from the text alone (RV); 15% Lean: dependency map to
`solution_of_inventory`, generic closure theorem, Lemma C3 (LN); 15% discovery narrative and
minimalist interrogation (N; U's unification feeds it); 10% recursion — delivered by X's final
report, no further work. Computational claims are recorded in the form of adjustment 3 §6
(COMPARISON.md §4). End of round: the decision report A–D, each answered separately, and for
every "no" the smallest precise statement that blocks it.
Orchestrator's position on the owner's F₂/graph hypothesis (to be confirmed or refuted by CL):
it fits — slides (h) and (t) are edges R1–R3 and R2–R3, the component {R1, R2, R3} has the
conserved defect ε (the square), R4 and W are joined to a sink by the loose exponent; but the
second-level invariant (number of O-dominoes mod 2, group Z/4 ⊕ Z/2) is not F₂-linear in the
run parities and needs the window quad.


## Lean-first re-plan (2026-12-20; owner's MISSION_ADJUSTMENT_4.md)
Methodology: paper proofs = candidate arguments; computations = discovery tools; acceptance =
Lean kernel. Claim ↔ theorem map: LEAN_MAP.md. Milestones, re-ordered:
* M1 explain the v3 failures — done (candidate explanations; the invariants `typeLaw`,
  `quad_odd_even` are LEAN).
* M2 closure lemma — generic part LEAN (`closure_runs`); the parity statement (CL Theorem 4)
  is a CANDIDATE until `Slide/Parity.lean` is kernel-checked.
* M3 complete candidate proof = the Lean blueprint (`g/PROOF.md`, integer-form statements with
  proposed Lean names), reviewed adversarially (RV).
* **M6 end-to-end Lean verification of the slide design against the original specification
  (`power_products_slide : PowerProductConjecture`) — now BEFORE M5.**
* M4 compression — each simplification must be re-verified in Lean before it replaces anything.
* **M4a — Find the smallest faithful worked example for the video.** After M6, use the
  verified construction selected for the explainer. See the acceptance criteria below.
* M5 manuscript, explainer and storyboard — derived from the verified Lean proof, after M6.
  (Preliminary narrative/storyboard work continues only as a discovery aid: agent N.)
* **M5a — Production-ready explainer script.** Assign to Agent N or the narrative lead
  after M6 and M4a, using the final M5 storyboard. See the deliverables below.

Allocation from now (replaces the percentages of round 5): about 60% Lean (LA architect: layout,
specs, glue, coverage; LC counting; LN generic lemmas; CL parity in Lean; further Lean agents for
positions, packing counts and balance as soon as LA's specs exist), 15% blueprint (G), 15%
adversarial review (RV — errors found before formalization are cheap), 10% narrative as a
discovery aid (N). Recursion and broad exploration: stopped.
Threshold for the Lean theorem: n₀ = 4096 (compiled certificates reach 4099), unless a position
inequality needs more.

### M4a — A small example viewers can follow

Start with the n = 39 candidate in Agent N's `n/EXAMPLE.md` on `exp/beauty-n`.
Try smaller n down to 3, aiming for n ≤ 20 if feasible. Record the range, parameter
choices and why smaller cases fail. Call it the smallest found unless minimality is proved
for the stated rules. Keep the general theorem's threshold separate from this search.

- Use the same Lean definitions for the layout, tile construction, placement and balancing
  as the verified proof. If a parameter change helps, document it and verify that instance
  in Lean. Label it as a variant. Keep hand-picked tiles for introductory illustrations.
- Prove that the exact displayed pairs and sides arise from those rules, use every number
  once and give equal products. A generic existence theorem or an unrelated small-case
  certificate cannot establish that link. Record the theorem, commit, replay command and
  axiom audit in `LEAN_MAP.md`.
- Give the animator a step-by-step trace from columns through tile formation, boundary
  shifts and final balance. Mark any steps that are inactive in this example. Use a
  separate verified close-up for an essential missing step if needed.
- Recheck the example if M4 changes the construction. Use the verified trace for M5.

### M5a — Production-ready explainer script

Write a complete, word-for-word narration in `research/beautiful/EXPLAINER_SCRIPT.md`.
Target 20–30 minutes, including pauses for the viewer to think. Use conversational English
for a curious viewer who knows exponents and prime factorization. Introduce each idea
through a question the viewer has a reason to ask.

For example, show all the numbers from 1 to 24 before asking “Where did 7 go?” Compare
7, 14 with 5, 10, 20. Let the viewer discover why cancelling the sevens within their
own column would require repeating an exponent, while 9 + 14 = 23 cancels the fives.
Show 7 moving to the exponent pool. Explain that this is a choice of construction.
Use this as a model for the pacing throughout. Label introductory illustrations clearly
and return to the Lean-verified M4a example for the full construction.

- Give every scene an ID, time range and guiding question. Pair each spoken line with
  its on-screen action, equation or deliberate pause. Keep stage directions and proof
  references separate from the words to record.
- Show what changes and what stays fixed as tiles move. Distinguish what the example
  demonstrates from what the general proof guarantees. Explain how the finite cases
  and general construction together cover every n ≥ 3.
- Map each substantive mathematical claim to a Lean declaration, source path and
  verified commit in scene notes keyed to `LEAN_MAP.md`. Flag any missing support
  before approving the script. Check displayed numbers against the verified trace.
- Write `research/beautiful/MANIM_PLAN.md` using the same scene IDs. Specify reusable
  objects, input data, start and end states, transformations, camera framing and cue
  timings so an animator can implement each scene.
- Before sign-off, time a read-through with the planned pauses, record the runtime,
  and have an independent reviewer check narration, visuals and Lean references
  against the same verified version of the proof.

## Orchestrator's alignment with strategic adjustment 5 (2026-12-20 04:15 UTC)

State when the adjustment arrived: M6 done for the three-slide baseline (`power_products_slide`,
exp/slide-lean 1d9d65b) and Free Sixes verified (`power_products_free6`, exp/free6-lean 2307610);
both audited by the orchestrator, records in LEAN_MAP.md §0.

Order of work from here (adjustment 5 wins where earlier schedules differ):
1. **M4 — elegance review before production.** (a) N (Fable, resumed): discovery paths of both
   verified versions derived from the Lean definitions, same worked example, tags CHOICE /
   CONSTANT / EXCEPTION / HIDDEN, tally and recommendation, reviewer packet. (b) Fresh cold
   reviewers (one per version) reconstruct the moves from the puzzle with the packet. (c) DS
   (Fable): is a deeper, simpler, more intuitive construction realistically discoverable — leads:
   free fives / one triple family, a uniform rule for the count exceptions, avoiding the window
   quad, balance by symmetry, lowering the threshold 4096 (small cases are hidden work).
   (d) Orchestrator: hidden-work count, decision in ELEGANCE_SCORECARD.md (chosen verified
   version, alternatives, reviewer findings, reasons to continue or stop). A further
   simplification is pursued when it removes a concept, motivates a hard step or helps the
   picture; each replacement is verified in Lean before adoption; stop when proposals only
   relocate complexity.
2. **M4a — smallest faithful Lean-verified worked example.** EX (Opus, exp/example-lean): search
   table (exact rules: n = 39 found by N; variants toward n ≤ 20), Lean chain rules → tiles →
   placement → pairs → equal products for the displayed example, animator's trace, close-ups for
   inactive steps. Rechecked if M4 changes the construction.
3. **Clean-up of the chosen version** into a standalone Lean library (Free6 currently imports the
   reusable half of Slide and carries six names of the six block) — after the M4 decision.
4. **M5** manuscript and storyboard, **M5a** `EXPLAINER_SCRIPT.md` + `MANIM_PLAN.md`, derived from
   the chosen verified version and the verified example; independent read-through and Lean
   reference check before sign-off.
Deferred by the owner: counting distinct solutions (Friedman's second question).

## Orchestrator's plan under strategic adjustment 6 (2026-12-20 ≈ 04:50 UTC)

Order: (1) independent exploration by A, B, C, DS, D (+ K on the orchestrator's coin-grid lead),
first reports by ≈ 08:30 UTC; (2) synthesis checkpoint S1 ≈ 09:00 UTC: compare every candidate with
Free Sixes by the list of adjustment 6 §3 and N's tally, try the four combinations of §2, decide
which candidate(s) get a global exact-check sweep and then Lean; (3) Lean end-to-end for a
candidate only after its global inventory and coverage are validated; reuse the frame
(`LN/`) and the audit scripts; (4) checkpoint S2 ≈ 15:00 UTC: continue or stop (stop when the
approaches relocate complexity without reducing it); (5) only then M4 decision in
`ELEGANCE_SCORECARD.md`, M4a recheck for the chosen version, clean standalone Lean library,
M5, M5a. The verified proofs and the verified n = 39 example stay as they are.
