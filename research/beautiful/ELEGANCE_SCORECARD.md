# ELEGANCE SCORECARD (MISSION §3)

Tiers: S generative principle; A conceptually unified; B elegant construction; C beautiful
insight with technical machinery; D technical solution. Target: A, stretch S.
Weights: conceptual simplicity 25, natural motivation 20, uniformity 15, visual
interpretability 15, exceptional cases 10, independence from computation 10, generality 5.
Correctness is a separate prerequisite; keep elegance, confidence and formalization apart.

| Candidate | Tier | Weighted score | Correctness confidence | Formalization | Scored by |
|---|---|---|---|---|---|
| W1 (master) | D | not scored | LEAN, all n ≥ 3 | complete | – |
| Design L (binary, explicit; paper/ on exp/binary-final) | C | not scored yet (Agent H) | LEAN for n ≥ 4096; n ≤ 4095 by certificates | complete (n ≥ 4096) | – |
| Design L (same), Agent H's audit | C | 45/100 | as above | as above | H (round 1) |
| Frame + explicit tiling ("L-lite in the frame", O1) | open (target B/A) | – | frame PAPER; packing PAPER+TESTED; ladder PAPER sketch; tiling CONJECTURE (L-lite v1 TESTED n ∈ [1914, 4200]) | none | – |
| Frame + explicit Tiling v3 (g/TILING3.md; primary target since adjustment 2) | B now (H: ≈ 61 for the explicit tiling); A needs closure as a 3-line lemma, one forced move per special class, no fallback search | to be re-scored after M3 | families, packing, balance PAPER (N ≥ 6352); closure TESTED + sketch (OPEN obligation); Theorem G3 TESTED n ∈ [262, 3000] and partially above | Bank.lean (balance core) LEAN; frame theorem in progress (LN) | orchestrator (provisional) |
| Frame + recursive tiling (doubling, O2) | open (target A/S; H's estimate 75–80 if tears and the +2 step get fixed gadgets) | – | Φ, inventory, torque PAPER+TESTED; packing under doubling PAPER (A, B); arithmetic interface OPEN | Split.lean only | – |

Per-criterion scores are added when Agent H reviews a candidate (three explanations, storyboard,
and a challenge of any lemma that hides the difficulty).

Scoring rules added by the owner (adjustment 2 §7): a candidate is scored only together with its
acceptance test (five sentences, one page, worked example, gap list, storyboard, every exceptional
rule accounted for), and "a complicated proof must not receive a high elegance score merely
because its complexity has been hidden behind named lemmas": the score counts every case table,
every residue rule and every fallback as a visible cost.
Recursive candidate after review R and Agent X (2026-12-20): Tier B as a proof (≈ 66 as a target),
not closed (terminal runway D5, triple deficit 514 → 1028, no base window); kept as explanation.

## Adjustment 6 review (opened 2026-12-20 ≈ 04:50 UTC) — in progress

Baseline for measuring improvement (owner): the discovery path of Free Sixes has **23 moves,
16 choices, 5 constants, 9 exceptions, 12 pieces of hidden work** (three-slide: 23 / 18 / 7 / 10 /
12; N, `n/data/path_tally.md`, exp/beauty-n c26dc6c). Verified versions: three-slide
(exp/slide-lean 1d9d65b), Free Sixes (exp/free6-lean 2307610); verified example n = 39 for both
(exp/example-lean 8814d8d).

Every candidate is entered here with: concepts eliminated / introduced; exceptions eliminated /
introduced; independent choices; hidden bookkeeping; capacity inequalities (number, nature);
dependence on certificates; smallest faithful example; visual advantages; Lean status; where
complexity moved; tally (moves / choices / constants / exceptions / hidden).

| Candidate | Source | Status | Tally | Verdict |
|---|---|---|---|---|
| Free Sixes | LF, N | LEAN | 23 / 16 / 5 / 9 / 12 | baseline |
| Three-slide | G, CL, LA, LN, LC | LEAN | 23 / 18 / 7 / 10 / 12 | verified fallback |
| Single-slide (SS) | DS | TESTED (every n ∈ [2001, 12000], samples to 300000; fails below 870) | — | active candidate |
| Paired fives / pairs (owner's lead `PAIRED_FIVES.md`; B, exp/adj6-b-symmetry 2884b11, `b6/PAIRED_FIVES_EVAL.md`, `CANDIDATE_PAIRS.md`) | owner, B | **local lemma LEAN** (`b6/lean/PairedFives.lean`: both signed sums, both torques equal, the flip, the ten exponents distinct, for all d and x; orchestrator's check 06:00 UTC: no errors, standard axioms). Also LEAN: paired sixes (twelve consecutive odd numbers = a six and its mirror), constant torque of slide and fold triples, steelyard lemma. Global: TESTED on the Free Sixes layout (39..4200, no search): last failure 437 as Free Sixes, never a re-cut; with two "cut" rules (8 = 3 + 5, 6 = 3 + 3 on one column for odd F or H) last failure 525; identities alone (no balance stage) exact only for n ≡ 7, 8, 14 (mod 16) | B's own deltas, not N's count | **B: pursue.** Removes b + 4, the domino island, pairs of difference 4, the re-cut, the V-domino six; price: two cut rules, a new layout layer in Lean. Not class-free on its own: a lone set of ≤ 5 tiles by n mod 16 and dominoes Θ(N) apart keep greedy + bank. **Orchestrator: pursue in combination with the free column** (which removes exactly those parity leftovers); decision on adoption at S1; nothing adopted before end-to-end Lean. |
| Coin grid, pure (tiles in fours, + − − +) | orchestrator, K (`k6/INITIAL.md`) | TESTED every n ∈ [1442, 9000]; identities LEAN | ≈ 32 (K) | **killed as stand-alone**: balance and leftovers go, but a seam of residue rules (loose exponent, trims, bottom six, two head trades, alignment bit, 4²) comes in |
| **Coins, crumbs, change** (one slide, run fives, sixes, coins, crumbs on column 1, notes + change) | K + C (exp/adj6-k-coins fe4ce33, `k6/CANDIDATE_COINS.md`) | TESTED n = 11 and every n ∈ [181, 12000], samples to 196612 (orchestrator's re-run [3, 3000]: last failure 180); identities and examples n = 11, 14, 37, 39 LEAN (orchestrator's check) | ≈ 28 (K; N to recount): choices 12.3, constants 3, exceptions 4, hidden 9 | **LEAN, unconditional: `power_products_coins` at exp/fc-lean 9facc66 (orchestrator's full audit 06:55 UTC, `LEAN_MAP.md` §0c).** Strongest verified candidate. Class-free (only d). Price: room inequality I1 tight (N/127), scale not gone (notes + change; greedy in Lean), parity switch stays. |
| **Antipode** (Gauss pairs; difference = triple; loaded pairs = 5, 6) | A (exp/adj6-a-conserve 952fdab, `a6/CANDIDATE_ANTIPODE.md`) | TESTED every n ∈ [622, 20000], samples to 10^6; local identities LEAN (orchestrator's check) | 12 / 3 / 5 / ≈ 11 (A; N to recount) | most unified tile generation; keeps count gadgets by n mod 8, minimal triples + echo quads, greedy + bank. **Being combined with the free column and pair-cancel balance (A).** |
| **Free column** ("pair up; the odd one out goes to column 1") | C (exp/adj6-c-uniform 80935a4, `c6/CANDIDATE_FREE_COLUMN.md`) | construction CAND + TESTED (C: every n ∈ [150, 8000], 280 samples to 65540, no search; orchestrator's re-run [150, 1200]: 0 failures); frame theorem with offset, crumb piece, three examples (n = 38, 39, 53) and the necessity theorems LEAN as single files (orchestrator's check 05:45 UTC: no errors, standard axioms) | 21 / 15 / 3 / 5 / 11.5 (C's count by N's rules; N to recount) | strongest simplification so far: removes every n mod 8 case, bit h, window quad, hole pair, 1-triple, 1^(2^t), loose-exponent table, parity lemmas; complexity moved into the scale (crumbs' torque) and one offset frame theorem. Lean fork of Free6 needed before adoption. |

Checkpoints: S1 held 06:20 UTC (`SYNTHESIS_2.md`: continue — the tally fell 42 → ≈ 28 and the three ideas are not yet fully combined); S2 ≈ 12:00 UTC.

### Tally by mechanism (N, `n/TALLY_METHOD.md` §6–8, exp/beauty-n 4625d8e) — where the baseline's 42 items sit
count gadgets + loose z 12.5 (5 of 9 exceptions; square alone 5.25) · rigid tiles 8.17 (all choices) ·
balance 6.5 · leftover management 6.33 · room + small n 5 (all hidden) · frame 3.5. The nine
exceptions equal the nine global conditionals of the Lean layout. N's M4 recommendation between
the two verified versions: Free Sixes by a modest margin (it drops the window of eight, its second
form and the rule for bit t; hidden work and small n unchanged). No cold review was run yet.

### Necessity results (C, LEAN single files `c6/lean/C6Rigid.lean`, `C6Gadgets.lean`)
`bases_in_frame_of_columnBalanced`: if every odd column cancels on its own, every base is a frame
base (column boundaries cannot be adjusted). `not_columnBalanced_of_mod4_eq_one`,
`exists_base_off_frame`: for n ≡ 1 (mod 4) every solution has a base outside the frame, so an
identity across columns (such as the square) is unavoidable in that class.

### After S1 (≈ 07:00 UTC)
* **Coins, crumbs, change is verified end to end** (`power_products_coins`, exp/fc-lean 9facc66):
  now the strongest verified construction; Free Sixes and three-slide remain verified baselines.
* **Antipode + free column** (A2, exp/adj6-a-conserve 750a650): class-free, TESTED every
  n ∈ [109, 12000] and samples to 10^6, smallest n = 21; but two triple families (the diagonal
  gives ≤ N/16 triples, the columns need N/15), two change steps (LEAN `diag_orders`: the only
  constant torques of a diagonal triple are ±C, so a re-order step is needed between notes and
  coins) and one more parity exception; author's tally ≈ 35 against ≈ 28. **Not simpler than
  the three strips: not pursued further.** Its picture (Gauss's pairing) stays a possible
  narrative device.
* **Fine weight on the coins design** (C2, exp/adj6-c-uniform 99492d0; frame theorem
  `solution_of_crumbs_fine` LEAN as a single file): removes the parity switch and the bank's
  three coin orders (tally ≈ 28 → ≈ 26.5, exceptions 4 → 3), but the rules then start at 484
  instead of 181 and the smallest example is n = 64 instead of 11. **Deferred**: the small
  example matters more for the explanation than one exception; reconsider if a placement of the
  fine weight is found that keeps small n.
* **Room** (D): every inequality of the coins design proved for n ≥ 1024 with the existing count
  bounds; realistic n₀ 2048–3072; kept at 4096 (lowering is numerical, not conceptual).
* Pending for the M4 decision: N's independent tally and discovery path for the verified coins
  proof; the worked example from the Lean definitions (M4a recheck); DS's Q4 candidate and
  verdict (exp/beauty-ds 984facb) to be read.

### Independent tally and M4 review of the verified coins proof (N2, exp/beauty-n 72333a6; ≈ 07:10 UTC)
Files: `n/PATH_COINS.md` (discovery path, move by move, following the Lean), `n/ADJ6_TALLY.md`
(all candidates by the rules of `n/TALLY_METHOD.md`), `n/M4_REVIEW_COINS.md`. One reviewer's
judgement; no cold review of the coins path has been run yet.

| candidate | Lean status | moves / choices / constants / exceptions / hidden | total | rules work from |
|---|---|---|---|---|
| Free Sixes (baseline) | verified end to end | 23 / 16 / 5 / 9 / 12 | **42** | 438 |
| **Coins, crumbs, change, as verified** | **verified end to end** | 21 / 17 / 3 / 5 / 11 | **36** (designer's own count ≈ 28) | Lean layout: all hypotheses from 463; paper rules from 181 (and n = 11) |
| C: free column on the Free Sixes generators | frame LEAN, layout TESTED | ≈ 21 / 18 / 3 / 6 / 11 | ≈ 38 | 150 |
| A: Antipode + free column | identities LEAN | ≈ 21 / 18 / 4 / 6 / 12 | ≈ 40 | 109 |
| C2: fine weight on coins | frame LEAN (single file) | ≈ 21 / 17 / 3 / 4 / 11 | ≈ 35 | 484 |
| B: pairs (greedy kept / ruler) | identities LEAN | ≈ 23 / 15 / 5–6 / 10 / 13 | ≈ 43–44 | 526 / 603 |
| DS: single slide (+ even orders B1) | identities LEAN | 23 / 14 / 6 / 8 / 12 | 40 | 490 |
| DS: Q4, columns of four | identities, 2 solutions LEAN | ≈ 10 / 6 / 4 / 6 / 7 **+ a searched table of 32 rows** | ≈ 23 + table (strictly ≥ 54) | 155 |

* **Why 36 and not 28.** The designer counted the paper balance (families cancel by signs, the
  remainder is paid in notes and change). The Lean proof at 9facc66 balances with the baseline's
  sorted greedy and bank, with the crumbs as a one-sided offset: its hidden inequalities
  (45N ≤ TΔ, Δ + 20 ≤ 10K, |D| ≤ 6N) and choices are counted. Real gains: exceptions 9 → 5,
  constants 5 → 3; choices do not drop (16 → 17); the balance group grew (6.5 → 9).
* **Where complexity moved (one line each).** Coins: from count gadgets and leftover parities
  into the tray (removed) and the tray's torque into the balance (added), one slide paid by a
  tight I1 (slack N/127). C: the same tray, re-cut and two families stay. A: from placement in
  the odd ladder into a coarse change. C2: from the switch into a fine weight, paid in small n.
  B: from the pair supply into cut columns and a lone set by n mod 16. SS: from the second
  family into a trade column and a radius rule. Q4: from the layout into a searched end-game
  table.
* **What a viewer still has to be told (grade F):** the square (p²)^σ = p^(2σ) (necessary — C's
  theorem — but its form is told); shape and place of the fives; shape and place of the sixes;
  the balance as verified; crumbs "largest on the cell 1".
* **DS's verdict (`ds/VERDICT.md`), read by N2:** inside the column frame of Free Sixes a
  substantially simpler proof is not expected (≈ 80 %); fold and slide are not redundant; SS
  relocates; B1 (even orders) removes the parity switch on Free Sixes but does not transfer to
  the free column (the crumbs' parity is not controlled by tile orders); Q4 changes the frame
  (every column four cells, one tile = four consecutive exponents, no position inequality) at
  the price of a second prime and an end-game table of 32 identities by n mod 32 found by
  search, with no generating rule.
* **Reviewer's recommendation.** Adopt coins, crumbs, change as the chosen verified version in
  place of Free Sixes, on two conditions: (1) the full audit on a certificate build — **done**
  (orchestrator, `check_coins.sh --full --closed`, LEAN_MAP §0c); (2) a kernel-checked worked
  example produced from the Lean definitions — **open** (n = 11 and n = 39 of the paper rules
  are not instances of the pipeline at 9facc66). Stop broad exploration: every candidate after
  coins relocates (A, B, SS), trades an exception for small n and the example (C2), or rests on
  a searched table (Q4). Continue only: the balance (make the verified balance the one that is
  told), the example, a cold review of `PATH_COINS.md`, and — the one question that could still
  change the architecture — a rule generating Q4's table.

### Orchestrator's decisions after the review (≈ 07:15 UTC; M4 decision provisional until S2)
1. **Provisional choice: coins, crumbs, change** (verified, exp/fc-lean 9facc66). Free Sixes,
   three-slide, Design L and master's proof stay verified and untouched.
2. **Balance by rule in Lean** (LF, running): "notes and change" as a second root theorem beside
   the audited one, so that the told balance is the verified balance and small n (n = 11)
   become instances. Until it passes the orchestrator's audit, the verified balance is greedy +
   bank and nothing else may be told as proved.
3. **Worked example** (EX): gap note now; the example itself after 2.
4. **Q4's table**: one bounded attempt at a generating rule (or a reason why none exists).
5. Broad exploration (A, B, SS, pairs + free column, lower thresholds) is **stopped**: the
   criterion of adjustment 6 §5 is met for these lines — they relocate.
6. Production (manuscript, storyboard, script) stays deferred until S2 closes the review.

### Q4 with a free tray: the end-game table is replaced by a rule (agent Q, exp/adj6-q4-rule 85ae493; ≈ 07:30 UTC) — TESTED, not LEAN
The bounded question of decision 4 has a positive answer. File `q4/RULE.md`, builder
`q4/q4rule.py` (no search, no lookup, exact check). **Orchestrator's re-run:** n = 71 exact
(big integers); every n ∈ [60, 4000]: 3904 pass, 37 fail, last failure n = 120 — as reported.
Agent's range: every n ∈ [121, 12000], 12001…200000 step 997, samples at 10^5 and 10^6.

Rule (main line of DS's Q4 unchanged: every column four cells c, 2c, 4c, 8c or c, 2c, 3c, 4c;
one tile, the window of four consecutive members of a run; "every column is wrong by 2^8";
B-columns cancel + − − +): (1) column 1 is a tray 1, 2, …, 2^K needing no zero sum; for
n ≡ 2, 3 (mod 4) the top root is not a column; the count forces K = 3, 4, 5, 6; (2) walk each
run from the bottom, take a window when the next four form one, else the lowest is a crumb;
crumbs go to the tray; (3) j = 0 extra B-columns, j = 2 if the crumbs do not fill the tray
exactly; (4) crumbs ascending on the tray, a parity swap at the top, signs halving the levels
(3 = 1 + 2, 1 + 4 = 2 + 3, 2 + 5 = 3 + 4, 2 + 3 + 5 = 4 + 6); (5) the tray's charge |T| ≤ N is
paid by the general balance and two coins.

* **Eliminated:** the 32-row table, end quads, the twisted window, the four column-1
  identities. **Retained:** the three and the six (proved unavoidable in this frame in 10 of 32
  classes), second prime, greedy, two coins. **Introduced:** drop the top root for n ≡ 2, 3;
  the j-switch; the parity swap; the halving signs. **Relocated:** into two unproved facts —
  "the crumbs fill the tray exactly for j = 0 or j = 2" (periodic mod 32, checked, **not a
  reason**) and one capacity inequality (margin ≥ 0.15N tested).
* **Count** (agent's own, strict; not independently recounted): 8 moves / 9 choices /
  3 constants / 5 exceptions / 6 hidden ≈ **31, no table** (DS's version ≈ 23 + table, strictly
  ≥ 54; coins as verified 36). By the experience with the coins count (28 claimed, 36 counted)
  an independent count would probably land in the mid-thirties.
* **Smallest example:** n = 65 (rules work for every n ≥ 121); written example n = 71.
* **Assessment (orchestrator).** The picture is the strongest of all candidates: a rectangle of
  equal columns, one tile, no position inequality at all (nine room inequalities → one capacity
  inequality). The end game is no longer a table but still rests on a 32-class counting fact,
  a second prime and three B-gadgets; the smallest example is larger (65 against 11 for the
  coins rules). It is the **leading unverified candidate**. Under adjustments 4 and 6 it cannot
  replace anything until verified end to end, and that needs a new frame in Lean (partition of
  the layout through the 32 classes, the crumb count, capacity, B-groups; the window identities
  exist as single files) — estimated well beyond the remaining budget of this session.
  **Decision:** do not start its Lean verification now; finish the coins chain (balance by
  rule, example), close the review at S2, and record Q4 with a tray as the first direction to
  take up if the owner reopens the search (what it needs is listed in `q4/RULE.md` §"What a
  Lean verification would need").

### The told balance is now the verified balance (≈ 08:05 UTC)
`power_products_coins_notes` (exp/fc-lean 87324ff) passed the orchestrator's full audit
(`check_coinsn.sh --full`; LEAN_MAP §0d). Every side is given by the rule — fixed signs per
family (foursome), crumbs alternating on column 1, a parity switch, notes, change — and the
audit checks that no greedy constant is among the dependencies. Balance obligations: 2 instead
of 5; `CoinsN/Balance.lean` 180 lines against 279; the three unexplained inequalities of the
greedy version (45N ≤ TΔ, Δ + 20 ≤ 10K, |D| ≤ 6N) are replaced by one remainder bound
|R| ≤ Δ + 39N + 14 < (T − 1)Δ. n = 11, 14, 37, 39, 181 are kernel-checked instances of the same
theorem `solution_of_rule` — the reviewer's second condition is met in substance (the display
still has to be tied to the definitions: EX). The reviewer estimated this step as "about
neutral in count, but every sentence of the explainer's balance becomes a theorem"; an
independent recount of this version has not been made (the designer's ≈ 28 was for this
balance; the reviewer's 36 for the greedy one — the truth for this version lies between).
**Provisional choice updated: coins, crumbs, change balanced by rule (§0d).**

### Independent recount of the rule-balanced version (N2, exp/beauty-n 592be75; ≈ 08:07 UTC)
`n/PATH_COINS_RULE.md` (path following `CoinsN/` exactly) and `n/ADJ6_TALLY.md` §2.4.
**22 moves / 19 choices / 3 constants / 5 exceptions / 11 hidden = 38** — the count does not
drop: 36 → 38 (or 38 → 38 if the greedy's untagged tie-breaks are charged). New choices: the
sign patterns, which notes change side; the alternating crumb sides replace the one-sided
offset; the change table replaces the coin values. Gained, outside the count: story and proof
are one argument; the sorted greedy and five tile bounds are gone; two missing links closed
(notes and change; the small examples are instances). **So against Free Sixes (42) the honest
gain of the chosen version is 4–6 items, concentrated in exceptions (9 → 5) and constants
(5 → 3); the designer's 28 is not supported.** Still grade F for a viewer: the square pair
and its window; the shapes and places of fives and sixes; why the remainder is small enough
for the notes (Δ + 39N + 14 against T·Δ ≥ 45N) and the crumb conventions.
A cold review of `PATH_COINS_RULE.md` (a fresh reader, with an implementation test from the
text alone) is running.

### Cold review of the rule-balanced coins proof (≈ 08:11 UTC; `review/cold_coins_rule/`)
A fresh reader, given only `n/PATH_COINS_RULE.md`, graded the 22 moves **D 10 / C 8 / F 4 /
N 0** (no move "from nowhere") and wrote a builder from the text alone that reproduces the
Lean layout's success set exactly (n = 11; every n ≥ 181; 129 of 178 below; re-run by the
orchestrator). Least motivated: the sixes, the fives' shape and place, the change table and
parity switch. "Moves 2–10 are one idea; it becomes a list at Moves 11–14 and at Move 20."
Twelve defects of the text are listed for the manuscript (`review/cold_coins_rule/README.md`).
Limits: one reviewer, an agent, not the staged four-hour protocol.

### M4 DECISION (checkpoint S2, ≈ 08:25 UTC) — see `SYNTHESIS_3.md`
* **Chosen verified version:** coins, crumbs, change balanced by rule —
  `power_products_coins_notes`, exp/fc-lean 87324ff; example exp/example-coins a12a6ee.
* **Alternatives kept verified:** master's proof, Design L, three-slide, Free Sixes, coins with
  greedy balance. **Unverified alternative on record:** columns of four with a tray (Q round 2,
  exp/adj6-q4-rule e7808d6: three and six removed at the price of a d-switch, holes, a one-skip
  walk and a sign exception; works from 512, smallest example 59; orchestrator's re-run
  [100, 3000]: last failure 511; author's count ≈ 27).
* **Reviewer findings:** tally 38 against 42; cold review N 0, text sufficient to rebuild.
* **Reason to stop exploring:** every line after the free column relocated complexity (A, B, SS,
  fine weight, and Q4's end game three times). **Reason not to claim more:** fives, sixes, the
  square and the change table are still a list; Tier-A "one principle" was not reached.
* **Next:** production from the verified proof.
