# CONCEPTS.md — what the viewer must understand, and the verdict (Agent N)

**PRELIMINARY — a discovery aid, to be re-derived from the verified Lean proof.**

## 1. Inventory of concepts, in order of appearance

Each in one line. "Core" = needed to reconstruct the proof a month later; "detail" = needed to
follow the film once. Status: LEAN = the corresponding statement is kernel-checked today
(`LEAN_MAP.md`); CAND = candidate argument.

| # | concept | one line | kind | status |
|---|---|---|---|---|
| 1 | one scale per prime | two products are equal iff every prime occurs equally often on both sides | core | definitional |
| 2 | column, level | numbers with the same odd part m: m, 2m, 4m, …; the level is the power of 2 | core | LEAN `columns_perm` |
| 3 | zero-sum column | signed exponents of a column adding to 0 cancel all its odd primes | core | LEAN `solution_of_columns` |
| 4 | forced roles, half and half | columns of height ≥ 3 are the bases, everything else the exponents: n of each, give or take one | core | LEAN `card_bases_mod4` |
| 5 | the two tracks | exponents = odd numbers above n/2 (step 2) and numbers ≡ 2 mod 4 above n (step 4), the latter being doubles of the lowest third of the former | core | LEAN `mem_frameExps` |
| 6 | torque | the power of 2 left over is Σ level × signed exponent | core | LEAN `solution_of_tiling` |
| 7 | tile | a zero-sum group on consecutive cells; its torque does not depend on its place; turning it over flips the sign | core | LEAN `wsum_shift` |
| 8 | cut / stack / balance | three jobs that do not interact | core | LEAN `solution_of_inventory` |
| 9 | head tile by height mod 4 | quads fill four cells; the remainder 3, 1, 2 asks for a triple, a five, a six | detail | LEAN `packing` |
| 10 | domino and quad | a pair with a length; two dominoes of equal length are a zero-sum quad, movable anywhere | core | LEAN `pairUp_spec` |
| 11 | coin | four consecutive odd numbers: torque 0, ±6, ±8, ±10 by the order | core | LEAN `apOrders_D` |
| 12 | triple = even number 2r + two odd ones | r is their midpoint (slide) or half their distance (fold) | core | CAND |
| 13 | runs of triples | shifting all three members keeps the identity; a family is three intervals | detail | CAND |
| 14 | two motions, S in thirds | each motion reaches half of the even exponents, the demand is two thirds: both are needed | core | CAND (Lemma C3, layout) |
| 15 | five, six | a triple pushed by 4 plus a long domino; a long domino against two short ones | detail | CAND (blocks planned) |
| 16 | gaps and their parity | an even gap is cut into dominoes; an odd gap leaves a single | core | LEAN `closure_runs` |
| 17 | sliding a boundary | moving one triple from the slide to the fold changes the parity of two neighbouring gaps | core | CAND (CL Thm 4) |
| 18 | the leftover | the exponent that cannot be tiled is the top of the odd gap and sits on the base 1 | detail | LEAN `Piece.loose_valid` (the gadget); CAND (which element) |
| 19 | window quad | a long domino and the short pair with the same midpoint; used when the short dominoes are odd in number | detail | LEAN `windowQuad_ssum`, `typeLaw` |
| 20 | the square as a base | (p²)^e = p^(2e) when one base is missing; a missing tooth whose neighbours are a long domino | detail | LEAN `Piece.square_valid`; CAND (position) |
| 21 | 1 as an exponent | when there is one base too many: 1 + (N−2) = N−1, or the top power of two as the exponent of 1 | detail | CAND |
| 22 | parity switch | one fold triple in another order changes the parity of the total torque | detail | CAND |
| 23 | greedy scale | turn tiles over one by one against the running total: it stays within one tile of zero | core | LEAN `greedy` |
| 24 | the purse | the coins pay any even remainder up to 10 per coin | core | LEAN `bank`, `balance_blocks` |
| 25 | room | the blocks fit because gaps grow like N/40 and count errors like log N; small n by machine | detail | CAND; small n LEAN |

**Count: 25 concepts, 15 core + 10 detail.** In the selected form (six block, three slides,
table by n mod 8) add two details: "the six as an 8-window with two forms" and "a second slider
for the six block": 27. Compressed to what one remembers a month later, **eight ideas**:
columns · half-and-half · torque/tile · free quad (domino, coin) · rigid triple (fold + slide) ·
even gaps by sliding a boundary · three gadgets for the count · scale and purse.

Concepts the viewer does **not** need (all present in the program's documents): the packing
clock and staircase, the tiling group Z/4 ⊕ Z/2, the F₂ slide graph, the doubling map Φ, the
parallelogram/polar form, the hexadecimal digit rule, the names A/C-run, R1–R4, W, ε, ι, θ, h, t.

## 2. Verdict against the owner's four questions (adjustment 3, §11)

These are separate achievements; my task concerns (B) and (C). For (A) and (D) I report only
what I can see from my own re-implementation.

**(A) A complete improved mathematical proof — not established.** By the owner's rule a paper
argument is a candidate until Lean accepts it. What I can add: my independent re-implementation
from the text of CLOSURE.md §4.1 (no search, every obligation asserted) gives an exact solution
for **every n in [438, 8000]**; in [262, 437] it fails for 14 values, all n ≡ 1 (mod 4), all
"the square falls into a used block" — the count and kind CL reports for the same square rule;
I found no discrepancy between the text and the behaviour. That is evidence for the candidate, not a proof.

**(B) Essential ideas understandable without extensive casework — YES, with two stated limits.**
* The ideas are eight, each one picture, and I found six of them cold from the bare puzzle
  (`COLD.md`): columns (with the brief's hint), half-and-half, torque and tiles, the free quad
  as a coin, the need for a square and for a spare base (from n = 5, 6), greedy + coins. The
  two I did not find are the ones the program also found last: *two motions for the triples*
  (I had the slide, and saw it fail by one) and *prevent odd gaps instead of repairing them*.
* The casework that remains is small and forced: the count is off by one in two classes of
  n mod 4 (one gadget each, visible already at n = 5 and n = 6), and a parity decides where the
  one leftover exponent comes from. It is no longer "extensive".
* Limit 1: the layout (where the fold and the slide sit) is *shown, not derived* — it is one
  member of a family, chosen for room; and a dozen inequalities must be trusted.
* Limit 2: in the selected form two items are not ideas but bookkeeping — the six block with
  its slide (t), and the table by n mod 8 for the leftover. Both can be removed (P1, P2).

**(C) Genuinely suitable for a rigorous and satisfying mathematical animation — NOT YET; close.**
* Satisfying: scenes 1–7 and 11 of `STORYBOARD.md` (scales, staircase, exactly half, lever,
  coin, dominoes, scale and purse) are first-rate material with real "predict it" moments, and
  the running example n = 39 is the true general mechanism with all 78 numbers on screen.
  Scene 8 (fold + slide) has a good dramatic beat — the natural single family fails by a
  rounding error — but ends in a design that is presented rather than discovered. Scene 10's
  split n ≡ 2 / 6 (mod 8) is forced and unlovely. My honest grade is Tier B+ to A−, not S: the
  audience can *reconstruct the constraints* and most of the construction, but not the layout.
* Rigorous: by the owner's rule the film must be derived from the Lean proof; today scenes
  1–7 and 11 rest on kernel-checked theorems, scenes 8, 9 (the parities), 10 (positions) and 12
  on candidate arguments.
* **Smallest change to the mathematics that would make it so:** adopt **P1 (free sixes)** —
  delete the six block, the window identity and slide (t), and cut each six from one long and
  two short dominoes after the gaps have been chopped (TESTED exactly for every n in
  [438, 8000]) — and state the leftover rule as **P2** ("the top of the odd gap", a consequence
  of counting: CL's laws L2/L3 in `cl/PARITY.md`, which I re-derived independently; TESTED
  [438, 2000]) instead of the table by n mod 8. Then the parity mechanism is one slider and one principle,
  the list of identities is "a + b = c and dominoes", and the only thing a viewer must take on
  trust is that the blocks have room. I do not see a change that makes the layout itself
  inevitable (U's Theorem N says some macroscopic interval structure is intrinsic), nor one
  that merges the classes n ≡ 2 and 6 (mod 8) (`NARRATIVE.md` A5).

**(D) Formally verifiable with the existing Lean framework — plausible, open.** Frame, packing,
balance and the generic closure are LEAN. Everything construction-specific (layout, counts,
coverage, parities, positions, balance capacity) is open, and I saw nothing in it beyond
linear arithmetic on intervals plus one counting lemma; `scripts/build.py` is a second
executable specification against which `Slide/Layout.lean` can be compared.
**Smallest precise statement in the way of (A) and (D):** for n ≥ n₀, the blocks of the layout
table, taken in the listed order, partition the two tracks (CoverSpec + PositionSpec), with
Lemma C3 supplying the counts. P1 shortens exactly this statement (two blocks fewer, one run
fewer, one parity lemma fewer).

## 3. Scores (mission scorecard, MISSION §3; my estimates)

| criterion | weight | selected form | with P1 + P2 | remark |
|---|---|---|---|---|
| conceptual simplicity | 25 | 17 | 19 | eight ideas; the layout is a designed object |
| natural motivation | 20 | 14 | 15 | six of eight ideas found cold; fold and "prevent" need a nudge |
| uniformity | 15 | 10 | 11 | one rule for all columns; three gadgets by class |
| visual interpretability | 15 | 12 | 13 | staircase, lever, rulers, bars, purse |
| exceptional cases | 10 | 5 | 6 | n mod 4 forced; 2 / 6 (mod 8) remains |
| independence from computation | 10 | 6 | 6 | threshold + certificates below it |
| generality | 5 | 3 | 3 | dilates (U); ratio 2 only |
| **total** | 100 | **67** | **73** | Tier B+ / A− |

Elegance, confidence and formalization are separate: confidence in the frame is LEAN-level;
in the layout it is "paper + two independent implementations + exact tests to 8000 (mine) and
20000 (CL's sweep, completed per its commit 8a1856c: one failure, n = 265)"; the formalization
of the layout is open.
