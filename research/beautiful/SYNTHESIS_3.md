# SYNTHESIS 3 — checkpoint S2 of adjustment 6 and the M4 decision (2026-12-20 ≈ 08:25 UTC)

Status words as everywhere: LEAN = kernel-checked and audited by the orchestrator; TESTED = exact
computation; CAND = paper only.

## 1. Decision

**Chosen verified version: "coins, crumbs, change", balanced by rule** —
`power_products_coins_notes : PowerProductConjecture`, exp/fc-lean @ 87324ff (LEAN_MAP §0d),
worked example exp/example-coins @ a12a6ee (LEAN_MAP §4b). It replaces Free Sixes as the proof
from which the manuscript and the explainer are derived. Every older proof stays verified and
untouched (master; Design L; three-slide; Free Sixes; coins with the greedy balance, §0c).

**Exploration under adjustment 6 is closed**, by its own stopping criterion: after the free
column, every further line relocated complexity instead of removing it (table below). One
unverified candidate of a different architecture — columns of four with a tray — is recorded as
the first thing to take up if the search is reopened.

## 2. What adjustment 6 found

| question of adjustment 6 | answer | status |
|---|---|---|
| C. uniform counting, exceptions | **The free column**: the column of powers of two needs no zero sum, so every leftover goes there, one per cell; the count leaves only d = #cells − #exponents ∈ {−1, 0, +1}; d = +1: 2^t is a leftover; d = −1: one square pair (p²)^σ = p^(2σ). Removes all n mod 8 cases, the loose-exponent table, the bit h, hole pair, window quad, 1-triple, parity lemmas. An exception for n ≡ 1 (mod 4) is **unavoidable** in a column-balanced solution | LEAN (frame, necessity as single files) |
| A. conservation-preserving construction | One slide of triples "2 + 2 = 4", fives "2 + 2 + 2 = 2 + 4", sixes "4 = 2 + 2" as parallel runs on the two ladders; every free stretch cut into coins of four from the bottom; the rest → crumbs. Coverage holds by construction, with no re-cut | LEAN |
| B. symmetry-first balancing | The foursome principle (torques linear along a run cancel with + − − +); the remainder paid in notes (triples changing side, 2Δ each) and change (coins re-ordered: 10, 8, 6). Paired fives: local lemma LEAN, useful only inside this scheme | LEAN (`foursome`, `notes_and_change`) |
| DS. unified tile generation | Single slide + run fives relocates (trade column, radius rule). Columns of four (Q4): one tile for everything, at the price of a second prime and an end game | SS: CAND/TESTED; Q4: TESTED |
| D. bounds and small cases | Room inequalities hold from n = 1024 on paper-level bounds; threshold kept at 4096 (lowering moves computation only). The rule itself works at n = 11 and for every n ≥ 181 | LEAN for n ≥ 4096 and five small instances; TESTED between |

## 3. Evidence of simplification (adjustment 6 §3), chosen version against Free Sixes

* **Tally** (independent reviewer, same rules): Free Sixes 23/16/5/9/12 = **42**; coins with
  greedy balance 21/17/3/5/11 = 36; **coins balanced by rule 22/19/3/5/11 = 38**. The gain is
  4 items, concentrated in exceptions (9 → 5) and constants (5 → 3); choices rose (16 → 19).
  The designer's count of ≈ 28 is not supported.
* **Concepts eliminated:** residue classes mod 8, loose-exponent table, bit h, hole pair, window
  quad (two forms), 1-triple and 1^(2^t), re-cut and order of service, the second triple family,
  the sorted greedy and its tile bounds. **Introduced:** the free column with crumbs, the square
  pair, notes and change, sign patterns. **Where complexity moved:** from count gadgets into the
  tray (removed) and the tray's torque into the remainder (one bound |R| ≤ Δ + 39N + 14 <
  (T − 1)Δ); one slide instead of two is paid by a tight room inequality (slack ≈ N/127).
* **Cold review** (fresh reader, text only): 22 moves graded D 10 / C 8 / F 4 / N 0; a builder
  written from the text alone reproduces the Lean layout's success set. "Moves 2–10 are one
  idea; it becomes a list at Moves 11–14 and Move 20."
* **Smallest example:** n = 11 (was 39), kernel-checked from the same definitions, minimal for
  this rule (LEAN `Small.rule_min`); it shows almost no mechanism — close-ups n = 14, 22, 37, 48.
* **Finite certificates:** unchanged, 3 ≤ n ≤ 4095 (from master; not produced by this
  construction). The rule gives kernel-checkable instances from 181; replacing the certificates
  would cost ≈ 100 CPU hours and move computation, not complexity.
* **Still told, not found** (grade F by the reviewer who knows the construction): the square
  pair and its window; shapes and places of fives and sixes; why the remainder is small enough.

**Honest tier.** A real but modest simplification of the construction (42 → 38), and a larger
gain in *tellability* (one argument told and verified; no residue tables; a reader can rebuild
it from the text). Not the "single simple principle" of the guiding philosophy: fives, sixes,
the square and the change table remain a list.

## 4. The alternative architecture: columns of four with a tray (TESTED, not LEAN)

exp/beauty-ds 984facb (DS), exp/adj6-q4-rule e7808d6 (Q; `q4/RULE.md`, `q4/TRAY2.md`).
Every column c, 2c, 4c, 8c (or c, 2c, 3c, 4c when 8c > N); one tile — four consecutive members
of a run — on every column; "every column is wrong by exactly 2^8"; short columns cancel in
blocks + − − + (two charges: primes 2 and 3); **no position inequality at all**. Its end game
went through three forms, each re-run by the orchestrator:

| version | end game | works from | count (author's) |
|---|---|---|---|
| DS | table of 32 rows by n mod 32, found by search | 155 | ≈ 23 + table (strictly ≥ 54) |
| Q round 1 | free tray, crumb walk, j ∈ {0, 2} switch; the three and the six stay | 121 (smallest 65) | ≈ 31 |
| Q round 2 | only + − − + blocks; drop one top root (two for n ≡ 15 mod 16), holes in M, one-skip walk, a sign exception for 7 crumbs | 512 (smallest 59) | ≈ 27 |

The main line is the simplest found anywhere in this project. The end game, however, **moved
three times without shrinking to a reason**: table → three/six + j-switch → d-switch + holes +
skip walk + sign exception; and "the crumbs fit the tray" is a check over 32 classes in every
version. An independent count would probably land in the low thirties. Lean needs a new frame
(ring identities instead of valuations, the partition through the residue classes, capacity).
**Verdict:** leading unverified candidate; not adopted (adjustment 4); not pursued further in
this session. What would make it the proof to tell: one reason why the crumbs fit — e.g. a
counting identity for the three runs — instead of the 32-class check.

## 5. Open questions left on record
1. Q4: a reason for "crumbs fit the tray"; then a Lean frame (`q4/RULE.md` lists what is needed).
2. Coins: a derivation of the fives' and sixes' shapes from the ladders (now told); a fine
   weight that keeps small n (C2's removes the parity switch but starts at 484).
3. Thresholds: kernel evaluation of the rule on [181, 4095] instead of certificates.

## 6. Next (production, adjustment 5 M5/M5a)
Manuscript (PDF), storyboard, `EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`, all derived from the
verified proof at 87324ff and the example at a12a6ee, with the cold reviewer's defect list
repaired and every scene tied to a Lean reference (LEAN_MAP §0d, §4b).
