# SYNTHESIS_2 — first synthesis checkpoint of adjustment 6 (orchestrator, 2026-12-20 ≈ 06:20 UTC)

All first reports except DS's arrived early; the checkpoint was held at 06:20 UTC instead of 09:00.
Status words: LEAN = kernel-checked and re-checked by the orchestrator; TESTED = exact sweep, no
search; CAND = paper.

## 1. What the independent round found

| Agent | Result | Evidence |
|---|---|---|
| **C** (exp/adj6-c-uniform 80935a4, `c6/`) | **Free column.** Column 1 (powers of two) needs no zero sums, so every leftover ("crumb") goes there, one exponent per cell, torque j·e. Only d = #cells − #exponents ∈ {−1, 0, +1} remains: d = +1: 2^t is a crumb; d = −1: the plain square (p²)^n = p^(2n). Removes every n mod 8 case, bit h, window quad, hole pair, 1-triple, 1^(2^t), loose table, parity lemmas. **Necessity** (LEAN): column-balanced solutions have forced bases; for n ≡ 1 (mod 4) every solution has a base outside the frame. | rules TESTED every n ∈ [150, 8000]; LEAN single files (frame with offset, crumb piece, examples 38, 39, 53, necessity) |
| **K** (exp/adj6-k-coins fe4ce33, `k6/`) on the orchestrator's coin-grid lead | Pure coin grid: works, but pays for "everything a multiple of four" with a seam of residue rules — killed as a stand-alone proof. **Coins, crumbs, change** (coin grid + free column): one slide of triples (2 + 2 = 4, all of torque Δ), one run of fives (2 + 2 + 2 = 2 + 4), one run of sixes (4 = 2 + 2), every free run cut into coins, rests to column 1; families cancel by signs (+ −, + − − +); the remainder R is paid by notes (a triple changing side moves 2Δ) and coin change. Class-free (only d). | TESTED n = 11 and every n ∈ [181, 12000], samples to 196612 (orchestrator's re-run [3, 3000]: last failure 180); LEAN: identities, examples n = 11, 14, 37, 39 |
| **A** (exp/adj6-a-conserve 952fdab, `a6/`) | **Antipode.** Pair the odd exponents from the outside in (Gauss): all sums equal C, so any two pairs are a quad; the differences are exactly the numbers ≡ 2 (mod 4), each once, so every even exponent ≤ D0 reads off a triple; a small member may change side if its double pays ("loaded pair"): pair − pair = 4, loaded − pair = 5, loaded − loaded = 6 (7 in a variant). No runs, gaps, parities on the odd track. Needs ≈ N/240 minimal triples (r−2) + (r+2) = 2r with echo quads (or sevens), and keeps the count gadgets by n mod 8 and greedy + bank. | TESTED every n ∈ [622, 20000], samples to 10^6; LEAN: local identities (`Antipode.lean`) |
| **B** (exp/adj6-b-symmetry 2884b11, `b6/`) | Owner's **paired fives**: local lemma LEAN for all d, x. Also paired sixes (twelve consecutive odd numbers), constant torque of slide and fold triples, a ruler of fold torques in steps of 6, steelyard lemma (LEAN). Global: works on the Free Sixes layout from 438, never a re-cut; identities alone balance exactly only for n ≡ 7, 8, 14 (mod 16); a lone set of ≤ 5 tiles by n mod 16 keeps greedy + bank. B: pursue. | TESTED 39..4200; LEAN three files |
| **D** (exp/adj6-d-bounds 52ce0ad, `d6/`) | Every hypothesis of Free Sixes holds from n = 438 (to 20000): 4096 comes from the proofs. The 104 failures: 33 square below R1 (every failure in [123, 437]), 26 fold run too long, rest tiny boards. h is the layout's only free parameter; six linear fields reduce to "a ∈ [n/24, n/8]". `LowPosition.lean`: position + bank specs for n ≥ 2048 (D's file; not re-checked). | TESTED; LEAN single file (D's claim) |
| **N** (exp/beauty-n 4625d8e) | Tally method; where the baseline's 42 items sit: count gadgets + loose z 12.5, rigid tiles 8.17, balance 6.5, leftovers 6.33, room + small n 5, frame 3.5. | — |
| **LF** (exp/fc-lean) | Generic free-column library LEAN: `FC/Frame`, `FC/Crumbs`, `FC/Shed`; `FC.solution_of_crumbs` (inventory + crumbs → `Solution n`); orchestrator's fresh build passed. FC layout on the Free Sixes generators validated by exact check (not proved). | LEAN (generic part) |
| DS | still in its independent phase (single slide + run fives; rules from 870). | — |

## 2. What fits together (the perspective)

Three independent discoveries are complementary, each removing one of N's complexity groups:

1. **Free column (C)** removes the count gadgets and the parity half of leftover management
   (12.5 + part of 6.33): *the column of 1 is asked nothing, so it takes whatever is left.*
2. **Linear families / pieces of equal sum (K; A)** remove the rigid-tile choices and the interval
   layout (8.17 + rest of 6.33): either K's three parallel strips on the two ladders, or A's
   Gauss pairing with "loaded pairs". Both make the leftovers trivially tileable (coins; any two
   pairs).
3. **Equal torques cancel in pairs (B; K's notes; A's constant block torques)** shrink the balance
   (6.5): families cancel by signs, the remainder is paid by identical "notes" and coin change.
   Not removed: one parity switch (K: for 589 of 2949 n no arrangement of the tray fixes parity).

Necessary remainder (C, LEAN): the count d and, for d = −1, an identity across columns.

## 3. Decisions at S1

* **Lean target now: K's "coins, crumbs, change"** (class-free, validated from 181, smallest example
  n = 11 ≤ 20 as the owner wants for the video, generic cover). LF builds `Coins/` on exp/fc-lean
  as a standalone library on top of `LN/` + `FC/`; D proves the room inequalities (I1 is tight:
  slack ≈ N/127; may need sharper count lemmas); balance through `FC.solution_of_crumbs`.
  Nothing replaces Free Sixes before an unconditional end-to-end Lean theorem and audit.
* **Research continues on the generation side: A** combines Antipode with the free column and
  pair-cancel balance (class-free builder, exact sweep, comparison with K's strips). If it is
  simpler to discover and prove, it becomes the second Lean target.
* **B + C** work on the balance of the free-column world from both sides (pairs / ruler; what
  column 1 can do); goal: remove the parity switch or bound the remainder by a rule.
* **N** recounts all candidates with its written rules and ranks them as stories.
* The FC layout on the Free Sixes generators (LF, validated) is kept as an alternative, not proved.
* Is further research likely to remove a concept, an exception or a substantial obligation? **Yes**:
  the tally went 42 → ≈ 28 in two hours and the three ideas are not yet fully combined
  (Antipode + free column; parity switch; the square's position). Continue to S2 (≈ 12:00 UTC).

## 4. Open questions for S2

1. Antipode + free column: do the minimal triples, echo quads and all n mod 8 tables disappear?
2. Can the parity switch go (a crumb pair, a tile order, or a necessity proof)?
3. The square for d = −1: is a position inequality unavoidable (C: CAND yes for squares)?
4. K's I1 (slack N/127): provable with the existing count bounds, and from which n₀?
5. Which picture carries the video: three strips on two ladders, or Gauss's pairs?
