# BEST PROOF — the most elegant complete proof found so far

**Current holder (2026-12-20): "coins, crumbs, change", balanced by rule.** Lean-verified end to
end: `power_products_coins_notes : PowerProductConjecture`, exp/fc-lean @ 87324ff (audit
`scripts/check_coinsn.sh --full`; LEAN_MAP §0d); worked example n = 11 and close-ups, exp/example-coins
@ a12a6ee (LEAN_MAP §4b). Manuscript: `paper/power_products.pdf` (22 pages, refereed against the
Lean sources; `paper/check_paper.py` rebuilds the construction from the paper's own statement).
Explainer: `EXPLAINER_SCRIPT.md`, `MANIM_PLAN.md`, `STORYBOARD.md`. Decision and honest assessment:
`SYNTHESIS_3.md` (tally 38 against 42 for Free Sixes; fives, sixes, the square pair and the change
table are still a list). Leading unverified candidate: columns of four with a tray
(exp/adj6-q4-rule e7808d6, TESTED from 512).

Earlier holders, all still verified and untouched: Free Sixes (exp/free6-lean 2307610),
three-slide (exp/slide-lean 1d9d65b), Design L (exp/binary-final), master's proof. The text
below is the record of the earlier state.

---

**Current holder: Design L (binary design, explicit construction).** Complete and Lean-verified
for n ≥ 4096 (`binaryTheorem`, exp/binary-final); n ≤ 4095 by kernel-checked certificates.
Manuscript: `paper/power_products.pdf` on exp/binary-final (16 pages, first complete draft).
Tier C: the reduction (columns k·2^i kill all odd primes) and the absorber (binary change-making
for the prime 2) are beautiful; the construction itself is bookkeeping (about ten parameters,
four residue classes, a square gadget, three chains of intervals) and the threshold is 4096.

**Challenger: the doubling recursion.** Not a proof yet. See DEPENDENCIES.md for what is open,
and the agents' SUMMARY.md files. This file is rewritten whenever a candidate becomes a complete
PAPER proof that survives adversarial review.

**After round 1 (2026-12-19):** still Design L. Two challengers share the frame of
`SYNTHESIS_1.md` (tiles / clock / ladder): an explicit tiling (O1) and the recursive tiling (O2).
Neither is a complete PAPER proof yet.

**After round 2 (2026-12-20):** holder unchanged (Design L is the only LEAN-complete one).
First complete simplified candidate: **Theorem G** (explicit tiling, `g/TILING.md` on
exp/beauty-g; 2n ≥ 6352; PAPER outline + TESTED; not yet adversarially reviewed; Tier C+ by its
author, ≈ 61 / Tier B by Agent H). Being rewritten in pure frame form (`g/TILING3.md`) with
C's balance lemma (c/BALANCE.md) and the frame lemma as black boxes. The recursive route
(d/RULES_T.md + b/EXACT.md) is TESTED, with the end table, the terminal n ≡ 1 step and the base
window open.
