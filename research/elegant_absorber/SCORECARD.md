# E5 scorecard: one-dimensional absorber

Updated 2026-12-06. Full write-up: `absorber.md`. Lean: `Absorber1D.lean`.

## Best candidate argument

The balance (D) of a binary design is reduced, without search, to three conditions:

* (C) coins: one (1,3)-square, one (1,4)-square, and the L = 3 triples;
* (B) every other group has a placement with |defect| ≤ 4K₃ + 4 ≈ N/4;
* (P) ∏ a^b over all pairs is a perfect square.

| item | value |
|---|---|
| essential ideas | 1: signed sums of a complete sequence (plus: flipping a group keeps (Z)) |
| exceptional cases | 0 in the lemma; 2 reserved squares in the design |
| constants | 1, 2, 4 (coin values); bound 4K₃ + 4 |
| proof status | lemma and plug-ins LEAN; (B) for E1's families PAPER/TESTED; 6-groups need w ≈ 3x/2 |
| pages | lemma ½; plug-in ½; coin gadgets ½; (B) per family 1 |

## Status of the claims

* **LEAN:** `complete_reach`, `absorber`, `absorber_zero`, `solution_of_items2`,
  `binary_absorber`, `binary_absorber_124`, `even_sizes_iff`, `sq13_coin1`, `sq14_coin2`,
  `sq14_coin7`, `absorber_dirs`. Axioms: propext, Classical.choice, Quot.sound.
* **PAPER:**
  - the anatomy of M3's absorber;
  - obstruction N4 (6-groups);
  - 1-D gadgets ⇔ binary tiles;
  - the twin-unit and class-1 coins for E3.
* **TESTED:** square defect formula; family defects; E1 designs at n = 1000 and 2000.
* **CONJ:** E3's twin quad design closes with `absorber_dirs`, given single-direction twin units
  and class-1 coins.

## Dead ends

* A 1-D absorber inside 7-smooth (M3-type) designs: X keeps 3-, 5- and 7-defects, and twinless
  squares on binary tiles would still need a ladder.
* The claim "a 4-block's defect does not depend on x": false; only parallelogram placements are
  x-independent (corrected in `sq_defect.py`).
* 6-groups with comparable values: defect ≥ x − O(1) (N4).
