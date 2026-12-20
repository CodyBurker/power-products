# Agent RV — SUMMARY (adversarial review of the slide design)

Full report: `REVIEW.md`. Scripts and data in this directory.

## Strongest statements

* TESTED (RV's own implementation from the text, own exact checker, no search, no fallback):
  the slide design (CL CLOSURE.md §4 on G's v3.0 layout + G's frame, packing, balance)
  produces a valid solution for every n in [438, 20000] and for every n of the random and
  adversarial samples up to 10⁶ (see REVIEW §2 for the exact record). Failures: only
  n ≡ 1 (mod 4) in [265, 437] ("square not free"), all below the claimed range.
* PAPER (re-derived by RV): Theorem 2 (for the infinite universe), the type law, Theorem 3(a),
  (c), Theorem 4 (all eight classes, symbolically), Theorem 5, Lemma C3 (with error ≤ ½ per
  class), the packing count. Slide values: h = [n mod 8 ≤ 3], t = [n mod 8 ∈ {0,1,3,6}], hole
  pair iff n ≡ 1 (mod 8), C-triple size κ = 4(c + h + ι).
* REFUTED: CL Theorem 3(b) as stated (counterexample X = {13,…,23 odd} ∪ {18, 22}, f = 2).
  Harmless for the construction; the fix is to count the re-cut blocks after/away from the
  window quad.
* TESTED (closed forms, every even N in [10796, 2·10⁶]): every inequality the construction
  needs, including the ones CL does not list (re-cut supply, K ≥ 2, κ ≤ 10K, cκ ≥ 2N, column p
  height), with min margins ≥ 4 (column p levels), ≥ 266 (everything else). RV's PAPER bounds
  from Lemma C3 prove each of them for all N ≥ 2584.

## Verdict

Not yet a complete PAPER proof as written; it becomes one after: (1) correcting Theorem 3(b);
(2) adding the unlisted obligations (re-cut supply, a − F ≥ 1, column p height, K ≥ 2,
κ ≤ 10K, max|D| ≤ cκ) with RV's explicit bounds; (3) stating the tile orders; (4) stating
|X| ≡ 2F (mod 4) from the cell count; (5) the frame lemma with the weight-0 fixed pieces. None
of these is a mathematical obstruction; each is a few lines.

## Next

Write the corrected Theorem 3(b) and the balance inequalities for the v3.0 layout into the
proof document; pin down choices A1–A5 so the construction is reproducible.
