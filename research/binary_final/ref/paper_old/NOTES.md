# NOTES: mismatches between the informal description and the Lean files

Written by paper agent P, 2026-12-06. "Brief" is the task description of the sprint; "Lean" is
`Binary.lean` (exp/elegant-proof, `ec8c44f`) and `Absorber1D.lean` (exp/elegant-absorber,
`58e959a`). Both files were checked here with `lake env lean`; all cited theorems print axioms
within `[propext, Classical.choice, Quot.sound]`.

## 1. "Products agree iff (Z) and (D)" is only an implication

- Lean (`column_design_balanced`, `designOK_balanced`) proves: (Z) and (D) imply equal products.
- The converse is false. Columns 3, 5, 15 with signed exponent sums 1, 1, −1 violate (Z), and
  3·5/15 = 1.
- True and trivial, but not in Lean: given (Z), the products agree if and only if (D) holds.
- The paper states and uses the implication only.

## 2. Column 1 is free in (Z) but not in the balance

- (Z) exempts k = 1 (`colOK c := c.1 = 1 ∨ …`; `hk : ∀ k, k ≠ 1 → …`).
- The weights i·e of column 1 enter (D) like all others.
- In `binary_absorber` every group of column 1 is an item, so its size must satisfy (C). A single
  entry (i, e) has size i·e, up to about N·log₂N, far above a coin bank of about N/4
  (`absorber.md` §4 reports sizes up to about 11N, TESTED).
- Consequence for Section 2: the leftovers in column 1 need a grouping or an arrangement with
  small defect. "Column 1 takes the leftovers" is sufficient for (Z) only.

## 3. Oddness of k is not used

- Lean never assumes that k is odd. A "column" is a key k, and the base is `k * 2^i`.
- The paper states Lemma 1.1 in that generality. Oddness matters only for (U), where it makes
  the cells of different columns distinct.

## 4. The fix for n ≡ 1 (mod 4): exact form, and a gap

- Lean (`designOK1_balanced`): one extra pair `(3*j, e)` on the `true` side; the list of columns
  contains 3 exactly once and j exactly once (`count = 1`); for these two columns the test is
  `eSum true + e = eSum false` (ghost exponent `gx`); Σ i·e is unchanged.
- Lean does not require j odd, 3 ∤ j, or a range for j. These are needed for (U) only.
- The sources disagree on the range: `ideas.md` has N/12 < j ≤ N/4; `uniform.py` uses odd j with
  N/8 < j ≤ N/4, 3 ∤ j, j ≠ 3 (j in a column of length 3).
- `uniform.py` uses column j = {e+6 | e+2, e+4} and three cells of column 3 = {e+18 | e+8, e+10},
  each carrying −e; the rest of column 3 is split into further groups.
- **Gap 1.** `designOK1_balanced` wants column 3 as one entry of the list (`count 3 = 1`), whereas
  the absorber works with groups, several per column.
- **Gap 2.** `binary_absorber` admits only groups with `colOK`. The unit made of 3j and its cells
  in the columns 3 and j is not such a group. `solution_of_items2` accepts any valid `Item2`, so
  what is missing is a proof that this unit is a valid `Item2` (it follows from `prodPow_colSide`
  and `mul_pow`) and its size. The unit must be flipped as a whole.
- The paper states Lemma 1.7 and lists this gap under "Not checked".

## 5. The fix for n ≡ 2 (mod 4)

- Nothing in Lean is specific to it. The number 1 is used as an exponent, the entry (k, i) =
  (1, 0) is absent, and `hperm` checks the result.
- `proof_draft.md` ("B₀ minus the base 1"), `uniform.py` (`cols[1].remove(1)`) and the E1 log
  (capacity of column 1 is L1 − 1) agree.

## 6. The count |B₀| = n + ε(n)

- The coordinator's message of 2026-12-06 lists the base count among the parts that are already
  Lean-proven. It was not: `results.md` R1 labels it PAPER and TESTED (n ≤ 3999).
- It is LEAN now: `research/paper/BaseCount.lean`, `card_B0_mod4`, `card_B0`, `not_inB0_iff`
  (axioms `[propext, Classical.choice, Quot.sound]`).
- R1's formula n + ⌈n/2⌉ − 2⌈⌊n/2⌋/2⌉ for the complement equals the paper's
  n + ⌊(n+1)/2⌋ − 2⌊(n+2)/4⌋.
- No formal statement depends on the count; (U) is checked directly through `hperm`.

## 7. The absorber: wording of the brief against Lean

- Brief: "each term ≤ 1 + sum of the smaller ones". Lean's `Complete` refers to the order of the
  list (each entry ≤ 1 + sum of the older entries), not to sizes; no sorting is assumed.
  `binary_absorber` asks for a permutation of the sizes of the form D ++ C.
- Brief: "each column's defect can be flipped". In Lean the unit is the group (`Col`), and several
  groups may share one k. A whole group is flipped.
- The parity condition is a hypothesis (`hpar`). The design must supply it, for instance by a
  parity switch; `even_sizes_iff` shows that it does not depend on the sides.
- Sign convention: δ = `iSumCol false − iSumCol true`; side + of the paper is `true` = `lhs`.

## 8. Smaller points for the integration

- The size-4 statement for the triple in `Absorber1D.lean` is an unnamed `example`; only
  `triple_ok` (balancedness) has a name. It should be named before the paper cites it.
- `Col`, `colSide`, `eSum`, `iSumCol`, `colOK` are defined twice, in `PowerProducts.Elegant`
  (Boolean `colOK`) and in `PowerProducts.Absorber1D` (propositional `colOK`). One copy should
  remain.
- `Binary.lean`, `Absorber1D.lean` and `BaseCount.lean` are scratch files outside the Lake library
  and outside `scripts/check.sh`. The paper says so.
- `solution_of_le_5397` and `power_products_proven` were not rebuilt here; the paper relies on
  `FINAL_PROOF.md` for them.

## 9. Sources and references

- Friedman's page asks a question ("Can this always be done … for n ≥ 3?", `research/literature.md`);
  it does not state a conjecture. The paper says "asked whether".
- The references to Brown (Amer. Math. Monthly 68 (1961), 557–560), to Lean 4 (CADE 28) and to
  Mathlib (CPP 2020) were written from memory and must be checked before submission.

## 10. Tooling

- `apt-get update` followed by
  `apt-get install -y --no-install-recommends texlive-latex-base texlive-latex-recommended texlive-fonts-recommended`
  works on this machine (about 3 minutes). Without `apt-get update` the packages are not found.
- Build: `cd research/paper && pdflatex paper.tex && pdflatex paper.tex`. The PDF is committed.
