# LEAN_MAP: numbered statements of `paper.tex` and their Lean theorems

Numbers are those of the compiled `paper.pdf` (2026-12-06). The paper is checked against this
table: a statement may be printed as a result only if its row has a Lean theorem.

Sources (checked on 2026-12-06 with `lake env lean <file>`, Lean 4.36.0, Mathlib v4.36.0; every
theorem named below prints axioms within `[propext, Classical.choice, Quot.sound]`):

| Short name | File | Branch | Commit | Namespace |
|---|---|---|---|---|
| Binary | `research/elegant/Binary.lean` | `exp/elegant-proof` | `ec8c44f` | `PowerProducts.Elegant` |
| Absorber | `research/elegant_absorber/Absorber1D.lean` | `exp/elegant-absorber` | `58e959a` | `PowerProducts.Absorber1D` |
| BaseCount | `research/paper/BaseCount.lean` | `exp/paper` | this branch | `PowerProducts.Paper` |
| Master | `PowerProductsFinal.lean`, `Certs/UpTo.lean` | `master` | `d08f601` | `PowerProducts` |

The first three are scratch files: they are not part of the Lake library and not covered by
`scripts/check.sh`. The master entries were not rebuilt here (building `Certs` is forbidden for
sub-agents); they are taken from `FINAL_PROOF.md`.

## Statements present in the paper

| No. | Statement | Lean theorem(s) | Source | Notes on the match |
|---|---|---|---|---|
| Theorem (intro) | every n ≥ 3 has a solution | `power_products_proven` | Master | Proved by the long proof, independent of this note. The second proof is the last row of the next table. |
| Lemma 1.1 | column lemma: equal key sums for k ≠ 1 and equal Σ i·e give equal products | `column_design_balanced` (uses `prodPow_column`, `prod_pow_eq_keys`) | Binary | Exact. Lean has no oddness assumption on k; neither has the paper. |
| Definition 1.2 | column group, balanced, defect, size, flip | `Col`, `colSide`, `eSum`, `iSumCol`, `colOK`, `colItem`, `Item2.size`, `Item2.flip` | Absorber | Side + is `true` (= `lhs`). δ = `iSumCol false − iSumCol true` = `dl − dr`. The flip is defined on `Item2`, not on `Col`. |
| Lemma 1.3 | Π(G^s) = k^{e_s} 2^{w_s}; balanced ⇒ Π(G⁺)2^{w₋} = Π(G⁻)2^{w₊} | `prodPow_colSide`, `colItem_valid` | Absorber (first part also in Binary) | Exact. |
| Proposition 1.4 | balanced groups with Σδ = 0 have equal products; with (U) a solution | `designOK_balanced` (Binary); `balanced_of_items2` + `colItem_valid` (Absorber) | Binary, Absorber | First sentence exact (`designOK` is the Boolean form). The second sentence is the definition of `Solution` (`Solution.ofPerm`), used inside `solution_of_items2`. |
| Example 1.5 | n = 4: 8⁵·1⁷ = 2³·4⁶ as one group of column 1 | `certified_n_4` (the same solution) | `PowerProducts.lean`, master | The column-group form of the example is not a separate Lean statement. |
| Lemma 1.6 | \|B₀(n)\| = n + ε(n), ε = 0, −1, +1, 0; description of the complement | `card_B0_mod4`, `card_B0`, `not_inB0_iff` (and `card_E0`) | BaseCount | Exact. `InB0 N x := ∃ k i, k % 2 = 1 ∧ x = k * 2^i ∧ 4*k ≤ N`. Lean proves it for all n ≥ 0; n ≡ 1 is stated as `card + 1 = n`. Written for this paper (it was PAPER/TESTED in `results.md` R1). |
| Lemma 1.7 | one extra base 3j with ghost exponent e in columns 3 and j | `designOK1_balanced` (uses `prod_map_pow_ite`, `gx`) | Binary | Exact: extra pair `(3*j, e)` on the `true` side, `count 3 = 1`, `count j = 1`. **Not connected to the absorber** (see NOTES.md §4). |
| Definition 2.1 | "n admits a binary design": (U), (Z), (C), (P) | hypotheses `hperm`, `hz`, `hCD`+`hC`+`hD`, `hpar` of `binary_absorber` | Absorber | A definition, not a result. |
| Definition 3.1 | complete sequence, signed sum | `Complete`, `Reach` | Absorber | Lean lists are newest-first: `Complete (c :: l) ↔ c ≤ l.sum + 1 ∧ Complete l`. Order independence of signed sums: `Reach.perm`. |
| Lemma 3.2 | complete ⇒ every t with \|t\| ≤ S, t ≡ S (mod 2) is a signed sum | `complete_reach` | Absorber | Exact (parity as `Even (t + l.sum)`). The printed proof follows the Lean proof. |
| Corollary 3.3 | coins C complete, further terms ≤ ΣC + 1 | `absorber`, `absorber_zero`, `complete_append_of_le` | Absorber | Exact. |
| Proposition 3.4 | a binary design gives a solution by flipping groups | `binary_absorber`; general form `solution_of_items2` (uses `orient_of_reach`, `flip_perm`, `flip_valid`) | Absorber | Exact. Conclusion in Lean: `Nonempty (Solution n)`. |
| Corollary 3.5 | sizes 1, 2, K fours, the rest ≤ 4K + 4, even total | `binary_absorber_124`, `complete_coins_124`, `sum_coins_124` | Absorber | Exact. |
| Lemma 3.6 | Σ\|δ\| ≡ Σ(w₊ + w₋) (mod 2) | `even_sizes_iff` | Absorber | Exact for `Item2` lists. That `dl + dr` of a column item is Σ i·e over its entries holds by definition of `colItem`; it is not a separate theorem. |
| Example 3.7 (a) | triple (0, a, +), (1, 2a+4, −), (2, a+4, +): balanced, size 4 | `triple_ok` (balanced); size 4 is an **unnamed `example`** | Absorber | The size statement should become a named theorem. |
| Example 3.7 (b) | (1,3)-square on four consecutive positions: size 1 | `sq13_coin1` | Absorber | Exact. |
| Example 3.7 (c) | (1,4)-square: size 2, or size 7 in another arrangement | `sq14_coin2`, `sq14_coin7` | Absorber | Exact. |
| Proposition 4.1 | solutions for 3 ≤ n ≤ 5397 | `solution_of_le_5397` | Master, `Certs/UpTo.lean` | Exact. |

Not formalised and marked as such in the text: the motivating remark before Lemma 1.6 (a balanced
group with k ≠ 1 and distinct positive exponents has at least three entries), and the remark
that Lemma 3.2 is a signed form of Brown's criterion.

## Statements the partition section (Section 2) will need — all empty

Numbering is provisional; the rows are to be adapted to the design that is formalised. The
section may be written only when the last two rows are filled.

| No. | Statement needed | Lean theorem(s) | Source | Notes |
|---|---|---|---|---|
| 2.2 | Base set and exponent set for each n mod 4 (which cell of B₀ is dropped for n ≡ 2, which base is added for n ≡ 1) |  |  |  |
| 2.3 | Column lengths and the decomposition of each column into group sizes (the demand: how many groups of each size) |  |  |  |
| 2.4 | Family identities: every group of every explicit family is balanced (one row per family) |  |  |  |
| 2.5 | Membership and disjointness: the families lie in the exponent set and are pairwise disjoint (the inequalities in N) |  |  |  |
| 2.6 | Counting: supply equals demand; the leftover exponents are exactly as many as the cells of column 1 |  |  |  |
| 2.7 | (U): bases and exponents of all groups are a permutation of 1..2n (`hperm`) |  |  |  |
| 2.8 | Defect size of each family's groups; the groups of column 1 (they are not constrained by (Z) but must satisfy (C)) |  |  |  |
| 2.9 | (C): the coin bank is complete and every other size is ≤ ΣC + 1 (`hCD`, `hC`, `hD`) |  |  |  |
| 2.10 | (P): the total size is even, including the parity switch if one is used (`hpar`) |  |  |  |
| 2.11 | If the extra base 3j is used (n ≡ 1 mod 4): the unit consisting of 3j and its cells in the columns 3 and j is a valid, flippable `Item2` with a stated size |  |  | Needed to pass from `binary_absorber` to `solution_of_items2`. |
| 2.12 | **Main lemma**: every n ≥ n₀ admits a binary design (Definition 2.1) |  |  | n₀ ≤ 5398 suffices. |
| Theorem (second proof) | `PowerProductConjecture` from 2.12, Proposition 3.4 and Proposition 4.1 |  |  | The assembly; must not import the old general construction (`PowerProducts/W1`, `M4`). |
