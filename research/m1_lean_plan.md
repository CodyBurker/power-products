# M1 in Lean: assembly plan for `power_products_large` (status 2026-12-05)

Target: `theorem power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n)`. No sorry, no axioms
beyond propext / Classical.choice / Quot.sound. Mathematics: `research/asymptotic_proof.md`
(audited). Constants need not be optimal: every condition is "linear in A ≥ polylog in A", so it is
proved asymptotically (`Psi.polylog_le_linear`).

## Proven library pieces (`PowerProducts/`)

| Piece | Module / theorem |
|---|---|
| final assembly | `QGadget.solution_of_QGs` (core + valid QGs with Σ defZ = 0 + numbers ~ [1, 2n]) |
| gadget orientations | `Orient.mkQG`, `mkQG_defZ` |
| pair cancellation | `Cancel.cancel_pairs`, `Cancel.plus_gadgets` |
| absorber + singles + parity | `AbsorbAll.absorb_all` |
| Lemma C wrappers | `Signs.exists_signs_of_blocks`, `AbsorbRich.signs_of_rich`, `parity_fix` |
| pairing by key / difference | `Pairing.exists_key_pairs`, `exists_diff_squares` |
| class decomposition of non-base numbers | `ClassDecomp.nonbase_perm`, `smoothList_length` (≤ (log₂A+1)⁴) |
| chunk squares of class runs with deletions | `RunChunks.run_chunks` (≤ 95(|D|+1) leftovers) |
| near rough cell for singletons | `NearRough.near_rough` |
| rows of the rough class | `Rows.rows_squares_disjoint` |
| top interval (holes, triples, partner pairs, Lemma H) | `TopInterval.top_interval` |
| Ψ box bound, polylog ≤ linear | `Psi.card_smooth_le`, `Psi.polylog_le_linear` |
| core balanced | `Core.core_balanced` |
| base selection | `Base.gcount`, `baseSet`, `selA`, `gcount_selA` |

## In progress (sub-agents, scratch files `research/scratch/m1/lean/`)

- `LemmaZ.lean`: `lemmaZ` — from raw gadgets (types in a finite set Ty, coordinates ≤ M) and squares
  Qreg (shapes in Sh) ++ Qirr (with ≥ 4K squares q.2.1 = q.1 + 210) with |gads| = |Q|, enough blocks
  in Qreg and enough AB-type gadgets: valid QGs with Σ defZ = 0 using exactly those numbers.
- `Layout.lean`: `layout` — for large n: r, A, core (cl, cr), gadget list, parity swap (Del, Add),
  with [1, 2n] ~ core ++ gadget cells ++ E where
  E = classRuns(A) \ Del ++ Add ++ (A, 2n − j_r] \ Del, and #odd(E) even.
- `RoughRows.lean`: the rough class run is a union of ≤ 48 rows (APs of step 210, distinct residues).

## Remaining after those

1. **Gadget type counts** (for lemmaZ hypotheses): with Ty := types of fixedTiles ∪ {typAB1}
   (T0 tiles all have type (e1,e2)), M := max |coordinate| (decide); counts of tiles {1,2,3,6} (AB1, plus
   T0), {4,5,8,10} (AB2), {7,9,14,18} (AB3), {21,24,28,32} (typStar) among the gadgets are
   ≥ Φ(A/m) − 2 (from `card_fiber_sv`-style counting and the layout's count conjunct).
2. **E partition** (`ExpPartition.lean`): from the layout's E produce Qreg, Qirr:
   - classes s ≠ 1: `run_chunks` with D = Del → chunk squares (Qreg, shapes (s·g, 210s)) + leftovers;
   - singles S = leftovers ++ Add ++ (A, A*] part of E, A* := A + 100 (or the bound from Del);
   - `near_rough` (forb = Del) → o(e) ∈ rough class; pairs (min, max)(e, o(e));
   - rough class: `RoughRows` + `rows_squares_disjoint` with O = {o(e)} ∪ (Del ∩ rough class) →
     row squares (Qirr; ≥ 4K with q.2.1 = q.1 + 210), leftover pairs LP, T cells;
   - `top_interval` on [A* + 1, 2n − j_r] with pairs = (e, o(e)) ++ LP and singles = T: blocks → Qreg,
     non-blocks → Qirr. Its hcard / hodd come from |E| = 4·#gadgets and #odd(E) even.
3. **Asymptotics**: every lemmaZ / near_rough / top_interval hypothesis is linear-in-A vs polylog(A):
   main terms c_AB ≈ 0.0737A > |Qirr| ≈ 0.0476A; #210-squares ≈ 0.0476A ≥ 4K ≈ 0.038A (K = ⌈N/210⌉ with
   N ≤ 2A + O(1)); blocks ≈ |I|/8; |I| ≈ 0.047A. Needs (B4) 8G ≥ 1.0474A − O(1) or any slope > 1.
4. **Final theorem** `PowerProducts/Main.lean` (or `Large.lean`): combine layout + E partition + counts +
   lemmaZ + solution_of_QGs.
