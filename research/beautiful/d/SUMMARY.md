# Agent D — SUMMARY (strong induction / finite states), updated 2026-12-20

Branch `exp/beauty-d`, directory `research/beautiful/d/`. Main deliverable: `RULES_T.md`.

## Results
1. **Frontier theorem** (PAPER, TESTED M ≤ 4096, `frontier.py`): K_i(2M) = 2K_i(M) + 1 + 2(b_{i−1} − b_i).
   Doubling = exact split of a staircase over the tree of odd numbers, corrected only on the
   frontier path, one cell climbing per run of 1-bits of M. (Columns are now handled by B.)
2. **End table** (TESTED, = F's S1): every transition moves each of the four chain ends by ≤ 1.
3. **Recursive tiling, layer (T)** (TESTED 256/256 cases over all residue classes, sizes 2^12..2^30
   and directly for every N' ∈ [344, 8200); PAPER modulo writing the affine-in-class argument):
   Q(N) = tiling + a gadget of ≤ 7 extreme elements per chain end + run-quad reserves at the ends
   and at 5N/8, 7N/8. The step: split the bulk, re-cut reserves, and tile the new gadget by a FIXED
   table (≤ 4 tiles) that depends only on N' mod 256 and on r' = 2c_prev + c (mod 4).
   State space = 8 transitions × 2 residue vectors. K ≤ 12. No search at run time.
4. **NEG site-parity obstruction** (PAPER): repairs at quarter sites (α ∈ ¼ℤ) cannot do 1 → 2 and
   1 → 3 (parity of elements at α ≡ ¼ is ≡ c_Olo, odd for n ≡ 1). Eighth-sites fix it; the square
   gadget is NOT needed inside the recursion (class 1 = two free exponents = the two new numbers).
5. Earlier generic-repair chains (chain.py, chain1.py): fail for reasons that the frame removes.

## Open
- Terminal lemma for target n ≡ 1 (mod 4): insert the square into the pre-gadget object.
- Base window [n₀, 2n₀+1], n₀ ≥ 172, with inventory in B's polytope and ladder (C).
- PAPER write-up of the class-affinity argument; possibly Lean for the gadget table.

## Scorecard (candidate: recursion = split + fixed end gadgets)
Tier B/A−: conceptual simplicity good (one move: double, re-cut runs, glue a fixed end pattern);
motivation good (ends move by ≤ 1 per bit; parity forces the ⅝-site, a nice "why"); uniformity
good (one table); visual good; exceptions: the n ≡ 1 terminal square; computation: a finite table
(16 rows) checked by machine, each row a short identity.
