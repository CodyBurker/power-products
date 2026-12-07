# L2 scorecard: residue classes (updated 2026-12-06 21:10 UTC)

## Best candidate argument

The four classes differ by one parameter each:

| n mod 4 | bases | exponents | change of the layout |
|---|---|---|---|
| 0, 3 | B₀ | E₀ | none |
| 2 | B₀ \ {1} | E₀ ∪ {1} | column 1 starts at position 1 (`start1`) |
| 1 | B₀ ∪ {j²}, j = 3b | E₀ \ {j²} | pair (j², e) \| (j, 2e), e = 3b²; column j starts at position 1 |

For n ≡ 1 the pair is the exact identity (j²)^e = j^(2e) (defect 0, never flipped), and
{j² | e, 2e} = {9b² | 3b², 6b²} is the T1 triple at a' = 3b²: the class-1 design is the pure
design with one T1 triple handed to the gadget and column 3b one cell shorter.

| item | value |
|---|---|
| essential ideas | 1 (trivial identity (a²)^e = a^(2e) supplies the missing base) |
| exceptional cases | 0 beyond the class split |
| constants | 9 (a = 3b), existence of b for N ≥ 2003 (proved for n ≥ 4096) |
| pages | ¼ (replaces E1's 3j ghost: two ghost columns, 7 special exponents) |

## Status (updated 2026-12-07 01:43 UTC)

Target design is Design L (exp/binary-design); its root is `pL n` (p² ∈ [81N/128 + 16, 87N/128]),
not a = 3b (the T1-triple instance belongs to E1's design and is kept only as an alternative).

* LEAN (`Residues.lean`): gadget identity and item (`sq_gadget`, `sqItem_valid`, `sqItem_size`),
  choice function `bOf`/`jOf`/`eOf` with `bOf_spec`, `gadget_spec`, `ghost_field`, `gadget_exps`,
  `colLen_jOf`; `mul_pow_le_iff`; `base_iff_not_isExp`; `oddPart` lemmas; Design L root `pL`,
  `pL_spec`, `ghost_field_pL`, `colLen_pL`; general `ghost_field_of`, `isExp_pair`.
* LEAN (`Demand.lean`): column-length census (`census`, `census_ge`, `census_three`); column rules
  `ruleL` (Design L), `ruleE1`; `len_demandL` (columns half of `PartitionOK.len`); Design L counts
  `cntT/cntF/cntH/cntM/cntQ` with DESIGN.md §3's bounds (`cntT_ge`, `cntM_bounds`, `cntF_le`,
  `cntH_le`, `cntM_eq`); demand multiset `demandL_perm`; cell identities `demandL_cells`,
  `sum_freeLen`.
* LEAN (`Demand.lean` §4–§5, vocabulary of `binary_final/DesignL.lean`, only `4096 ≤ n`):
  `designL_counts_D`, `designL_ineqs_D` (I1–I6), `designL_chains`, `designL_tierT(_nat)` ((T)),
  `designL_psq` (Lemma 5), `designL_ghost`, `designL_demand_perm` (rhs of `sizesMatch`),
  `designL_len` (columns half of `len`), `designL_cell_count_D`, (J) `designL_junk_le`,
  `designL_J`, (K) `designL_K`, (K′) `designL_K'`, `K8_eq`, run cutting `designL_cut(_junk)`; base count `count_B0` and
  `total_cells` (given `O1_baseEnum`) in `Residues.lean`.
* Not done (see RESUME in `LOG.md`): junk half of `len` (needs the supply count), the supply
  half of `sizesMatch`, counting the size-8 groups of `designL` against `K8`.
* PAPER (`LOG.md`): what is forced; no uniform base set; minimality of the pair gadget.
* Owned elsewhere: base count (P), O1_baseEnum and length_expList (X), Composition (A).

## Dead ends

* Pairing two short columns, {k, 2k, 3k}, 3^m: see LOG.
* A base set uniform over the four classes: impossible inside the scheme (LOG).
