# binary_atoms (agent L1) — LOG

Branch `exp/binary-atoms` (from `exp/elegant-absorber`). File `Atoms.lean`, stated in the
vocabulary of the interface `research/binary_final/Obligations.lean` (exp/binary-final):
`SignedGroup`, `ZeroSum`, `defectAt`, `gDefect`, `Layout`, `layoutSizes`, `LayoutOK`.
Check: `lake -d /home/user/power-products env lean <ABS>/research/binary_atoms/Atoms.lean`.
Labels: LEAN / PAPER / TESTED / CONJ.

## 2026-12-06 20:45 UTC — block A (calculus)

LEAN (`Atoms.lean`; axioms propext, Classical.choice, Quot.sound, checked for
`two_natAbs_gDefect_le` and `gDefect_flatten`):
- `defectAt_add`, `defectAt_shift`: defect at start `s` = `gDefect g + s·sSum g`.
- `defectAt_of_zeroSum`: shift invariance for zero-sum groups.
- `defectAt_append`, `gDefect_append`, `zeroSum_flatten`, `gDefect_flatten`, `defectAt_flatten`:
  atoms placed one after the other: zero-sum, defect = sum of the atoms' defects.
- `gDefect_flip`, `zeroSum_flip`: exchanging sides negates the defect.
- `natAbs_gDefect_le`: `|gDefect g| ≤ (len − 1)·lhsSum g`; `two_natAbs_gDefect_le`:
  `2|gDefect g| ≤ (len − 1)·len·E` when all exponents are `≤ E`.

## 2026-12-06 21:10 UTC — block C (absorber fields by counting), against interface v1 (c5e6c24)

LEAN (`Atoms.lean`, commit 23a76de; the file compiles without errors; `#print axioms` not yet
run for this block):
- `LayoutPre` (all `LayoutOK` fields but parity), `layoutOK_iff`.
- `mem_layoutSizes_iff`, `bank_mem` (bank1/bank2 from one group of defect ±d).
- `count_layoutSizes`, `bank_count` (per-column lower bounds add up), `bank_count_filter`
  (`r · #{k ∈ colKeys : P k} ≤ count d`), `count_ge_of_subperm`, `count_pos_of_mem`.
- `mem_junkSizes`, `junkSizes_le` (`d ≤ (s + len − 1)·E`), `junk_le_of_len_cover`
  (`d ≤ log₂(2n)·2n` from `len` and `cover`), `maxBound_of`, `group_size_le_of_cover`.
- `sum_layoutSizes`, `even_sum_iff` (sum even ⇔ even number of odd terms), `parity_iff`.
- `Layout.setCol`, `colKeys_nodup`, `flatMap_switch`, `layoutOK_parity_switch` (replace one group
  by a rearrangement whose defect has the other parity ⇒ `L` or the switched layout is OK).
- `layoutPre_of_counts` (assembly of all absorber fields from counting hypotheses).

Remark (PAPER): E5's absorber.md says the coin list `{1, 4, …, 7, …}` is complete; it is not
(4 > 1 + 1). A parity switch must leave the coins 1 and 2 in place; `layoutOK_parity_switch`
requires the switched group not to be a bank value.

## RESUME (paused 2026-12-06 ~21:25 UTC on the coordinator's quota pause)

State: `Atoms.lean` at 23a76de compiles, but against interface **v1**. The interface is now v2
(exp/binary-final a6b1c0e: no ghost summand in `layoutSizes`, `Layout = {groups, junk, j, e}`,
`colStart n L k = if n % 4 = 1 ∧ k = L.j then 1 else 0`, `layoutExps` ends with
`[L.e, 2 * L.e]`), and v3 (bank as a chain of levels) is being written by the integration agent.

`WIP_AtomsB.lean.txt` (NOT compiled, never checked): block B, the atoms as `SignedGroup`s with
`_zero`, `_defect`, `_size`, `_exps` lemmas: `gTriG`, `gT1A/B/C` (a, −4a, −5a), `gTri` (u),
`gQuad/B/C/D` (w−2d, d−2w, −(w+2d), −(2w+d)), `quad_choice`, `quad_choice_adjacent` (0, 3d, 4d,
5d), `quad_choice_skip` (2d, 7d, 6d, 9d), `quads_choice`, coin squares (`sq13_size`, `sq14_size`,
`sq14B_size`), `gFive/8/6/10` (0, −8, −6, −10), `d5_exps`, `gNearA/B/C`, `gSix`, `gSixB`,
`gSevenA/B`, `t1_gap_defect`. The defect values were derived by hand (PAPER) and still need the
compiler. It goes between block A and block C of `Atoms.lean`.

Next steps, in order:
1. Port to v2: replace the copied Defs by v2's (lines `namespace` … `layoutSizes` of
   Obligations.lean), drop the copied `LayoutOK`; in block C delete the ghost summand from
   `mem_layoutSizes_iff`, `count_layoutSizes`, `sum_layoutSizes`, `maxBound_of`,
   `layoutOK_parity_switch` (the `T` witness) and `layoutPre_of_counts`. Keep block C independent
   of the `LayoutOK` structure (state results on `layoutSizes`), since v3 changes the bank fields.
2. Compile block B (WIP file) and insert it.
3. Levels lemma (not started): for `lv : List (ℕ × ℕ)` (count, value) with
   `chainOK acc ((c, w) :: lv) := w ≤ acc + 1 ∧ chainOK (acc + c * w) lv`, distinct values,
   `∀ p ∈ lv, p.1 ≤ l.count p.2` and `∀ d ∈ l, d ≤ Σ c·w + 1`, prove
   `∀ d ∈ l, d ≤ 1 + (l.filter (· < d)).sum` (the hypothesis of `complete_of_smaller`).
   Proof plan: take the first level with value ≥ d; the earlier levels are a sub-multiset of
   `l.filter (· < d)` (counts, distinct values) and their sum is ≥ d − 1 by the chain condition.
4. Counting for families: `((List.range k).map f |>.map size).count d = k` when every
   `f i` has size `d` (instances: `gFive8` with 8, `gTri s (2h)` with `2h`).
5. Parity by positions (not started): for a zero-sum group at start `s`,
   `(gDefect g).natAbs % 2 = (number of odd exponents on odd absolute positions) % 2`; sum over
   the layout.
6. Block D (not started): `mem_colKeys`, `colLen_eq_iff`, number of odd `k` in an interval.
