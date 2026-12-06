# binary_pieces — HANDOFF (branch `exp/binary-pieces`, row Lc1 of research/binary_sprint/GRAPH.md)

WIP, paused by the coordinator on 2026-12-06 (quota). Owner of this directory: agent P.

## Compile status of `Families.lean`

LEAN: the file compiles with no error and no warning (third check, 2026-12-06). All 23
`#print axioms` lines at the end of the file print axioms within
`[propext, Classical.choice, Quot.sound]`; no `sorry`.

Check command:
```
export PATH=$HOME/.elan/bin:$PATH; cd /home/user/power-products
lake env lean <ABS>/research/binary_pieces/Families.lean
```

Not yet aligned with X's new toolkit (`Piece.family`, `pieces_omega`) or with E1L's `PIECES.md`
(neither had been read when the work was paused). That alignment is the WIP part.

## What the file contains

Only Mathlib is imported (research files cannot import each other). Namespace
`PowerProducts.BinaryPieces`. For each family:

- a closed-form predicate (linear inequalities, moduli 2, 3, 4, 6 only);
- `…_cases`: predicate ⇒ ∃ index in range, x is one of the group's exponents (the surjective
  direction, the only one `cover_of_surj` needs);
- `…_surj_of`: the same for any list `l` that contains the exponents of every group, so it does
  not depend on how a layout orders or stores its groups;
- a concrete list `…Exps` with `…_surj` and `…_iff`;
- `…_expP`: consumed exponents satisfy `ExpP n x`, the linear form of `mem_expList` without the
  special clause.

| Family | Predicate | Index | Group exponents | Main lemmas |
|---|---|---|---|---|
| T1 | `T1P lo hi x` | odd `a ∈ (lo, hi]` | `3a, a, 2a` | `t1_cases`, `t1_surj_of`, `t1_surj`, `t1_iff`, `t1_oddsIoc_iff`, `t1_expP` |
| T1 minus one triple (interface v2, `a0 = 3b²`) | `T1P' lo hi a0 x` | odd `a ∈ (lo, hi]`, `a ≠ a0` | `3a, a, 2a` | `t1'_cases`, `t1'_surj_of`, `t1'_surj`, `t1'_iff`, `t1'_oddsIoc_iff`, `t1'_expP`, `t1P_iff_t1P'` |
| T2 | `T2P lo hi D x`, needs `D % 4 = 0` (`D = 2h`) | odd `s ∈ (lo, hi]` | `2s + D, s, s + D` | `t2_cases`, `t2_surj_of`, `t2_surj`, `t2_iff`, `t2_expP`, `t2_cases_idx` |
| F ascending | `FP y0 x0 v0 J x`, needs `y0 % 6 = 1`, `x0` odd, `v0 % 4 = 2` | `i < J` | `y0+6i, y0+6i+4, x0+4i, x0+4i+2, v0+4i` | `f_cases`, `f_surj_of`, `f_iff`, `f_expP`, `f_sum`, `fP_iff_runs` |
| F descending (uniform.py) | `FPdesc Y X V J x`, needs also `4J ≤ X + 4` | `i < J` | `Y−6i, Y−6i+4, X−4i, X−4i+2, V−4i` | `fdesc_cases`, `fdesc_surj_of`, `fPdesc_iff` |
| runs | `OddRunP x0 m`, `VRunP v0 m`, `RoughRunP y0 c`, `RunP a d c` | `i < m` | dominoes `dominoExps a P d c`, quads `quadExps a P d B` | `oddRun_dominoes`, `vRun_dominoes`, `roughRun_dominoes4/2`, `…_iff_dominoExps`, `mem_quadExps`, `…_iff_quadExps`, `…_expP` |

`t1P_iff_t1P'`: `T1P lo hi x ↔ T1P' lo hi a0 x ∨ x = a0 ∨ x = 2a0 ∨ x = 3a0` (for the square
gadget). No `≠ 3j` condition appears anywhere. No Nodup or disjointness lemma is proved (not
needed with `cover_of_surj`), except `nodup_oddsIoc`.

## RESUME (precise next steps)

1. `git fetch`, then read `origin/exp/binary-cover:research/binary_cover/Cover.lean` at `dccc111`
   or later. It has `cover_of_surj`, `Piece.ap`, `mem_apCells`, `Piece.family`,
   `mem_familyCells` and the tactic `pieces_omega`. Only the ← direction of membership is needed:
   `P x → x ∈ <family exponent list>`. Compare `Piece.family` / `familyCells` with `t1Exps`,
   `t2Exps`, `fExps`, `dominoExps`, `quadExps` here. If the shapes agree, restate for X's lists:
   - `T1P' lo hi a0 x → x ∈ familyCells …` from `t1'_cases`;
   - `T2P lo hi D x → x ∈ familyCells …` from `t2_cases` (hypothesis `D % 4 = 0`);
   - `FP y0 x0 v0 J x → x ∈ familyCells …` from `f_cases`;
   - the run lemmas from `oddRun_dominoes`, `vRun_dominoes`, `roughRun_dominoes4`,
     `roughRun_dominoes2`, `mem_quadExps`.
   Each should be one line from the `…_cases` lemma, or `pieces_omega`.
2. Read `origin/exp/binary-e1layout:research/binary_e1layout/PIECES.md` when it exists and align:
   (a) the order of exponents inside a group (here T1 `[3a, a, 2a]`, T2 `[2s+D, s, s+D]`,
   F `[y, y+4, x, x+2, v]`, quad `[p, q+d, p+d, q]`); (b) the index ranges (here half-open
   `(lo, hi]` for T1 and T2, `i < J` for F and runs); (c) whether F is ascending or descending.
   The `…_surj_of` lemmas do not depend on (a).
3. Not done; statements for a later agent:
   - 6-groups `{a+2, b+2, c | a, b, c+4}` (two D2 dominoes and one D4 domino): no lemma. Their
     exponents are dominoes of runs, so `oddRun_dominoes` / `vRun_dominoes` /
     `roughRun_dominoes4` give the index. Missing: a list `sixExps` in the shape of the layout
     and `x ∈ the dominoes used → x ∈ sixExps`.
   - Coin squares `{x, x+1, x+3, x+4}` and `{x+7, x+8, x+11, x+12}` (x ≡ 2 mod 4): eight explicit
     exponents, no lemma (plain `List.mem_cons` facts once the layout fixes them).
   - `(oddsIoc lo hi).length = (hi + 1) / 2 - (lo + 1) / 2`: not proved; needed only if the `len`
     field counts through this list.
   - Global coverage (row Lc): `ExpTarget n x → T1P' … x ∨ T2P … x ∨ FP … x ∨ runs … ∨ junk`,
     by `omega` once E1L's endpoints are substituted. All predicates here are linear in `x` and
     in the parameters.
4. Report to main when aligned with X and E1L.

## Attempts and pitfalls

- `omega` is not complete: for "x odd, 3 ∤ x" state `x % 6 = 1 ∨ x % 6 = 5` first.
- A run that ends below N needs the residue of its start, otherwise `x = 2n + 1` or `x = 2n + 2`
  is a counterexample; the `…_expP` lemmas therefore take `x0 % 2 = 1`, `v0 % 4 = 2`,
  `y0 % 2 = 1`.
- `Nat` subtraction in the descending F form is truncated: `fdesc_cases` is false without
  `4J ≤ X + 4` (counterexample `x = 1`); `fPdesc_iff` needs all three bounds.
- Shell commands that contain the word for the version-control tool inside a heredoc are refused
  by the worktree guard; write files with the Write tool and keep one such command per call.
