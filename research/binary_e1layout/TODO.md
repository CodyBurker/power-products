# TODO — research/binary_e1layout (branch exp/binary-e1layout)

## RESUME (written 2026-12-06 ~20:55 UTC, session paused for quota)

State: `PIECES.md` (closed-form piece table, interface v2 + chain-bank ordering) and `pieces.py`
(validator; `python3 pieces.py LO HI [STEP] [nocmp]`) are pushed. No Lean yet.

Next steps, in order:
1. `E1Partition.lean`: copy the `Defs` of `research/binary_final/Obligations.lean` (v2) and the
   `Partition` structure of `PartitionPart.lean`; define the parameters of PIECES.md §1 as `def`s
   in `n` (take `needT needQ needF needH` from L2's `demandE1`, exp/binary-residues, or as
   `((colKeys n).flatMap (demandE1 n)).count 3` etc.), then
   `e1Groups n = T1 ++ T2 ++ F ++ H ++ (Qall n).take needQ` with every family a
   `(List.range c).map (fun i => [...])` of affine formulas (PIECES.md §3, §4), `e1Junk n`,
   `e1Partition n : Partition := ⟨e1Groups n, demandE1 n, e1Junk n, jOf n, eOf n⟩`.
   Parity switch: `e1GroupsWith (sw : Bool)`, `sw := decide (¬ Even (sizes with sw = false).sum)`.
2. `zero`: one lemma per family (`simp [ZeroSum, lhsSum, rhsSum]; omega`); pool quads `dq p q d`
   are zero-sum for all p, q, d, so `Qall` needs no arithmetic at all.
3. Supply counts: lengths of the family lists (`List.length_map`, `List.length_range`):
   #3 = (nT1 − g) + t2 = needT (needs `nT1 − g ≤ needT`), #5 = needF, #6 = needH,
   #4 = needQ (needs `needQ ≤ |Qall|`, PIECES.md §6) ⇒ `sizesMatch` given L2's census.
4. `E1Cover.lean`: surjectivity statements per piece (X's `cover_of_surj`, exp/binary-cover):
   for each row of PIECES.md §3/§4 "predicate x → x ∈ exponents of that family", plus the global
   case split "x ∈ expList n j → one of the predicates" (interval + residue arithmetic).
5. Bank (v3 chain, A's interface): defects of T1 (a), T2 (2h), F (−8), coins (1, 2),
   block quads (4) are closed forms; inequalities from M1 (exp/binary-math).

Difficulty estimates: zero — easy; supply counts 3/5/6 — easy; per-family surjectivity — easy to
medium (P's `Families.lean`); global case split — medium (omega-heavy, ~15 intervals);
`needQ ≤ |Qall|` + column-1 `len` (one counting identity, PIECES.md §6) — HARD (needs
|expList| = n, L2's census and all run counts); inequalities of §6 — medium (need bounds on the
demand counts); parity — easy with the switch; maxBound — medium.
