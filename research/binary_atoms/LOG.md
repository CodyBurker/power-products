# binary_atoms (agent L1) — LOG

Branch `exp/binary-atoms` (from `exp/elegant-absorber`). File `Atoms.lean`, stated in the
vocabulary of the frozen interface `research/binary_final/Obligations.lean` (exp/binary-final,
c5e6c24): `SignedGroup`, `ZeroSum`, `defectAt`, `gDefect`, `Layout`, `layoutSizes`, `LayoutOK`.
Check: `lake -d /home/user/power-products env lean <ABS>/research/binary_atoms/Atoms.lean`.
Labels: LEAN / PAPER / TESTED / CONJ.

## 2026-12-06 20:45 UTC — block A (calculus)

LEAN (`Atoms.lean`; axioms propext, Classical.choice, Quot.sound):
- `defectAt_add`, `defectAt_shift`: defect at start `s` = `gDefect g + s·sSum g`.
- `defectAt_of_zeroSum`: shift invariance for zero-sum groups.
- `defectAt_append`, `gDefect_append`, `zeroSum_flatten`, `gDefect_flatten`, `defectAt_flatten`:
  atoms placed one after the other: zero-sum, defect = sum of the atoms' defects.
- `gDefect_flip`, `zeroSum_flip`: exchanging sides negates the defect.
- `natAbs_gDefect_le`: `|gDefect g| ≤ (len − 1)·lhsSum g`; `two_natAbs_gDefect_le`:
  `2|gDefect g| ≤ (len − 1)·len·E` when all exponents are `≤ E`.
