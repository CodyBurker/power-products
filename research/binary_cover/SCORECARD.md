# binary_cover — SCORECARD

Role: tooling (exact-cover engine), not a candidate argument of its own.

| Item | Status |
|------|--------|
| 1. generic theorem (`isPermOfRange_of_nodup_mem`, counting version `isPermOfRange_of_cover`) | LEAN |
| 2. pieces layer (`Piece`, `perm_of_pieces`, `isPermOfRange_of_pieces`, `valid_of_pieces`) | LEAN |
| O2 `O2_exactCover` (binary_final interface) | LEAN (`O2_exactCover_proof`) |
| O1 `O1_baseEnum` (binary_final interface) | LEAN (`O1_baseEnum_proof`) |
| 3. ready-made pieces (AP, affine families, binary columns) | open |
| 4. worked example | open |
| 5. README | open |

Essential ideas used: (i) nodup + same members ⇒ permutation; (ii) alternatively length + coverage.
Exceptional cases: none. Constants: none.

Dead ends: none so far.
