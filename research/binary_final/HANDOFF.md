# binary_final — HANDOFF (branch `exp/binary-final`)

Goal: Lean theorem `∀ n ≥ n0, Nonempty (Solution n)` (n0 = 4096) by the binary design.
Labels: LEAN (file, theorem, axioms only propext/Classical.choice/Quot.sound), PAPER, TESTED, CONJ.

## Files
- `Absorber1D.lean` — E5 copy (verbatim from `exp/elegant-absorber`). LEAN.
- `Binary.lean` — E1 copy (verbatim from `exp/elegant-proof`). LEAN.
- `BinaryFinal.lean` — `Absorber1D.lean` verbatim + Part 5 (new). LEAN, axioms clean:
  - `binary_solution (n) (H : Obligations n) : Nonempty (Solution n)` — conditional theorem at the
    "column groups + extra items" level (`DesignOK`: zeroSum, extraValid, tiling, cover, coin bank,
    maxBound, parity).
  - `complete_of_smaller`, `smaller_of_bank` (coin bank ⇒ complete ordering of defects).
  - family identities + exact defects: `t1A_ok` (a), `t1B_ok` (4a), `tri_ok` (u), `five_ok` (0),
    `quad_ok` (w − 2d), `six_ok` (a − b − c + 10), `cell1_ok`; ghost: `ghost_valid`, `e1_ghost_valid`.
- `Obligations.lean` — FROZEN interface (compiles, no proofs needed beyond a trivial combiner).

## Obligation list (`Obligations.lean`)
| ID | Statement | Kind | Status |
|----|-----------|------|--------|
| O1 `O1_baseEnum` | cells k·2^i (k ∈ colKeys, i < colLen) ++ 2^i (i < colLen n 1) ~ {x ∈ [1,2n] : 4·oddPart x ≤ 2n} | pure arithmetic, construction-independent | OPEN |
| O2 `O2_exactCover` | pieces (nodup + membership predicate), pairwise disjoint, covering ⇒ concatenation ~ target | generic list lemma | OPEN (X's `Cover.lean` likely supplies it) |
| C `Composition` | O1 → LayoutOK n L m t w → Solution n | spine (interface owner = this branch) | IN PROGRESS (follows from `BinaryFinal.binary_solution` + placement lemmas) |
| L.len | each column k: colStart + Σ group lengths = colLen n k; column 1: start1 + #junk = colLen n 1 | counting, construction-specific | OPEN |
| L.ghost | n≡1 (4): j, 3 ∈ colKeys, j ≠ 3, 3j ≤ 2n, 2n < 4·oddPart(3j), |g3| ≤ colLen n 3, ghost sums short by e | arithmetic | OPEN |
| L.zero | every group zero-sum | identities | OPEN (per family: `BinaryFinal` family lemmas / L1's Atoms) |
| L.cover | layoutExps ~ expList n j | exact cover (interval arithmetic + junk bound ≤ L1) | OPEN — the hard one |
| L.bank1/bank2/bank4/bankW/wRange | defects 1, 2 present; ≥ m fours; ≥ t copies of w, 4 < w ≤ 4m+4 | absorber hypotheses (counting) | OPEN |
| L.maxBound | every defect ≤ 4m + 4 + t·w | absorber hypothesis (crude bound) | OPEN |
| L.parity | Σ defects even | absorber hypothesis | OPEN |
| E1 | define `e1Layout n` and prove `∀ n ≥ n0, LayoutOK n (e1Layout n) m t w` | construction | OPEN |

Defect conventions: `gDefect g = Σ_right pos·e − Σ_left pos·e` from position 0; for a zero-sum
group it is independent of the start position. Junk cell at position i with exponent e has size i·e.

## Check commands
```
export PATH=$HOME/.elan/bin:$PATH; cd /home/user/power-products
lake env lean <ABS>/research/binary_final/Obligations.lean
lake env lean <ABS>/research/binary_final/BinaryFinal.lean   # prints #print axioms
```

## Next (this branch)
1. Prove `Composition` (placement lemmas: cells of `placeAt`, shift invariance of defects, ghost
   item, n≡2 column-1 start) by reducing to `BinaryFinal.binary_solution`.
2. PAPER proofs of the E1 obligations in `PROOF.md`.
