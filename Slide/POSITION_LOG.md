# Slide/Position.lean — position inequalities of the slide design (agent LC)

Status: **LEAN**. `lake build Slide.Position` takes about 20 s. Every theorem below has
`#print axioms` = `[propext, Classical.choice, Quot.sound]`, and the file contains no
sorry/admit/native_decide. It imports `Slide.Count` and `Slide.Spec`.
Threshold: **n ≥ 4096** (N ≥ 8192), as G's §4 says. Every row holds there with margin, so there
is no weakening.

## Obligations of `Slide/Spec.lean`

| claim | Lean |
|---|---|
| PositionObl (c_pos, F_lt_a, r2, r3, r4, w, sq, pairs) | `position_obl : PositionObl` |
| BankObl (K ≥ 2, \|κ\| ≤ 10K, M ≤ 10K + c\|κ\|) | `bank_obl : BankObl` |

Neither uses its `CountSpec`/`PositionSpec`/`ParitySpec` hypotheses. The counts come from
`params_counts`, which needs no hypothesis.

## Method (why it is fast)

* `PosBase P` is a structure that holds the closed forms of σ, τ, the C3 bounds, log₂ and the facts
  on p. `base_params n : 4096 ≤ n → Base (params n)`. Every other theorem is stated for an
  arbitrary `P` with `B : Base P` (namespace `Params`), so `params n` is never unfolded inside
  `omega`. Unfolding it is what caused the earlier OOM.
* `lite` holds the linear facts on σ, τ, plus flags ≤ 1, with no `mod`. `par` says σ and τ are
  odd. `lin` holds the counts, linear in `tl`. `clean` holds every definition of `Layout` as an
  exact linear equation, with each truncated subtraction shown to be honest.
* The inequalities P1–P7 are proved by `linarith` from lite, lin and clean. `omega` is used only
  for small parity and division steps, with few facts each.

## Claim → Lean name (namespace `PowerProducts.Slide`, `Params.*` take `B : Base P`)

| claim (G PROOF.md / RV) | Lean |
|---|---|
| 8192·(log₂N − 12) ≤ N | `log_sub12` |
| `use n` ≠ height on ≤ 2 columns | `pos_countP_use_ne` |
| odd count moves ≤ j | `classCount_odd`, `oddCount_diff` |
| C3 for `params n` (F, H, m two-sided) | `params_counts` |
| Base facts for n ≥ 4096 | `base_params` |
| S, c, a honest | `Params.honest_S`, `honest_c`, `honest_a`, `clean` |
| P1: c ≥ 2p+3, c ≥ 2⌊√n⌋+1, n ≤ 16c, c ≥ 96 | `Params.pos_P1` |
| P2: F + 1 ≤ a (RV G1: a − F ≥ 1) | `Params.pos_P2` |
| P3: F ≥ 2 | `Params.pos_P3` |
| P4: r2Start + 400 ≤ y0 | `Params.pos_P4` |
| P5: r3Start + 608 ≤ bLow | `Params.pos_P5` |
| R4: r4Start + 2θ + 400 ≤ N + 1 | `Params.pos_r4` |
| P6: 2H + 3 ≤ c + h + ι | `Params.pos_P6` |
| P7: \|R4\| ≥ 2F − \|W\| + 3 (doubled form) | `Params.pos_P7` |
| r2Len, r3Len, r4Len, wLen honest; r2Len ≥ 200, r3Len ≥ 304, r4Len ≥ 200 | `Params.honest_runs` |
| vF, domStart honest; cB0 = cS0 + 4(c+h+ι) (κ) | `Params.honest_misc` |
| O chain, 13 blocks in order | `Params.order_O` |
| V chain, 6 blocks in order | `Params.order_V` |
| square in R1: r1Start < p² ≤ top − 2, r1Start + 2·holeOff = p², 3 ≤ p, 16p ≤ N | `Params.square_mem_R1` |
| apA.length ≥ ⌊r2Len/4⌋ + ⌊(r3Len/2−2)/2⌋ + ⌊r4Len/4⌋ | `Params.apA_length_ge` |
| 2·recuts ≤ F; \|bank\| = \|apA\| − recuts | `Params.recuts_le`, `Params.bank_length` |
| F ≤ pairs4.length + 2·apA.length | `Params.pairs_enough` |
| K ≥ 2, 4(c+h+ι) ≤ 10K, 6n ≤ 10K + 4c(c+h+ι) | `Params.bank_numeric` |

## Notes on Layout

* The re-cuts take `apA.take recuts`, which are the lowest AP quads (from R1/R2 first), not the
  top of R4 as in G's §5.4. P7 is therefore not what the construction needs. What it does need
  is `recuts ≤ apA.length`, and that follows from `recuts_le` and `pairs_enough`.
* No definition in `Layout` was found wrong. Every truncated subtraction is honest for n ≥ 4096.
