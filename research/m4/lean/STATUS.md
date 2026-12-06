# research/m4/lean — STATUS (stage 1 of M4: zero-sum quads)

Branch `m4/lean`. To build one module: `research/m4/lean/mk.sh <Name>` (compiles
`M4/<Name>.lean` against the main checkout's built library; outputs go to `.build/`). Never run
`lake build`. Python: `/home/user/power-products/.venv/bin/python`.

## Proven (standard axioms only, no sorry)

- `M4/Quads.lean`: generic quad lemmas. These are `weak_sidon`, `noquad_sum_bound`,
  `hull_noquad_bound`, `quad_extract`, `noQuad_of_noQuadL` and `cancel_quads`.
- `M4/Interfaces.lean`: the M4 specs and `twQ`, plus `m4_of_specs` (n ≥ 6698 from
  Layout/X/Twin/TwQ/Z). `ZSpecW` is copied verbatim from W1 (m4/structure).
- `M4/Ladder.lean`: `ladderSpec4`.
- `M4/Twin.lean`: `twinSpec4`. (T1)/(T2) need one interval on [12810, 16121].
- `M4/TwQ.lean`: `twQSpec`, `quadRem_spec`.
- `M4/Layout.lean`: `layoutSpec4` (47 room intervals).
- `M4/XSpec.lean`: `xSpec4`.
- `M4/LemmaZ4.lean`: `lemmaZ_q c₁ c₂ c₃ (hTg : TargetSpecT c₁ c₂ c₃) (22 ≤ c₁) (21 ≤ c₂) (21 ≤ c₃) :
  ZSpecW twQ c₁ c₂ c₃` and `lemmaZ_q_m3 : ZSpecW twQ 221 105 93`. Also generic: `shape_extract`,
  `lift_shapes`, `oddNB_in_QL`, `quad_of_shapes`, `gad_split4`.
- `M4/Main.lean`: **`power_products_ge_6698 (n) (hn : 6698 ≤ n) : Nonempty (Solution n)`**.
  Axioms: propext, Classical.choice, Quot.sound.

## Open / in progress

1. TwinCountQ for W1 at A₀ = 10010 (coordinator's priority 2). W1's `TwinCount A₀ tw TB`
   cannot hold for `tw = twQ` as stated: `twQ` uses quads only when `Rest` has ≥ 45 twin pairs
   (`twinlessNB Rest + 91 ≤ |Rest|`). This is unavoidable in Z: if the quads outnumber the
   gadget pair-pairs, up to 45 leftover non-AB key pairs need twin pairs. TwinCount's hypotheses
   give no lower bound on `|Rest|`. Plan: prove, under TwinCount's hypotheses,
   (a) `twinlessNB Rest ≤ TB0 A`, where TB0 = 20 + Σ_g K_g(tspan A); and
   (b) `twinlessNB Rest + 91 ≤ |Rest| → twQ Rest ≤ TB A`, where
       TB A = 20 + Σ_g sid(g, tspan A) (470 at A = 10010, 549 at 16000).
   W1's composition must then supply the premise from the gadget count:
   |Rest| = #gads − 1 − |Lad| − |Fill|. At 10010: ΣK = 864, gcF = 1305, margin 217 with |Fill| = 50.
   Script: `tb_check.py`. For R1 (re-cut gap-1 squares): the g = 1 family. Ordered disjoint
   hulls are given; the hull fit in [⌈A/6⌉, Atop] and admissibility must come from L-cells
   (GSet). Allow ≤ 2 irregular R1 squares (kh/Atop crossings) in the constant 20.

## Deviations from the report

- No capacity term H. It is replaced by the ≥ 45 twin-pairs condition inside `twQ`, plus (T1).
- Room grid: 47 intervals, not 45.
- Ladder: `NEED ≤ ΣQ + 1`, which removes the NEED = 12179 exception.
