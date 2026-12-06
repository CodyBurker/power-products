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

- `M4/TwinW1.lean` (for W1): `TwinCountQ A₀ TB` is W1's `TwinCount` with the extra premise
  `twinlessNB Rest + 91 ≤ |Rest|` (≥ 45 twin pairs), and **`twinCountQ : TwinCountQ 0 TBq`**.
  - `TBq A = 18 + Σ_g sidK g (spanG A g)`, with spanG A 1 = 2A − ⌈A/6⌉ (R1 hulls up to B) and
    tspan A otherwise.
  - Values: `TBq_10010 : TBq 10010 = 482`; 565 at 16121, 654 at 25000.
  - Also `twinless_W1`: `twinlessNB Rest ≤ 18 + Σ|S_g|`, with the hull fits exported, for W1's
    proof of the premise.

## Open

1. W1 must discharge the premise `twinlessNB Rest + 91 ≤ |Rest|` in its composition. Use
   `|Rest| = #gads − 1 − |Lad| − |Fill|` and `twinless_W1` + K-certificates (kChk, TwinGrid);
   this needs `|Fill|` ≈ 50. Margin about 200 at A = 10010 with intervals [10010, 12809] and
   [12810, 16121]; `tb_check.py` gives the numbers for the old one-family span. The certificate
   for the g = 1 family must use span 2A − ⌈A/6⌉ (larger K_1), so recheck.
   Not done here.
2. `twQ` without the premise cannot satisfy W1's `TwinCount` as stated (see LemmaZ4 doc): W1's
   interface should take `TwinCountQ` (or carry the premise).

## Deviations from the report

- No capacity term H. It is replaced by the ≥ 45 twin-pairs condition inside `twQ`, plus (T1).
- Room grid: 47 intervals, not 45.
- Ladder: `NEED ≤ ΣQ + 1`, which removes the NEED = 12179 exception.
