import Slide.Position

/-!
# The V chain of the slide layout (agent LN, round 7)

The V chain of the frame is `run (vzero N) 4 (nV N)` (`N = 2n`; `frameExps_perm_chains`). In the
layout it is cut, in order, into

    A-run v's (aRest: a − F − 1) · v of the switch (vF) · fives' v's (F) · 2e (ε)
    · sixes' V-part (2H, from x0 = y0 + 1 + 2·t6) · W (wLen) · z (zv) · C-run v′ (c) · N − 2 (ι)

`vchain_eq` states this as an **equality of lists** for any `P` with LC's `PosBase P`, and
`vchain_params` for `params n`, `n ≥ n₀`. Only LC's honesty lemmas `clean`, `honest_runs`,
`order_V`, `pos_P2`, `flags` and the `PosBase` fields `sig`, `tau` are used.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-- a singleton-or-empty as a run of length `l ≤ 1` -/
theorem ite_run {x s l : ℕ} (d : ℕ) (hl : l ≤ 1) (h : l = 1 → x = s) :
    (if l = 1 then [x] else []) = run s d l := by
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · simp [run]
  · simp [run, h rfl]

theorem run_eq_of {a b d l : ℕ} (h : a = b) : run a d l = run b d l := by rw [h]

theorem singleton_run (x d : ℕ) : [x] = run x d 1 := by simp [run]

namespace Params
variable {P : Params}

/-- `z` lies on the V chain (just above W) when `zv = 1` -/
theorem z_of_zv (hz : P.zv = 1) : P.z = P.wStart + 4 * P.wLen := by
  have hf := (flags P).2.2
  have hθ : P.θ = 0 := by omega
  unfold Params.z; simp [hθ]

/-- the top of the V chain `N − 2 = 2τ` when `ι = 1` (`n ≡ 2 mod 8`) -/
theorem top_of_iota (B : PosBase P) (hι : P.ι = 1) : 2 * P.n - 2 = 2 * P.τ := by
  have hf := (flags P).2.1
  have h8 : P.n % 8 = 2 := by omega
  have ht := B.tau
  omega

/-- the start and the length of the V chain -/
theorem vchain_dims (B : PosBase P) :
    vzero (2 * P.n) = 2 * P.σ ∧ 4 * nV (2 * P.n) + 2 * P.σ = 2 * P.τ + 4 := by
  have hs := B.sig; have ht := B.tau; have hn := B.n4096
  unfold vzero nV
  omega

/-- the C-run `v′` starts right above W and `z` -/
theorem cv_start (B : PosBase P) : P.cS0 + P.cB0 = P.wStart + 4 * (P.wLen + P.zv) := by
  obtain ⟨c1, c2, c3, c4, -, -, c7, c8, -, -, -, -, -, c14, -, -⟩ := clean B
  obtain ⟨-, -, -, h4, -⟩ := honest_runs B
  omega

/-- the sixes' V-part starts at `x0 = y0 + 1 + 2·t6` (`y0 + 1` for `t6 = 0`, `y0 + 3` for `t6 = 1`) -/
theorem x0_eq (B : PosBase P) : P.x0 = P.y0 + 1 + 2 * P.t6 := (clean B).2.2.2.2.2.1.symm

/-- **The V chain, cut in layout order.** -/
theorem vchain_eq (B : PosBase P) :
    run (vzero (2 * P.n)) 4 (nV (2 * P.n)) =
      run (2 * P.σ) 4 (P.a - P.F - 1) ++ [P.vF] ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.F ++
      (if P.ε = 1 then [2 * P.e] else []) ++ run P.x0 4 (2 * P.H) ++ run P.wStart 4 P.wLen ++
      (if P.zv = 1 then [P.z] else []) ++ run (P.cS0 + P.cB0) 4 P.c ++
      (if P.ι = 1 then [2 * P.n - 2] else []) := by
  obtain ⟨hv, hnv⟩ := vchain_dims B
  obtain ⟨o1, o2, o3⟩ := order_V B
  have p2 := pos_P2 B
  have hvF : P.vF = 2 * P.σ + 4 * (P.a - P.F - 1) := rfl
  have he : P.e = P.σ + 2 * P.a := rfl
  have hcv := cv_start B
  have hl := lite B
  have hN : nV (2 * P.n) =
      (P.a - P.F - 1) + 1 + P.F + P.ε + 2 * P.H + P.wLen + P.zv + P.c + P.ι := by omega
  rw [hv, hN, singleton_run P.vF 4,
    ite_run (s := 2 * P.e) 4 hl.2.2.2.2.1 (fun _ => rfl),
    ite_run (s := P.wStart + 4 * P.wLen) 4 hl.2.2.2.2.2.2.2.1 z_of_zv,
    ite_run (s := P.cS0 + P.cB0 + 4 * P.c) 4 hl.2.2.2.2.2.1
      (fun h => by rw [top_of_iota B h]; omega)]
  simp only [run_split]
  iterate 8 (refine congrArg₂ HAppend.hAppend ?_ (run_eq_of ?_))
  all_goals first | rfl | omega

end Params

/-- **The V chain for `params n`**, `n ≥ n₀`. -/
theorem vchain_params {n : ℕ} (hn : n₀ ≤ n) :
    run (vzero (2 * n)) 4 (nV (2 * n)) =
      run (2 * (params n).σ) 4 ((params n).a - (params n).F - 1) ++ [(params n).vF] ++
      run (2 * (params n).σ + 4 * ((params n).a - (params n).F)) 4 (params n).F ++
      (if (params n).ε = 1 then [2 * (params n).e] else []) ++
      run (params n).x0 4 (2 * (params n).H) ++ run (params n).wStart 4 (params n).wLen ++
      (if (params n).zv = 1 then [(params n).z] else []) ++
      run ((params n).cS0 + (params n).cB0) 4 (params n).c ++
      (if (params n).ι = 1 then [2 * n - 2] else []) :=
  Params.vchain_eq (P := params n) (base_params n (by unfold n₀ at hn; omega))

end PowerProducts.Slide
