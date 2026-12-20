import Slide.CoverV

/-!
# The O chain of the slide layout (agent LN, round 7)

The O chain of the frame is `run (sigma N) 2 (nO N)` (`N = 2n`): `σ, σ + 2, …, N − 1`. In the
layout it is cut, in order (LC's `order_O`), into

    fives' s (F) · switch s = sF · aRest s's (a − F − 1) · e (ε) · C-run s′ (c) · R1 · C-run b′ (c)
    · R2 · sixes' O-part (4H, from y0) · R3 · A-run b's (a − F, from bLow) · domino (2)
    · fives' b + 4 (F) · R4 · N − 1 (θ)

`ochain_eq` states this as an **equality of lists** for any `P` with `PosBase P`; `ochain_params`
for `params n`. The free runs are then cut further:

* `r1_split`: R1 ~ its pieces (`r1Pieces`, as dominoes) ++ the hole `p²` (ε) ++ the hole pair
  `{p² − 2, p² + 2}` (`holePairs`);
* `r3_split`: R3 ~ its pieces (`r3Pieces`) ++ the O-part of the window quad (`win = 1`);
* `w_split`: W ~ its pieces (`wPieces`, step 4) ++ the V-part `wStart, wStart + 4` of the window;
* `window_exps`: the window quad's exponents are exactly that O-part ++ V-part.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

namespace Params
variable {P : Params}

/-- the start and the length of the O chain -/
theorem ochain_dims (B : PosBase P) :
    sigma (2 * P.n) = P.σ ∧ 2 * nO (2 * P.n) + P.σ = 2 * P.n + 1 := by
  have hs := B.sig; have hn := B.n4096
  unfold sigma nO
  omega

/-- `N − 1` is the top of the O chain when `θ = 1` -/
theorem top_of_theta (B : PosBase P) (hθ : P.θ = 1) :
    2 * P.n - 1 = P.r4Start + 2 * P.r4Len := by
  have h := (honest_runs B).2.2.1
  omega

/-- **The O chain, cut in layout order.** -/
theorem ochain_eq (B : PosBase P) :
    run (sigma (2 * P.n)) 2 (nO (2 * P.n)) =
      run P.σ 2 P.F ++ [P.sF] ++ run (P.σ + 2 * P.F + 2) 2 (P.a - P.F - 1) ++
      (if P.ε = 1 then [P.e] else []) ++ run P.cS0 2 P.c ++ run P.r1Start 2 P.r1Len ++
      run P.cB0 2 P.c ++ run P.r2Start 2 P.r2Len ++ run P.y0 2 (4 * P.H) ++
      run P.r3Start 2 P.r3Len ++ run P.bLow 2 (P.a - P.F) ++ run P.domStart 2 2 ++
      run (P.domStart + 4) 2 P.F ++ run P.r4Start 2 P.r4Len ++
      (if P.θ = 1 then [2 * P.n - 1] else []) := by
  obtain ⟨hs, hno⟩ := ochain_dims B
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, -⟩ := order_O B
  have p2 := pos_P2 B
  have hsF := (clean B).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he : P.e = P.σ + 2 * P.a := rfl
  have hl := lite B
  have hN : nO (2 * P.n) = P.F + 1 + (P.a - P.F - 1) + P.ε + P.c + P.r1Len + P.c + P.r2Len +
      4 * P.H + P.r3Len + (P.a - P.F) + 2 + P.F + P.r4Len + P.θ := by omega
  rw [hs, hN, singleton_run P.sF 2,
    ite_run (s := P.e) 2 hl.2.2.2.2.1 (fun _ => rfl),
    ite_run (s := P.r4Start + 2 * P.r4Len) 2 hl.2.2.2.2.2.2.1 (top_of_theta B)]
  simp only [run_split]
  iterate 14 (refine congrArg₂ HAppend.hAppend ?_ (run_eq_of ?_))
  all_goals first | rfl | omega

end Params

/-- **The O chain for `params n`**, `n ≥ n₀`. -/
theorem ochain_params {n : ℕ} (hn : n₀ ≤ n) :
    run (sigma (2 * n)) 2 (nO (2 * n)) =
      run (params n).σ 2 (params n).F ++ [(params n).sF] ++
      run ((params n).σ + 2 * (params n).F + 2) 2 ((params n).a - (params n).F - 1) ++
      (if (params n).ε = 1 then [(params n).e] else []) ++ run (params n).cS0 2 (params n).c ++
      run (params n).r1Start 2 (params n).r1Len ++ run (params n).cB0 2 (params n).c ++
      run (params n).r2Start 2 (params n).r2Len ++ run (params n).y0 2 (4 * (params n).H) ++
      run (params n).r3Start 2 (params n).r3Len ++
      run (params n).bLow 2 ((params n).a - (params n).F) ++ run (params n).domStart 2 2 ++
      run ((params n).domStart + 4) 2 (params n).F ++ run (params n).r4Start 2 (params n).r4Len ++
      (if (params n).θ = 1 then [2 * n - 1] else []) :=
  Params.ochain_eq (P := params n) (base_params n (by unfold n₀ at hn; omega))

end PowerProducts.Slide
