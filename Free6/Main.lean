import Free6.Spec
import Slide.Main

/-!
# The free-sixes theorem from the specs (agent LF)

* `solution_of_specs6`: for one `n`, the six specs `PackSpec`, `BoardSpec` (slide design, reused),
  `PositionSpec6`, `ParitySpec6`, `CoverSpec6`, `BankSpec6` give `Nonempty (Solution n)` — through
  `solution_of_free6` (`Free6/Balance.lean`) and LN's `solution_of_inventory_unsorted`.
* `free6_theorem`: the same for all `n ≥ n₀`.
* `free6_of_obligations`: from the obligations (each spec proved from the specs before it);
  `CountObl`, `PackObl`, `BoardObl` are the slide design's.

Everything in this file is LEAN (no `sorry`); the theorems are *conditional* on the specs.
-/

namespace PowerProducts.Free6

open PowerProducts PowerProducts.TileFrame PowerProducts.Slide

variable (P : Params)

/-! ## Counts of the inventory -/

theorem length_pairs4 : (pairs4 P).length =
    (if win P = 1 then wLen P / 2 - 1 else wLen P / 2) + P.holePairs.length := by
  unfold pairs4 Vs wPieces
  split_ifs <;> simp [domBottoms]

/-- the number of pairs of difference 4 at hand has the parity of `F + H` -/
theorem pairs4_parity (hpos : Position6 P) (hpar : Parity6 P) :
    ((pairs4 P).length + (P.F + P.H)) % 2 = 0 := by
  have h4 := length_pairs4 P
  have hw := hpos.w
  have hq := hpar.quads
  have hwin : win P = oDom0 P % 2 := rfl
  have hwl : wLen P = P.c + P.h + P.ι - P.zv := rfl
  split_ifs at h4 <;> omega

/-- the fives and the sixes get exactly `F + H` pairs of difference 4 -/
theorem length_d4 (hpos : Position6 P) (hpar : Parity6 P) : (d4 P).length = P.F + P.H := by
  have hp := hpos.pairs
  have hq := pairs4_parity P hpos hpar
  have hr : recuts P = (P.F + P.H - (pairs4 P).length) / 2 := rfl
  have hlen : (d4 P).length =
      min (P.F + P.H) (pairs4 P).length + 2 * min (recuts P) (apA P).length := by
    simp [d4, List.length_flatMap, List.length_take, mul_comm]
  rw [hlen]
  omega

theorem length_fivePairs (hpos : Position6 P) (hpar : Parity6 P) :
    (fivePairs P).length = P.F := by
  rw [fivePairs, List.length_take, length_d4 P hpos hpar]; omega

theorem length_sixPairs (hpos : Position6 P) (hpar : Parity6 P) :
    (sixPairs P).length = P.H := by
  rw [sixPairs, List.length_drop, length_d4 P hpos hpar]; omega

theorem length_sixBlocks (hpos : Position6 P) : (sixBlocks P).length = P.H := by
  have := hpos.blocks
  rw [sixBlocks, List.length_take, List.length_drop]; omega

/-- `#T5 = F` -/
theorem length_T5 (hpos : Position6 P) (hpar : Parity6 P) : (T5 P).length = P.F := by
  rw [T5, Params.fives, length_aFives, length_fivePairs P hpos hpar]

/-- `#T6 = H` -/
theorem length_T6 (hpos : Position6 P) (hpar : Parity6 P) : (T6 P).length = P.H := by
  rw [T6, sixes, List.length_zipWith, length_sixPairs P hpos hpar, length_sixBlocks P hpos]
  omega

/-- `#T3 + F = m` -/
theorem length_T3 (hpos : Position6 P) : (T3 P).length + P.F = P.m := by
  have h1 := hpos.F_lt_a
  have ha : P.a = P.m - P.ι - P.c := rfl
  have hι : P.ι = if P.n % 8 = 2 then 1 else 0 := rfl
  have hc := hpos.c_pos
  have hlen : (T3 P).length = (P.a - P.F - 1) + P.c + (if P.ι = 1 then 1 else 0) + 1 := by
    unfold T3 Params.T3rest Params.aRest Params.cRun
    split_ifs <;> simp [length_aTriples, cTriples] <;> omega
  rw [hlen]
  split_ifs at hι ⊢ <;> omega

/-! ## The free-sixes theorem -/

/-- **One `n`.** The six specs give a solution. -/
theorem solution_of_specs6 (n : ℕ) (hPack : PackSpec n) (hBoard : BoardSpec n)
    (hPos : PositionSpec6 n) (hPar : ParitySpec6 n) (hCov : CoverSpec6 n) (hBank : BankSpec6 n) :
    Nonempty (Solution n) := by
  have c3 : (T3 (params n)).length = classCount (use n) (oddCols (2 * n)) 3 := by
    have h : (T3 (params n)).length + classCount (use n) (oddCols (2 * n)) 1 =
        classCount (use n) (oddCols (2 * n)) 1 + classCount (use n) (oddCols (2 * n)) 3 :=
      length_T3 (params n) hPos
    omega
  have c5 : (T5 (params n)).length = classCount (use n) (oddCols (2 * n)) 1 :=
    length_T5 (params n) hPos hPar
  have c6 : (T6 (params n)).length = classCount (use n) (oddCols (2 * n)) 2 :=
    length_T6 (params n) hPos hPar
  exact solution_of_free6 (params n) (start n) (use n) hPack c3 c5 c6 hBoard hCov
    (params n).pieces_valid (params n).pieces_excess (params_sigma_odd n)
    hBank.1 hBank.2.1 hBank.2.2

/-- **The free-sixes theorem (conditional on the specs).** -/
theorem free6_theorem (hPack : ∀ n, n₀ ≤ n → PackSpec n) (hBoard : ∀ n, n₀ ≤ n → BoardSpec n)
    (hPos : ∀ n, n₀ ≤ n → PositionSpec6 n) (hPar : ∀ n, n₀ ≤ n → ParitySpec6 n)
    (hCov : ∀ n, n₀ ≤ n → CoverSpec6 n) (hBank : ∀ n, n₀ ≤ n → BankSpec6 n) :
    ∀ n, n₀ ≤ n → Nonempty (Solution n) :=
  fun n hn => solution_of_specs6 n (hPack n hn) (hBoard n hn) (hPos n hn) (hPar n hn) (hCov n hn)
    (hBank n hn)

/-- **The free-sixes theorem from the obligations** (`CountObl`, `PackObl`, `BoardObl` are those of
`Slide/Spec.lean`; the other four are in `Free6/Spec.lean`). -/
theorem free6_of_obligations (hCount : CountObl) (hPack : PackObl) (hBoard : BoardObl)
    (hPos : PositionObl6) (hPar : ParityObl6) (hCov : CoverObl6) (hBank : BankObl6) :
    ∀ n, n₀ ≤ n → Nonempty (Solution n) := by
  intro n hn
  have hC := hCount n
  have hP := hPack n hn
  have hPo := hPos n hn hC
  have hPa := hPar n hn hP hPo
  exact solution_of_specs6 n hP (hBoard n hn) hPo hPa (hCov n hn hPo hPa) (hBank n hn hC hPo hPa)

end PowerProducts.Free6
