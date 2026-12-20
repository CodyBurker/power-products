import Slide.Spec
import Slide.Count

/-!
# The slide theorem from the specs (agent LA)

* `solution_of_specs`: for one `n`, the six specs `PackSpec`, `BoardSpec`, `PositionSpec`,
  `ParitySpec`, `CoverSpec`, `BankSpec` give `Nonempty (Solution n)` — through LN's
  `Params.solution_of_slide` (`Slide/Balance.lean`) and `solution_of_inventory_unsorted`.
* `slide_theorem`: the same for all `n ≥ n₀`.
* `slide_of_obligations`: from the obligations of `Slide/Spec.lean` (each spec proved from the
  specs before it).
* `count_spec : CountObl` (LEAN): `CountSpec n` for every `n`, from LC's `count_adjusted`.

Everything in this file is LEAN (no `sorry`); the theorems are *conditional* on the specs.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

namespace Params

variable (P : Params)

/-! ## Counts of the inventory -/

theorem length_pairs4 : P.pairs4.length =
    (if P.win = 1 then P.wLen / 2 - 1 else P.wLen / 2) + P.holePairs.length := by
  unfold pairs4 Vs wPieces
  split_ifs <;> simp [domBottoms]

/-- the fives get exactly `F` pairs -/
theorem length_fivePairs (hpos : Position P) (hpar : Parity P) : P.fivePairs.length = P.F := by
  have h4 := P.length_pairs4
  have hw := hpos.w
  have hp := hpos.pairs
  have hq := hpar.quads
  have hwin : P.win = P.oDom0 % 2 := rfl
  have hwl : P.wLen = P.c + P.h + P.ι - 2 * P.H - P.zv := rfl
  have hr : P.recuts = (P.F - P.pairs4.length) / 2 := rfl
  have hlen : P.fivePairs.length = min P.F P.pairs4.length + 2 * min P.recuts P.apA.length := by
    simp [fivePairs, List.length_flatMap, List.length_take, mul_comm]
  rw [hlen]
  split_ifs at h4 <;> omega

/-- `#T5 = F` -/
theorem length_T5 (hpos : Position P) (hpar : Parity P) : P.T5.length = P.F := by
  rw [T5, fives, length_aFives, P.length_fivePairs hpos hpar]

/-- `#T6 = H` -/
theorem length_T6 : P.T6.length = P.H := by
  unfold T6 sixes
  split_ifs
  · exact length_sixes1 _ _
  · exact length_sixes3 _ _

/-- `#T3 + F = m` -/
theorem length_T3 (hpos : Position P) : P.T3.length + P.F = P.m := by
  have h1 := hpos.F_lt_a
  have ha : P.a = P.m - P.ι - P.c := rfl
  have hι : P.ι = if P.n % 8 = 2 then 1 else 0 := rfl
  have hc := hpos.c_pos
  have hlen : P.T3.length = (P.a - P.F - 1) + P.c + (if P.ι = 1 then 1 else 0) + 1 := by
    unfold T3 T3rest aRest cRun
    split_ifs <;> simp [length_aTriples, cTriples] <;> omega
  rw [hlen]
  split_ifs at hι ⊢ <;> omega

/-! ## The pieces -/

theorem pieces_valid : ∀ p ∈ P.pieces, p.Valid := by
  intro p hp
  unfold pieces at hp
  rcases List.mem_append.1 hp with h | h
  · split_ifs at h
    · rw [List.mem_singleton.1 h]; exact Piece.loose_valid _
    · simp at h
    · rw [List.mem_singleton.1 h]; exact Piece.loose_valid _
  · split_ifs at h
    · rw [List.mem_singleton.1 h]; exact Piece.square_valid _ _
    · simp at h

theorem pieces_excess : (P.pieces.map Piece.excess).sum = 0 := by
  unfold pieces
  split_ifs <;> simp

end Params

/-! ## The slide theorem -/

/-- **One `n`.** The six specs give a solution. -/
theorem solution_of_specs (n : ℕ) (hPack : PackSpec n) (hBoard : BoardSpec n)
    (hPos : PositionSpec n) (hPar : ParitySpec n) (hCov : CoverSpec n) (hBank : BankSpec n) :
    Nonempty (Solution n) := by
  have c3 : (params n).T3.length = classCount (use n) (oddCols (2 * n)) 3 := by
    have h : (params n).T3.length + classCount (use n) (oddCols (2 * n)) 1 =
        classCount (use n) (oddCols (2 * n)) 1 + classCount (use n) (oddCols (2 * n)) 3 :=
      (params n).length_T3 hPos
    omega
  have c5 : (params n).T5.length = classCount (use n) (oddCols (2 * n)) 1 :=
    (params n).length_T5 hPos hPar
  have c6 : (params n).T6.length = classCount (use n) (oddCols (2 * n)) 2 :=
    (params n).length_T6
  exact (params n).solution_of_slide (start n) (use n) hPack c3 c5 c6 hBoard hCov
    (params n).pieces_valid (params n).pieces_excess (params_sigma_odd n)
    hBank.1 hBank.2.1 hBank.2.2

/-- **The slide theorem (conditional on the specs).** -/
theorem slide_theorem (hPack : ∀ n, n₀ ≤ n → PackSpec n) (hBoard : ∀ n, n₀ ≤ n → BoardSpec n)
    (hPos : ∀ n, n₀ ≤ n → PositionSpec n) (hPar : ∀ n, n₀ ≤ n → ParitySpec n)
    (hCov : ∀ n, n₀ ≤ n → CoverSpec n) (hBank : ∀ n, n₀ ≤ n → BankSpec n) :
    ∀ n, n₀ ≤ n → Nonempty (Solution n) :=
  fun n hn => solution_of_specs n (hPack n hn) (hBoard n hn) (hPos n hn) (hPar n hn) (hCov n hn)
    (hBank n hn)

/-- **The slide theorem from the obligations** of `Slide/Spec.lean`. -/
theorem slide_of_obligations (hCount : CountObl) (hPack : PackObl) (hBoard : BoardObl)
    (hPos : PositionObl) (hPar : ParityObl) (hCov : CoverObl) (hBank : BankObl) :
    ∀ n, n₀ ≤ n → Nonempty (Solution n) := by
  intro n hn
  have hC := hCount n
  have hP := hPack n hn
  have hPo := hPos n hn hC
  have hPa := hPar n hn hP hPo
  exact solution_of_specs n hP (hBoard n hn) hPo hPa (hCov n hn hPo hPa) (hBank n hn hC hPo hPa)

/-! ## `CountSpec` holds for every `n` (LEAN) -/

/-- `use n` differs from the height on at most the two columns `1` and `p` -/
theorem countP_use_ne (n : ℕ) :
    (oddCols (2 * n)).countP (fun k => use n k ≠ height (2 * n) k) ≤ 2 := by
  have hnd : (oddCols (2 * n)).Nodup := List.Nodup.filter _ List.nodup_range'
  have h1 := List.nodup_iff_count_le_one.1 hnd 1
  have h2 := List.nodup_iff_count_le_one.1 hnd (sqp n)
  have key := countP_le_add (fun k => decide (use n k ≠ height (2 * n) k))
    (fun k => k == 1) (fun k => k == sqp n) (by
      intro k hk hk1
      simp only [decide_eq_true_eq, ne_eq, beq_eq_false_iff_ne, beq_iff_eq] at hk hk1 ⊢
      by_contra hkp
      apply hk
      unfold use start
      simp [hk1, hkp]) (oddCols (2 * n))
  rw [List.count_eq_countP] at h1 h2
  have e1 : (oddCols (2 * n)).countP (fun k => k == 1) = (oddCols (2 * n)).countP (· == 1) := rfl
  have e2 : (oddCols (2 * n)).countP (fun k => k == sqp n) =
      (oddCols (2 * n)).countP (· == sqp n) := rfl
  omega

/-- **`CountSpec` for every `n`** (LC's Lemma C3, transferred to the usable heights). -/
theorem count_spec : CountObl := by
  intro n
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := count_adjusted (2 * n) 2 (use n) (countP_use_ne n)
  have hm : (params n).m = classCount (use n) (oddCols (2 * n)) 1 +
      classCount (use n) (oddCols (2 * n)) 3 := rfl
  have hF : (params n).F = classCount (use n) (oddCols (2 * n)) 1 := rfl
  have hH : (params n).H = classCount (use n) (oddCols (2 * n)) 2 := rfl
  unfold CountSpec
  rw [hm, hF, hH]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

end PowerProducts.Slide
