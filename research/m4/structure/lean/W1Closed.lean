import LayoutW1
import W1Interfaces
import TwinW1
import PowerProducts.M4

/-!
# W1: the layout node closed

Glue between the layout agent's `W1L.layoutW_3198` (pinned copy `LayoutW1.lean`) and
`W1Interfaces.lean`. Compile with `research/m4/structure/lean/mk.sh` (oleans in a scratch dir).
-/

namespace PowerProducts
namespace W1

/-- **I4 closed (room 210).** -/
theorem layoutW_3198 : LayoutW 3198 6180 210 := W1L.layoutW_3198

/-- **W1 with the layout closed**: for `n ≥ 3198`, from the reshape, numerics and balance. -/
theorem w1_3198 (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (c₁ c₂ c₃ : ℕ)
    (hR : ReshapeSpec 6180 tw TB LB) (hN : NumW 6180 c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, 3198 ≤ n → Nonempty (Solution n) :=
  w1_of_parts 3198 6180 c₁ c₂ c₃ tw TB LB layoutW_3198 hR hN hZ

/-- **I4 closed (room 412).** -/
theorem layoutW_5214 : LayoutW 5214 10010 412 := W1L.layoutW_5214

/-- **W1, 412 route, n ≥ 5214**, from the ladder (H3), the twin count, numerics and balance. -/
theorem w1_5214 (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (c₁ c₂ c₃ : ℕ)
    (hP : LadPick 10010 LB) (hT : TwinCount 10010 tw TB LB) (hN : NumW 10010 c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, 5214 ≤ n → Nonempty (Solution n) :=
  w1_of_partsL 5214 10010 c₁ c₂ c₃ tw TB LB layoutW_5214 hP hT hN hZ

/-- **W1, 412 route, M3's target table, constant bounds**: NumW is discharged; what remains is
`t + l ≤ 721`, the ladder with `|Lad| ≤ l`, the twin count `≤ t` and the balance node. -/
theorem w1_5214_m3table (tw : List Quad → ℕ) (t l : ℕ) (htl : t + l ≤ 721)
    (hP : LadPick 10010 (fun _ => l)) (hT : TwinCount 10010 tw (fun _ => t) (fun _ => l))
    (hZ : ZSpecW tw 221 105 93) : ∀ n, 5214 ≤ n → Nonempty (Solution n) :=
  w1_5214 tw _ _ 221 105 93 hP hT
    (numW_const 10010 221 105 93 t l (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; omega)) hZ

/-! ## The 412 route closed modulo the ladder (H3)

For `n ≥ 6698` the M4 theorem applies; for `5214 ≤ n < 6698` the layout has `A ≤ 12821`
(`A_le_of_count`), so `TBq A ≤ 523` (`TBq_le`), and W1 with Stage 1's `twQ` (`TwinCountQ`,
`lemmaZ_q_m3`) closes once `LadPick` holds with `|Lad| ≤ ℓ ≤ 95`. -/

theorem gcF_12822 : gcF 12822 = 1679 := by decide +kernel

/-- `n < 6698 ⇒ A ≤ 12821`. -/
theorem A_le_of_count {n r A : ℕ} (hn : n < 6698) (hr : r = n % 4)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) : A ≤ 12821 := by
  by_contra h
  have hm := gcount_mono r (show 12822 ≤ A by omega)
  have e := gcount_add_coreT r 12822 (by norm_num)
  rw [gadgetCount_eq_gcF (by norm_num), gcF_12822] at e
  have hr4 : r < 4 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := core_vals
  interval_cases r <;> omega

theorem sidKAux_inv (g s : ℕ) : ∀ f k, k * (2 * g + 2) + M4Q.sidF k ≤ s →
    M4W.sidKAux g s f k * (2 * g + 2) + M4Q.sidF (M4W.sidKAux g s f k) ≤ s
  | 0, k, h => by simpa [M4W.sidKAux] using h
  | f + 1, k, h => by
    unfold M4W.sidKAux
    split_ifs with hc
    · exact sidKAux_inv g s f (k + 1) hc
    · exact h

theorem sidK_le {g s s' K : ℕ} (hs : s ≤ s') (h : M4T.sidChk g s' K = true) :
    M4W.sidK g s ≤ K := by
  have hi := sidKAux_inv g s (s + 1) 0 (by simp [M4Q.sidF])
  simp only [M4T.sidChk, decide_eq_true_eq] at h
  by_contra hc
  have h1 := M4T.sidF_mono (show K + 1 ≤ M4W.sidK g s by omega)
  have h2 : (K + 1) * (2 * g + 2) ≤ M4W.sidK g s * (2 * g + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold M4W.sidK at h1 h2
  omega

theorem spanG_mono {A A' : ℕ} (g : ℕ) (h : A ≤ A') : M4W.spanG A g ≤ M4W.spanG A' g := by
  unfold M4W.spanG
  split_ifs
  · omega
  · exact tspan_mono h

/-- The per-`g` side bounds at `spanG 12821`. -/
def kTab (g : ℕ) : ℕ := [65, 50, 49, 49, 49, 49, 49, 49, 48, 48].getD (g - 1) 0

theorem kTab_chk : ∀ g, 1 ≤ g → g ≤ 10 → M4T.sidChk g (M4W.spanG 12821 g) (kTab g) = true := by
  intro g h1 h10
  interval_cases g <;> decide

/-- `TBq A ≤ 523` for `A ≤ 12821`. -/
theorem TBq_le {A : ℕ} (hA : A ≤ 12821) : M4W.TBq A ≤ 523 := by
  unfold M4W.TBq
  have h := M4W.sum10_le_on (k := fun g => M4W.sidK g (M4W.spanG A g)) (k' := kTab)
    (fun g h1 h10 => sidK_le (spanG_mono g hA) (kTab_chk g h1 h10))
  have e : M4I.sum10 kTab = 505 := by decide
  omega

/-- The numeric conditions on `[10010, 12821]` with `TBq` and `|Lad| ≤ 95`. -/
theorem numWU_q (ℓ : ℕ) (hℓ : ℓ ≤ 95) :
    NumWU 10010 12821 221 105 93 M4W.TBq (fun _ => ℓ) := by
  intro A hA hA1
  have hT := TBq_le hA1
  have m6 : 10010 / 6 ≤ A / 6 := Nat.div_le_div_right hA
  have m10 : 10010 / 10 ≤ A / 10 := Nat.div_le_div_right hA
  have m18 : 10010 / 18 ≤ A / 18 := Nat.div_le_div_right hA
  have m32 : 10010 / 32 ≤ A / 32 := Nat.div_le_div_right hA
  have b6 := (roughCount_bound (A / 6)).1
  have b10 := (roughCount_bound (A / 10)).1
  have b18 := (roughCount_bound (A / 18)).1
  have b32 := (roughCount_bound (A / 32)).1
  refine ⟨by omega, by omega, by omega, by omega, by dsimp only; omega⟩

/-- **The 412 route, closed modulo the ladder**: if H3's `LadPick 10010` holds with
`|Lad| ≤ ℓ ≤ 95`, every `n ≥ 5214` has a solution. -/
theorem w1_5214_closed (ℓ : ℕ) (hℓ : ℓ ≤ 95) (hP : LadPick 10010 (fun _ => ℓ)) :
    ∀ n, 5214 ≤ n → Nonempty (Solution n) := by
  intro n hn
  rcases Nat.lt_or_ge n 6698 with h | h
  · have hTQ : TwinCountQ 10010 M4I.twQ M4W.TBq :=
      fun E L A hi Atop kh B SQ LP SQW R1 _ =>
        M4W.twinCountQ E L A hi Atop kh B SQ LP SQW R1 (Nat.zero_le _)
    exact w1_of_partsLU 5214 6698 10010 12821 221 105 93 M4I.twQ M4W.TBq ℓ le_rfl hℓ
      layoutW_5214 hP hTQ (numWU_q ℓ hℓ) (fun n r A hn hr hc => A_le_of_count hn hr hc)
      M4ZQ.lemmaZ_q_m3 n hn h
  · exact power_products_ge_6698 n h

/-- Monotonicity of the room. -/
theorem LayoutW.mono {n₁ A₀ R R' : ℕ} (h : LayoutW n₁ A₀ R) (hR : R' ≤ R) :
    LayoutW n₁ A₀ R' := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, h1, h2, h3⟩ := h n hn
  exact ⟨r, A, gads, Del, Add, Atop, kh, h1, by omega, h3⟩

end W1
end PowerProducts

#print axioms PowerProducts.W1.layoutW_3198
#print axioms PowerProducts.W1.w1_3198
#print axioms PowerProducts.W1.LayoutW.mono
#print axioms PowerProducts.W1.layoutW_5214
#print axioms PowerProducts.W1.w1_5214
#print axioms PowerProducts.W1.w1_5214_m3table

#print axioms PowerProducts.W1.w1_5214_closed
