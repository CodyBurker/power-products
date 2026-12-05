import PowerProducts.Base
import PowerProducts.RoughSeq

/-!
# The classes of the exponent set below A ((B1) of `research/proof_draft.md` §2)

A number `x ≤ A` is not a base (its gadget's max cell exceeds `A`) iff, writing `x = s·k`
(`s = val (sv x)` smooth, `k` rough) and `m = val (tileOf (sv x)).t4` (the tile's max),
`A / m < k ≤ A / s`. In terms of the rough index `k = rho i`:

  `Φ(⌊A/m⌋) ≤ i < Φ(⌊A/s⌋)`   (`nonbase_iff_index`)

so the class `s·K_s` is `{s · rho i : i ∈ [Φ(A/m), Φ(A/s))}`, an interval of rough indices.
-/

namespace PowerProducts

theorem roughCount_mono {a b : ℕ} (h : a ≤ b) : roughCount a ≤ roughCount b := by
  induction b with
  | zero => simp at h; subst h; rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [roughCount_succ]; exact le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show a = b + 1 by omega]

/-- For a 7-rough `k`: `k ≤ y ↔ Φ(k) ≤ Φ(y)`. -/
theorem rough_le_iff {k y : ℕ} (hk : Nat.Coprime k 210) : k ≤ y ↔ roughCount k ≤ roughCount y := by
  constructor
  · exact roughCount_mono
  · intro h
    by_contra hc
    rw [not_le] at hc
    have h1 : roughCount (y + 1) ≤ roughCount k := roughCount_mono hc
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 := roughCount_succ k'
    rw [if_pos hk] at h2
    have h3 : roughCount y ≤ roughCount k' := roughCount_mono (by omega)
    omega

/-- **Class structure.** For `0 < x`, `x ≤ A` and `A < cellMax x` iff the rough index of `x`
lies in `[Φ(A/m), Φ(A/s))`. -/
theorem nonbase_iff_index {A x : ℕ} (hx : 0 < x) :
    (x ≤ A ∧ A < cellMax x) ↔
      (roughCount (A / V4.val (tileOf (sv x)).t4) ≤ roughCount (rough x) - 1 ∧
        roughCount (rough x) - 1 < roughCount (A / V4.val (sv x))) := by
  have hk := rough_coprime hx
  have hkpos : 0 < roughCount (rough x) := by
    have := roughCount_rho (roughCount (rough x) - 1)
    rw [rho_of_coprime hk] at this; omega
  have e := val_sv_mul_rough hx
  have hs := V4.val_pos (sv x)
  have hm := V4.val_pos (tileOf (sv x)).t4
  have h1 : x ≤ A ↔ rough x ≤ A / V4.val (sv x) := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm, e]
  have h2 : A < cellMax x ↔ ¬ rough x ≤ A / V4.val (tileOf (sv x)).t4 := by
    rw [Nat.le_div_iff_mul_le hm, mul_comm, cellMax]; omega
  rw [h1, h2, rough_le_iff hk, rough_le_iff hk]
  omega

end PowerProducts
