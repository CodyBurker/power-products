import PowerProducts.M4.Interfaces
import PowerProducts.LayoutM3

/-!
# M4 node L0 + E: the layout for `n ≥ 6698` (`M4I.LayoutSpec4`)

As `layout_m3x` / `layout_m3e` (`PowerProducts/LayoutM3.lean`) with the two numeric facts
extended down:
* F7 `A_ge_of_count4`: `n ≥ 6698 ⇒ A ≥ 12810` (one exact count, `gcF 12809 = 1675`);
* G-R `room_all4`: the room `RoomOK` for every `A ≥ 12810`: 47 monotone intervals on
  `[12810, 16121]` (`roomPts4`, from `research/scratch/m3/lean/layoutlow/room_grid.py 12810 16121`;
  the pointwise check fails at 12809), `room_all` (M3) from 16122.
-/

namespace PowerProducts
namespace M4Lay

open M3I M4I

/-- Interval chain with an explicit right end `e`. -/
def roomChkE : List ℕ → ℕ → Bool
  | [], _ => true
  | [a], e => ivOK a e
  | a :: b :: l, e => ivOK a (b - 1) && roomChkE (b :: l) e

theorem roomChkE_sound : ∀ (l : List ℕ) (a e : ℕ), roomChkE (a :: l) e = true →
    ∀ A h, a ≤ A → A ≤ e → 8 * gadgetCount A ≤ h + 16 → h + 8 ≤ 8 * gadgetCount A →
      RoomOK A h := by
  intro l
  induction l with
  | nil =>
    intro a e hc A h haA hA h1 h2
    exact iv_sound hc haA hA h1 h2
  | cons b l ih =>
    intro a e hc A h haA hA h1 h2
    simp only [roomChkE, Bool.and_eq_true] at hc
    by_cases hAb : A < b
    · exact iv_sound hc.1 haA (by omega) h1 h2
    · exact ih b e hc.2 A h (by omega) hA h1 h2

/-- The 47 interval starts on `[12810, 16121]`. -/
def roomPts4 : List ℕ := [12810, 12817, 12825, 12841, 12865, 12897, 12937, 12961, 12993, 13017,
  13033, 13065, 13089, 13129, 13145, 13161, 13185, 13209, 13241, 13273, 13321, 13361, 13409, 13481,
  13561, 13633, 13713, 13777, 13845, 13941, 14045, 14141, 14221, 14309, 14393, 14497, 14593, 14713,
  14817, 14925, 15053, 15181, 15317, 15433, 15601, 15777, 15973]

theorem roomPts4_ok : roomChkE roomPts4 16121 = true := by decide +kernel

/-- **G-R for M4.** The room holds for every `A ≥ 12810`. -/
theorem room_all4 (r A : ℕ) (hA : 12810 ≤ A) : RoomOK A (8 * gcount r A + 4 * coreT r) := by
  rcases Nat.lt_or_ge A 16122 with h | h
  · have e := gcount_add_coreT r A (by omega)
    have ht := coreT_le r
    exact roomChkE_sound _ _ _ roomPts4_ok A _ hA (by omega) (by omega) (by omega)
  · exact room_all r A h

theorem gcF_12809 : gcF 12809 = 1675 := by decide +kernel

/-- **F7 for M4.** `n ≥ 6698 ⇒ A ≥ 12810`. -/
theorem A_ge_of_count4 {n r A : ℕ} (hr : r = n % 4) (hn : 6698 ≤ n)
    (hc : (coreL r).length + (coreR r).length + 4 * gcount r A = n) : 12810 ≤ A := by
  by_contra h
  have hm := gcount_mono r (show A ≤ 12809 by omega)
  have e := gcount_add_coreT r 12809 (by norm_num)
  rw [gadgetCount_eq_gcF (by norm_num), gcF_12809] at e
  have hr4 : r < 4 := by omega
  obtain ⟨c0, c1, c2, c3⟩ := core_vals
  interval_cases r <;> omega

/-- **Node L0 + E of M4: `M4I.LayoutSpec4` holds.** -/
theorem layoutSpec4 : LayoutSpec4 := by
  intro n hn
  have key : ∀ r A, r = n % 4 → (coreL r).length + (coreR r).length + 4 * gcount r A = n →
      LowFacts4 n r A := by
    intro r A hr hc
    have hA := A_ge_of_count4 hr hn hc
    have hh := hi_eq hr hc
    have e := gcount_add_coreT r A (by omega)
    refine ⟨hA, by omega, ?_, ?_⟩
    · rw [hh]; exact room_all4 r A hA
    · rw [hh]; exact hi_upper r A
  set r := n % 4 with hr
  set c := (coreL r).length + (coreR r).length with hcdef
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, hc13⟩ := core_length hr4
  have hcm := (core_length hr4).2.1
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  have hgc : gcount r (selA r G) = G := gcount_selA r G
  obtain ⟨hA0, -, hroom0, -⟩ := key r (selA r G) rfl (by rw [hgc]; exact hnG)
  have hD : 476 ≤ Dbar (2 * n - coreJ r - (selA r G + 5) / 6) := by unfold Dbar; omega
  unfold RoomOK at hroom0
  have e1 : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) =
      selA r G := rfl
  have e2 : coreJ (n % 4) = coreJ r := rfl
  obtain ⟨r', A, gads, Del, Add, Atop, hsw, h⟩ :=
    layout_m3s n (by rw [e1]; omega) (by rw [e1, e2]; omega)
  have h' := h
  dsimp only at h'
  obtain ⟨hr', -, -, -, hlen, -, -, -, -, -, hAddm, -, -, -, hg, -, -, hAN, -, -⟩ := h'
  have hlow := key r' A hr' (by rw [← hg]; exact hlen)
  obtain ⟨kh, hE⟩ := expList_facts (A := A) (N := 2 * n) (j := coreJ r') (Del := Del)
    (by have := hlow.1; omega) hAN
    (fun x hx => ⟨(hAddm x hx).1, (hAddm x hx).2.2.2.1, (hAddm x hx).2.2.2.2⟩) hsw.2
  exact ⟨r', A, gads, Del, Add, Atop, kh, hlow, hsw, hE, h⟩

end M4Lay
end PowerProducts

#print axioms PowerProducts.M4Lay.layoutSpec4
