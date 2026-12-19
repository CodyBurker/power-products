import PowerProducts.TwinlessLag
import PowerProducts.LayoutLow
import PowerProducts.M3Interfaces

/-!
# Nodes G-T and F-(T): condition (T) for every `A ≥ 16122` (`M3I.TwinLowSpec`, `M3I.TwinHighSpec`)

Library module (moved from `research/scratch/m3/lean/TwinGrid.lean` on 2026-12-06).

`research/m3_proof.md` §4.1 (T): `Σ_{g=1}^{10} k_g + 19 + n̄sq(hi − ⌈A/6⌉) + 3 ≤ Σ_{v=6,10,18} (Φ(⌊A/v⌋) − 2)`
for all hull counts `k_g` (`M3I.HullFit g ⌈A/6⌉ Atop k_g`), stated as `M3I.TwinIneq A hi Atop`
(`PowerProducts/M3Interfaces.lean`), under `100000 hi ≤ 107346 A + 34200000` (F5, L3) and
`Atop ≤ A + 100`.

* `hullFit_le_of_chk` — exact greedy bound (audit R5): `k_g ≤ K` from one kernel-evaluable
  inequality `s < (K+1)(2g+2) + excAux … (K+1) N 0 0`. The rank lemma the audit asks for is
  `exact_twinless_bound` (`PowerProducts/TwinlessLag.lean`): `excAux` truncated at `N` is a lower
  bound of `Σ_{i≤K} (a_i − g − 1)` (`a_i` the admissible values in increasing order), equal to it for
  `N ≥ a_K − g`; the data below use `N = a_K − g`, so the check is the greedy `K_g`.
* `twinLowSpec : M3I.TwinLowSpec` — 4 monotone intervals `[16122,16183]`, `[16184,16279]`,
  `[16280,16493]`, `[16494,16817]` (the document's, §4.2), `decide +kernel`.
* `hullFit_lin` — closed form without square roots: from the lag bound `twinless_D_lag`
  (`105 k² − β_g k ≤ d_g s`) and `(k − u_g)² ≥ 0`: `k (210 u_g − β_g) ≤ d_g s + 105 u_g²`, with fixed
  `u = (165, 163, 161, 159, 157, 152, 82, 64, 36, 20)`. This is linear in `s`, so (T) becomes a linear
  inequality in `A` (slope `0.0365 > 0`, threshold `16864` after removing all floors).
* `twinHighSpec : M3I.TwinHighSpec` — one exact interval `[16818, 16899]`, then the linear closed form
  for `A ≥ 16900` (`linarith`). No regimes: `nsqBarI` is the regime-1 bound, valid for all NEED.
* `twinSpec : M3I.TwinSpec` — (T) for every `A ≥ 16122` (`M3I.twinSpec_of`).
Scripts (in `research/scratch/m3/lean/lt/`): `twin_grid_l3.py` (intervals), `twin_lean_data.py`
(K, N, u), `closed_T.py` (u, A1).
-/

namespace PowerProducts

/-- `span(A) = A + 101 − ⌈A/6⌉`. -/
def tspan (A : ℕ) : ℕ := A + 101 - (A + 5) / 6

theorem tspan_mono {A B : ℕ} (h : A ≤ B) : tspan A ≤ tspan B := by
  unfold tspan
  have := Nat.div_le_div_right (c := 6) (show A + 5 ≤ B + 5 by omega)
  have : (B + 5) / 6 - (A + 5) / 6 ≤ B - A := by omega
  omega

/-- The hull window: `Atop + 1 ≤ ⌈A/6⌉ + span A`. -/
theorem atop_le_span {A Atop : ℕ} (h : Atop ≤ A + 100) : Atop + 1 ≤ (A + 5) / 6 + tspan A := by
  unfold tspan; omega

/-- The certificate "no `K + 1` hulls fit into a window of `s`" (greedy, truncated at `N`). -/
def kChk (g s K N : ℕ) : Bool :=
  decide (s < (K + 1) * (2 * g + 2) +
    excAux (fun x => (maskD g).testBit (x % 210)) (g + 1) (K + 1) N 0 0)

/-- **Exact greedy bound** for `HullFit`. -/
theorem hullFit_le_of_chk {g lo hi k s K N : ℕ} (h1 : 1 ≤ g) (h10 : g ≤ 10)
    (hf : M3I.HullFit g lo hi k) (hs : hi + 1 ≤ lo + s) (h : kChk g s K N = true) : k ≤ K := by
  obtain ⟨T, hlen, hp, hin, hnd, hq⟩ := hf
  by_contra hcon
  obtain ⟨t, ht⟩ : ∃ t, t ∈ T := List.exists_mem_of_ne_nil T (by
    rintro rfl; simp at hlen; omega)
  have hlo := hin t ht
  have := twinless_D_exact g h1 h10 lo hi T (by omega) hp hin hnd hq (K + 1) (by omega) N
  simp only [kChk, decide_eq_true_eq] at h
  omega

/-- The 10-term sum of the interface. -/
theorem sum_range'_ten (k : ℕ → ℕ) :
    ((List.range' 1 10).map k).sum = k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 + k 8 + k 9 + k 10 := by
  simp [List.range', List.sum_cons]; ring

/-- One (T) interval `[a, b]` with the L3 bound for `hi`: `K`, `N` per `g = 1..10`. -/
def tivOK (a b : ℕ) (K N : List ℕ) : Bool :=
  decide (a ≤ b) && decide (K.length = 10) &&
    (List.range 10).all (fun i => kChk (i + 1) (tspan b) (K.getD i 0) (N.getD i 0)) &&
    decide (K.sum + 19 + M3I.nsqBarI ((107346 * b + 34200000) / 100000 - (a + 5) / 6) + 3 + 6 ≤
      phiIE (a / 6) + phiIE (a / 10) + phiIE (a / 18))

theorem sum_le_of_getD (k : ℕ → ℕ) (K : List ℕ) (hK : K.length = 10)
    (h : ∀ g, 1 ≤ g → g ≤ 10 → k g ≤ K.getD (g - 1) 0) :
    ((List.range' 1 10).map k).sum ≤ K.sum := by
  rw [sum_range'_ten]
  match K, hK with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9], _ =>
    have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    have := h 6; have := h 7; have := h 8; have := h 9; have := h 10
    simp_all
    omega

/-- **Soundness of one interval**: (T) for every `A ∈ [a, b]`. -/
theorem tiv_sound {a b : ℕ} {K N : List ℕ} (h : tivOK a b K N = true) (A hi Atop : ℕ)
    (haA : a ≤ A) (hAb : A ≤ b) (hhi : 100000 * hi ≤ 107346 * A + 34200000)
    (hAt : Atop ≤ A + 100) : M3I.TwinIneq A hi Atop := by
  simp only [tivOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hab, hlen⟩, hk⟩, hnum⟩ := h
  intro k hkf
  have hsum := sum_le_of_getD k K hlen (fun g h1 h10 => by
    have hc := hk (g - 1) (by omega)
    rw [show g - 1 + 1 = g by omega] at hc
    exact hullFit_le_of_chk h1 h10 (hkf g h1 h10)
      ((atop_le_span hAt).trans (Nat.add_le_add_left (tspan_mono hAb) _)) hc)
  have h6 : (a + 5) / 6 ≤ (A + 5) / 6 := Nat.div_le_div_right (by omega)
  have hhi' : hi ≤ (107346 * b + 34200000) / 100000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 107346 * A ≤ 107346 * b := Nat.mul_le_mul_left _ hAb
    omega
  have hn := M3I.nsqBarI_mono (show hi - (A + 5) / 6 ≤
    (107346 * b + 34200000) / 100000 - (a + 5) / 6 by omega)
  have r6 := roughCount_mono (Nat.div_le_div_right (c := 6) haA)
  have r10 := roughCount_mono (Nat.div_le_div_right (c := 10) haA)
  have r18 := roughCount_mono (Nat.div_le_div_right (c := 18) haA)
  rw [phiIE_eq, phiIE_eq, phiIE_eq] at hnum
  omega

/-! The (T) grid on `[16122, 16817]`: the document's four intervals (§4.2), with `K_g = K_g(span b)`
and the truncation `N_g = a_{K_g} − g` (`lt/twin_lean_data.py`). -/

theorem tiv1 : tivOK 16122 16183 [161, 159, 157, 155, 153, 145, 73, 57, 32, 19]
    [162, 160, 158, 156, 154, 162, 325, 414, 820, 1448] = true := by decide +kernel

theorem tiv2 : tivOK 16184 16279 [161, 159, 157, 156, 154, 146, 73, 57, 32, 19]
    [162, 160, 158, 157, 155, 163, 325, 414, 820, 1448] = true := by decide +kernel

theorem tiv3 : tivOK 16280 16493 [162, 160, 159, 157, 155, 147, 74, 58, 32, 19]
    [163, 161, 160, 158, 156, 164, 326, 422, 820, 1448] = true := by decide +kernel

theorem tiv4 : tivOK 16494 16817 [164, 162, 160, 158, 156, 148, 74, 58, 32, 19]
    [165, 163, 161, 159, 157, 165, 326, 422, 820, 1448] = true := by decide +kernel

/-- **G-T: `M3I.TwinLowSpec`** ((T) on `[16122, 16817]` with the exact greedy bound). -/
theorem twinLowSpec : M3I.TwinLowSpec := by
  intro A hi Atop h1 h2 hhi hAt
  rcases Nat.lt_or_ge A 16184 with h | h
  · exact tiv_sound tiv1 A hi Atop h1 (by omega) hhi hAt
  rcases Nat.lt_or_ge A 16280 with h' | h'
  · exact tiv_sound tiv2 A hi Atop h (by omega) hhi hAt
  rcases Nat.lt_or_ge A 16494 with h'' | h''
  · exact tiv_sound tiv3 A hi Atop h' (by omega) hhi hAt
  · exact tiv_sound tiv4 A hi Atop h'' h2 hhi hAt

/-! ## Closed form for `A ≥ 16900` (no square root) -/

/-- The tangent points `u_g`. -/
def uG : ℕ → ℕ
  | 1 => 165 | 2 => 163 | 3 => 161 | 4 => 159 | 5 => 157 | 6 => 152 | 7 => 82 | 8 => 64
  | 9 => 36 | 10 => 20 | _ => 0

/-- `210 u_g − β_g`. -/
def denG : ℕ → ℕ
  | 1 => 35385 | 2 => 35385 | 3 => 35385 | 4 => 35385 | 5 => 35385 | 6 => 33826 | 7 => 16776
  | 8 => 13162 | 9 => 7242 | 10 => 4164 | _ => 0

theorem denG_eq : ∀ g ∈ List.range' 1 10,
    denG g + dG g + EG g = 210 * uG g + 105 + 2 * dG g * (g + 1) := by decide

/-- **Linear twinless bound**: `k (210 u_g − β_g) ≤ d_g s + 105 u_g²` (lag bound + `(k − u_g)² ≥ 0`). -/
theorem hullFit_lin {g lo hi k s : ℕ} (h1 : 1 ≤ g) (h10 : g ≤ 10)
    (hf : M3I.HullFit g lo hi k) (hs : hi + 1 ≤ lo + s) :
    k * denG g ≤ dG g * s + 105 * (uG g * uG g) := by
  obtain ⟨T, hlen, hp, hin, hnd, hq⟩ := hf
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0; simp
  obtain ⟨t, ht⟩ : ∃ t, t ∈ T := List.exists_mem_of_ne_nil T (by
    rintro rfl; simp at hlen; omega)
  have hlo := hin t ht
  have hL := twinless_D_lag g h1 h10 lo hi T (by omega) hp hin hnd hq k (by omega)
  have he := denG_eq g (by rw [List.mem_range'_1]; omega)
  generalize dG g = D at hL he ⊢
  generalize EG g = E at hL he ⊢
  generalize uG g = U at he ⊢
  generalize denG g = M at he ⊢
  have hd : D * (hi + 1) ≤ D * lo + D * s := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hs
  have hsq : 2 * U * k ≤ k * k + U * U := by nlinarith [sq_nonneg ((k : ℤ) - U)]
  have hke : k * M + k * D + k * E = 210 * (U * k) + 105 * k + 2 * k * D * (g + 1) := by
    calc k * M + k * D + k * E = k * (M + D + E) := by ring
      _ = k * (210 * U + 105 + 2 * D * (g + 1)) := by rw [he]
      _ = _ := by ring
  nlinarith

/-- **(T) closed form for `A ≥ 16900`.** -/
theorem twin_closed (A hi Atop : ℕ) (hA : 16900 ≤ A) (hhi : 100000 * hi ≤ 107346 * A + 34200000)
    (hAt : Atop ≤ A + 100) : M3I.TwinIneq A hi Atop := by
  intro k hkf
  rw [sum_range'_ten]
  have hw := atop_le_span hAt
  have e1 := hullFit_lin (by norm_num) (by norm_num) (hkf 1 (by norm_num) (by norm_num)) hw
  have e2 := hullFit_lin (by norm_num) (by norm_num) (hkf 2 (by norm_num) (by norm_num)) hw
  have e3 := hullFit_lin (by norm_num) (by norm_num) (hkf 3 (by norm_num) (by norm_num)) hw
  have e4 := hullFit_lin (by norm_num) (by norm_num) (hkf 4 (by norm_num) (by norm_num)) hw
  have e5 := hullFit_lin (by norm_num) (by norm_num) (hkf 5 (by norm_num) (by norm_num)) hw
  have e6 := hullFit_lin (by norm_num) (by norm_num) (hkf 6 (by norm_num) (by norm_num)) hw
  have e7 := hullFit_lin (by norm_num) (by norm_num) (hkf 7 (by norm_num) (by norm_num)) hw
  have e8 := hullFit_lin (by norm_num) (by norm_num) (hkf 8 (by norm_num) (by norm_num)) hw
  have e9 := hullFit_lin (by norm_num) (by norm_num) (hkf 9 (by norm_num) (by norm_num)) hw
  have e10 := hullFit_lin (by norm_num) (by norm_num) (hkf 10 (by norm_num) (by norm_num)) hw
  simp only [denG, dG, uG] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hs6 : 6 * tspan A ≤ 5 * A + 606 := by unfold tspan; omega
  have hy : 600000 * (hi - (A + 5) / 6 - 12179) ≤ 544076 * A - 7102200000 := by omega
  have hw' : 476 * ((hi - (A + 5) / 6 - 12179 + 475) / 476) ≤ hi - (A + 5) / 6 - 12179 + 475 :=
    by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hy' : (544076 * A - 7102200000 : ℕ) + 7102200000 = 544076 * A := by omega
  unfold M3I.nsqBarI
  have r6 := (roughCount_bound (A / 6)).1
  have r10 := (roughCount_bound (A / 10)).1
  have r18 := (roughCount_bound (A / 18)).1
  have d6 : A < 6 * (A / 6) + 6 := by omega
  have d10 : A < 10 * (A / 10) + 10 := by omega
  have d18 : A < 18 * (A / 18) + 18 := by omega
  linarith

/-- **F-(T): `M3I.TwinHighSpec`** ((T) for every `A ≥ 16818`): the exact interval
`[16818, 16899]`, then `twin_closed`. -/
theorem tivHigh_ok : tivOK 16818 16899 [164, 163, 161, 159, 157, 149, 75, 58, 32, 19]
    [165, 164, 162, 160, 158, 166, 327, 422, 820, 1448] = true := by
  decide +kernel

theorem twinHighSpec : M3I.TwinHighSpec := by
  intro A hi Atop hA hhi hAt
  rcases Nat.lt_or_ge A 16900 with h | h
  · exact tiv_sound tivHigh_ok A hi Atop hA (by omega) hhi hAt
  · exact twin_closed A hi Atop h hhi hAt

/-- (T) for every `A ≥ 16122`. -/
theorem twinSpec : M3I.TwinSpec := M3I.twinSpec_of twinLowSpec twinHighSpec

#print axioms twinHighSpec
#print axioms twinSpec

#print axioms twinLowSpec

end PowerProducts
