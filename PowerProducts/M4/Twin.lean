import PowerProducts.M4.Interfaces
import PowerProducts.TwinGrid

/-!
# M4 node T: (T) with quads (`M4I.TwinSpec4`)

(T1) `Σ|S_g| + 159 + n̄sq ≤ #gadgets` and (T2) `Σ|R_g| + 28 + n̄sq ≤ Φ₆ + Φ₁₀ + Φ₁₈` for weak
Sidon `R_g ⊆ S_g`, for every `A ≥ 12810`:
* `A ≥ 16122`: M3's `twinSpec` (`PowerProducts/TwinGrid.lean`) gives (T2) directly (the M3 (T)
  constant is `19 + 3 + 6 = 28`) and (T1) with `35 Φ(x) ≤ 8x + 53` and `8 #gadgets ≥ A + 560`.
* `12810 ≤ A ≤ 16121`: one interval each (`t4_ok`, one kernel evaluation): exact greedy `K_g`
  (`kChk`, TwinGrid) and the weak Sidon bound `Sid'_g` (`sidChk`, `hull_noquad_bound`) at
  `span 16121`, counts at `A = 12810`. Data: `research/m4/lean/twin_data.py` (margins 352, 335).
-/

namespace PowerProducts
namespace M4T

open M3I M4I M4Q

theorem hullFit_of_S {g lo hi : ℕ} {S : Finset ℕ} (h : HullFitS g lo hi S) :
    HullFit g lo hi S.card := by
  obtain ⟨T, hnd, hS, hp, hin, hq⟩ := h
  refine ⟨T, ?_, hp, hin, hnd, hq⟩
  rw [← hS, List.toFinset_card_of_nodup hnd, List.length_map]

theorem hullFitS_subset {g lo hi : ℕ} {S R : Finset ℕ} (h : HullFitS g lo hi S) (hR : R ⊆ S) :
    HullFitS g lo hi R := by
  obtain ⟨T, hnd, hS, hp, hin, hq⟩ := h
  refine ⟨T.filter (fun s => s.2 ∈ R), hnd.sublist (List.filter_sublist.map _), ?_,
    hp.filter _, fun s hs => hin s (List.mem_filter.1 hs).1,
    fun s hs => hq s (List.mem_filter.1 hs).1⟩
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩; exact hs
  · intro hx
    have hxS : x ∈ (T.map Prod.snd).toFinset := hS ▸ hR hx
    simp only [List.mem_toFinset, List.mem_map] at hxS
    obtain ⟨s, hs, rfl⟩ := hxS
    exact ⟨s, ⟨hs, hx⟩, rfl⟩

theorem sidF_mono {a b : ℕ} (h : a ≤ b) : sidF a ≤ sidF b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [sidF_succ]; omega

/-- "No `K + 1` weak Sidon hulls fit into a window of `s`." -/
def sidChk (g s K : ℕ) : Bool := decide (s < (K + 1) * (2 * g + 2) + sidF (K + 1))

theorem sid_le {g lo hi s K : ℕ} {R : Finset ℕ} (h : HullFitS g lo hi R) (hN : NoQuad R)
    (hs : hi + 1 ≤ lo + s) (hc : sidChk g s K = true) : R.card ≤ K := by
  obtain ⟨T, hnd, hS, hp, hin, hq⟩ := h
  have hcard : R.card = T.length := by
    rw [← hS, List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hcard]
  by_contra hcon
  obtain ⟨t, ht⟩ : ∃ t, t ∈ T := List.exists_mem_of_ne_nil T (by
    rintro rfl; simp at hcon)
  have hlo := hin t ht
  have hb := hull_noquad_bound g lo hi T (by omega) hp hin hnd (fun s hs => (hq s hs).2)
    (hS ▸ hN)
  have m1 : (K + 1) * (2 * g + 2) ≤ T.length * (2 * g + 2) := Nat.mul_le_mul_right _ (by omega)
  have m2 := sidF_mono (show K + 1 ≤ T.length by omega)
  simp only [sidChk, decide_eq_true_eq] at hc
  omega

/-! ## The interval certificate on `[12810, 16121]` -/

def Kt : List ℕ := [161, 159, 157, 155, 153, 145, 73, 57, 32, 19]
def Nt : List ℕ := [162, 160, 158, 156, 154, 162, 325, 414, 820, 1448]
def SDt : List ℕ := [54, 54, 53, 53, 53, 53, 53, 53, 53, 52]

def t4OK : Bool :=
  (List.range 10).all (fun i => kChk (i + 1) (tspan 16121) (Kt.getD i 0) (Nt.getD i 0)) &&
    (List.range 10).all (fun i => sidChk (i + 1) (tspan 16121) (SDt.getD i 0)) &&
    decide (Kt.sum + 159 + nsqBarI ((107346 * 16121 + 34200000) / 100000 - (12810 + 5) / 6) + 4 ≤
      gcF 12810) &&
    decide (SDt.sum + 28 + nsqBarI ((107346 * 16121 + 34200000) / 100000 - (12810 + 5) / 6) ≤
      phiIE (12810 / 6) + phiIE (12810 / 10) + phiIE (12810 / 18))

theorem t4_ok : t4OK = true := by decide +kernel

theorem twin_low (A hi Atop G t : ℕ) (hA : 12810 ≤ A) (hA' : A ≤ 16121)
    (hG : G + t = gadgetCount A) (ht4 : t ≤ 4)
    (hhi : 100000 * hi ≤ 107346 * A + 34200000) (hAt : Atop ≤ A + 100) :
    TwinIneq4 A hi Atop G := by
  have hc := t4_ok
  simp only [t4OK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hk, hsd⟩, h1⟩, h2⟩ := hc
  have hspan : Atop + 1 ≤ (A + 5) / 6 + tspan 16121 :=
    (atop_le_span hAt).trans (Nat.add_le_add_left (tspan_mono hA') _)
  have hhi' : hi ≤ (107346 * 16121 + 34200000) / 100000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 107346 * A ≤ 107346 * 16121 := Nat.mul_le_mul_left _ hA'
    omega
  have h6 : (12810 + 5) / 6 ≤ (A + 5) / 6 := Nat.div_le_div_right (by omega)
  have hn := nsqBarI_mono (show hi - (A + 5) / 6 ≤
    (107346 * 16121 + 34200000) / 100000 - (12810 + 5) / 6 by omega)
  have ga := gadgetCount_mono hA
  rw [gadgetCount_eq_gcF (by norm_num)] at ga
  intro S hS
  refine ⟨?_, ?_⟩
  · have hsum := sum_le_of_getD (fun g => (S g).card) Kt rfl (fun g h1 h10 => by
      have hc := hk (g - 1) (by omega)
      rw [show g - 1 + 1 = g by omega] at hc
      exact hullFit_le_of_chk h1 h10 (hullFit_of_S (hS g h1 h10)) hspan hc)
    unfold sum10
    omega
  · intro R hRS hRN
    have hsum := sum_le_of_getD (fun g => (R g).card) SDt rfl (fun g h1 h10 => by
      have hc := hsd (g - 1) (by omega)
      rw [show g - 1 + 1 = g by omega] at hc
      exact sid_le (hullFitS_subset (hS g h1 h10) (hRS g)) (hRN g) hspan hc)
    have r6 := roughCount_mono (Nat.div_le_div_right (c := 6) hA)
    have r10 := roughCount_mono (Nat.div_le_div_right (c := 10) hA)
    have r18 := roughCount_mono (Nat.div_le_div_right (c := 18) hA)
    rw [phiIE_eq, phiIE_eq, phiIE_eq] at h2
    unfold sum10
    omega

theorem twin_high (A hi Atop G t : ℕ) (hA : 16122 ≤ A) (hid : hi + 4 * t = 8 * gadgetCount A)
    (hG : G + t = gadgetCount A) (ht4 : t ≤ 4) (hroom : RoomOK A hi)
    (hhi : 100000 * hi ≤ 107346 * A + 34200000) (hAt : Atop ≤ A + 100) :
    TwinIneq4 A hi Atop G := by
  have old := twinSpec A hi Atop hA hhi hAt
  intro S hS
  refine ⟨?_, ?_⟩
  · have h := old (fun g => (S g).card) (fun g h1 h10 => hullFit_of_S (hS g h1 h10))
    have hD := Dbar_ge (hi - (A + 5) / 6)
    unfold RoomOK at hroom
    have b6 := (roughCount_bound (A / 6)).2.1
    have b10 := (roughCount_bound (A / 10)).2.1
    have b18 := (roughCount_bound (A / 18)).2.1
    unfold sum10
    omega
  · intro R hRS hRN
    have h := old (fun g => (R g).card) (fun g h1 h10 => hullFit_of_S (hullFitS_subset (hS g h1 h10) (hRS g)))
    unfold sum10
    omega

/-- **Node T of M4: `M4I.TwinSpec4` holds.** -/
theorem twinSpec4 : TwinSpec4 := by
  intro A hi Atop G t hA hid hG _ ht4 hroom hhi hAt
  rcases Nat.lt_or_ge A 16122 with h | h
  · exact twin_low A hi Atop G t hA (by omega) hG ht4 hhi hAt
  · exact twin_high A hi Atop G t h hid hG ht4 hroom hhi hAt

end M4T
end PowerProducts

#print axioms PowerProducts.M4T.twinSpec4
