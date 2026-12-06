import PowerProducts.TwinlessLag
import PowerProducts.LayoutLow

/-!
# Node G-T: condition (T) on [16122, 16817] with the exact (greedy) twinless bound (audit R5)

`research/m3_proof.md` §4.1, (T): `Σ_{g=1}^{10} K_g(span) + 19 + n̄sq + 3 ≤ Σ_{v=6,10,18} (Φ(⌊A/v⌋) − 2)`
with `span = A + 101 − ⌈A/6⌉`, `K_g` the exact greedy maximum of Lemma 9 and `n̄sq = n̄sq(NEED)`,
`NEED = hi − ⌈A/6⌉`.

* `KBound g s k` — the semantic content of "`K_g(s) ≤ k`": every family of gap-`g` hulls inside a
  window of `s` integers with distinct admissible `q` (the hypotheses of `twinless_D_exact`) has at
  most `k` members.
* `kBound_of_chk` — `KBound g s k` from one kernel-evaluable inequality
  `s < (k+1)(2g+2) + excAux … (k+1) s 0 0`. The rank lemma the audit (R5) asks for is
  `exact_twinless_bound` (`PowerProducts/TwinlessLag.lean`): the truncated excess `excAux` is
  exactly `Σ_{i<k} (a_i − g − 1)` (the `i`-th admissible value `a_i`), so this is the greedy `K_g`.
* `twin_grid` — (T) for every `A ∈ [16122, 16817]` and every `hi` with `hi + 8 ≤ 8 gadgetCount A`
  (the exact layout value is `hi = 8 gadgetCount A − 4 coreT r`, `coreT r ≥ 2`; see
  `layout_low`), by **3** monotone intervals (`tPts`; the document's 4 intervals used the L3
  upper bound for hi, the exact hi allows 3). `n̄sq` is written `(Dbar x − 308) / 4`
  (`= 42 + ⌈(x − 12179)/476⌉`, `nsqBar` of `Ladder.lean`).
Cross-check and interval generator: `lt/twin_grid.py`.
-/

namespace PowerProducts

/-- `span(A) = A + 101 − ⌈A/6⌉` (`Atop − ⌈A/6⌉ + 1 ≤ span` for `Atop ≤ A + 100`). -/
def tspan (A : ℕ) : ℕ := A + 101 - (A + 5) / 6

theorem tspan_mono {A B : ℕ} (h : A ≤ B) : tspan A ≤ tspan B := by
  unfold tspan
  have := Nat.div_le_div_right (c := 6) (show A + 5 ≤ B + 5 by omega)
  have : (B + 5) / 6 - (A + 5) / 6 ≤ B - A := by omega
  omega

/-- **`K_g(s) ≤ k`**, semantically: gap-`g` hull families in a window of size `≤ s`. -/
def KBound (g s k : ℕ) : Prop :=
  ∀ (lo hi : ℕ) (T : List (ℕ × ℕ)), lo ≤ hi + 1 → hi + 1 ≤ lo + s →
    T.Pairwise (fun s t => s.1 + s.2 + g < t.1) →
    (∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) →
    (T.map Prod.snd).Nodup → (∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2) → T.length ≤ k

theorem KBound.mono {g s s' k : ℕ} (h : KBound g s' k) (hs : s ≤ s') : KBound g s k :=
  fun lo hi T h1 h2 => h lo hi T h1 (by omega)

/-- The certificate "no `k + 1` hulls fit into `s`" (greedy). -/
def kChk (g s k : ℕ) : Bool :=
  decide (s < (k + 1) * (2 * g + 2) +
    excAux (fun x => (maskD g).testBit (x % 210)) (g + 1) (k + 1) s 0 0)

theorem kBound_of_chk {g s k : ℕ} (h1 : 1 ≤ g) (h10 : g ≤ 10) (h : kChk g s k = true) :
    KBound g s k := by
  intro lo hi T hlo hs hp hin hnd hq
  by_contra hcon
  have := twinless_D_exact g h1 h10 lo hi T hlo hp hin hnd hq (k + 1) (by omega) s
  simp only [kChk, decide_eq_true_eq] at h
  omega

/-- One interval `[a, b]` of the (T) grid with the ten bounds `K = [K_1, …, K_10]` at `span b`. -/
def tivOK (a b : ℕ) (K : List ℕ) : Bool :=
  decide (a ≤ b) && decide (b ≤ 40000) && decide (K.length = 10) &&
    (List.range 10).all (fun i => kChk (i + 1) (tspan b) (K.getD i 0)) &&
    decide (K.sum + 19 + (Dbar (8 * gcF b - 8 - (a + 5) / 6) - 308) / 4 + 3 + 6 ≤
      phiIE (a / 6) + phiIE (a / 10) + phiIE (a / 18))

theorem sum_range_getD (K : List ℕ) (hK : K.length = 10) :
    ∑ g ∈ Finset.range 10, K.getD g 0 = K.sum := by
  match K, hK with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9], _ =>
    simp [Finset.sum_range_succ]
    ring

/-- **Soundness of one interval.** -/
theorem tiv_sound {a b : ℕ} {K : List ℕ} (h : tivOK a b K = true) (A hi : ℕ) (haA : a ≤ A)
    (hAb : A ≤ b) (hhi : hi + 8 ≤ 8 * gadgetCount A) :
    (∀ g, 1 ≤ g → g ≤ 10 → KBound g (tspan A) (K.getD (g - 1) 0)) ∧
    (∑ g ∈ Finset.range 10, K.getD g 0) + 19 + (Dbar (hi - (A + 5) / 6) - 308) / 4 + 3 + 6 ≤
      roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18) := by
  simp only [tivOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hab, hb⟩, hlen⟩, hk⟩, hnum⟩ := h
  refine ⟨fun g h1 h10 => ?_, ?_⟩
  · have := kBound_of_chk h1 h10 (show kChk g (tspan b) (K.getD (g - 1) 0) = true by
      have := hk (g - 1) (by omega)
      rwa [show g - 1 + 1 = g by omega] at this)
    exact this.mono (tspan_mono hAb)
  · rw [sum_range_getD K hlen]
    have gb := gadgetCount_mono hAb
    rw [gadgetCount_eq_gcF hb] at gb
    have h6 : (a + 5) / 6 ≤ (A + 5) / 6 := Nat.div_le_div_right (by omega)
    have hD := Dbar_mono (show hi - (A + 5) / 6 ≤ 8 * gcF b - 8 - (a + 5) / 6 by omega)
    have hD' : (Dbar (hi - (A + 5) / 6) - 308) / 4 ≤ (Dbar (8 * gcF b - 8 - (a + 5) / 6) - 308) / 4 :=
      Nat.div_le_div_right (by omega)
    have r6 := roughCount_mono (Nat.div_le_div_right (c := 6) haA)
    have r10 := roughCount_mono (Nat.div_le_div_right (c := 10) haA)
    have r18 := roughCount_mono (Nat.div_le_div_right (c := 18) haA)
    rw [phiIE_eq, phiIE_eq, phiIE_eq] at hnum
    omega

/-- The three intervals `[16122, 16233]`, `[16234, 16457]`, `[16458, 16817]` and their `K_g`. -/
def tGrid : List (ℕ × ℕ × List ℕ) :=
  [(16122, 16233, [161, 159, 157, 155, 153, 146, 73, 57, 32, 19]),
   (16234, 16457, [162, 160, 158, 156, 155, 147, 73, 58, 32, 19]),
   (16458, 16817, [164, 162, 160, 158, 156, 148, 74, 58, 32, 19])]

theorem tGrid_ok : tGrid.all (fun p => tivOK p.1 p.2.1 p.2.2) = true := by
  decide +kernel

/-- **(T) on [16122, 16817]** (`research/m3_proof.md` §4.1 with exact `K_g`, audit R5): for every
`A` in the range and every `hi ≤ 8 gadgetCount A − 8` there are bounds `K_g` with
`K_g(span A) ≤ K g` (semantically, `KBound`) and
`Σ_{g=1}^{10} K g + 19 + n̄sq(hi − ⌈A/6⌉) + 3 ≤ Σ_{v=6,10,18} (Φ(⌊A/v⌋) − 2)`. -/
theorem twin_grid (A hi : ℕ) (h1 : 16122 ≤ A) (h2 : A ≤ 16817)
    (hhi : hi + 8 ≤ 8 * gadgetCount A) :
    ∃ K : ℕ → ℕ, (∀ g, 1 ≤ g → g ≤ 10 → KBound g (tspan A) (K g)) ∧
      (∑ g ∈ Finset.range 10, K (g + 1)) + 19 + (Dbar (hi - (A + 5) / 6) - 308) / 4 + 3 + 6 ≤
        roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18) := by
  have hall := tGrid_ok
  simp only [tGrid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
  obtain ⟨⟨i1, i2⟩, i3⟩ := hall
  have key : ∀ {a b : ℕ} {K : List ℕ}, tivOK a b K = true → a ≤ A → A ≤ b →
      ∃ K' : ℕ → ℕ, (∀ g, 1 ≤ g → g ≤ 10 → KBound g (tspan A) (K' g)) ∧
      (∑ g ∈ Finset.range 10, K' (g + 1)) + 19 + (Dbar (hi - (A + 5) / 6) - 308) / 4 + 3 + 6 ≤
        roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18) := by
    intro a b K h ha hb
    obtain ⟨hK, hn⟩ := tiv_sound h A hi ha hb hhi
    exact ⟨fun g => K.getD (g - 1) 0, hK, by simpa using hn⟩
  rcases Nat.lt_or_ge A 16234 with h | h
  · exact key i1 h1 (by omega)
  rcases Nat.lt_or_ge A 16458 with h' | h'
  · exact key i2 h (by omega)
  · exact key i3 h' h2

#print axioms kBound_of_chk
#print axioms tGrid_ok
#print axioms twin_grid

end PowerProducts
