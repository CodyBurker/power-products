-- Pinned copy of research/m4/lean/M4/TwinW1.lean (branch m4/lean, commit 876be0c); imports renamed to PowerProducts.M4.*.
import PowerProducts.M4.XSpec
import PowerProducts.M4.Twin
import PowerProducts.M4.TwQ

/-!
# The quad twin count for W1 (`TwinCountQ`)

W1 (`research/m4/structure/lean/W1Interfaces.lean`, branch `m4/structure`) asks for
`TwinCount A₀ tw TB`: under the gap-pairing hypotheses, `tw Rest ≤ TB A` for
`Rest = SQ.filter (p ≠ 1) ++ SQW ++ R1`. With `tw = twQ`, this holds only when `Rest` has at
least 45 twin pairs (`twinlessNB Rest + 91 ≤ |Rest|`), because `twQ` uses quads only then. The
condition is unavoidable in node Z: see `M4/LemmaZ4.lean`. So `TwinCountQ` is `TwinCount` with
that premise, and `twinCountQ : TwinCountQ 0 TBq` holds for every `A`.

* Families: gap `g ∈ [2, 10]` from the regular gap squares of `SQ` (`twin_bound4`, hulls in
  `[⌈A/6⌉, Atop]`); gap 1 from `R1` (ordered disjoint hulls in `[⌈A/6⌉, B]`, `B ≤ 2A − 286`).
* Other odd shapes: irregular gap squares (≤ 3) and window squares (≤ |LP| + 5 ≤ 15), 18 in all.
* `TwQSpec` (`M4/TwQ.lean`) gives weak-Sidon `R_g ⊆ S_g` with `twQ Rest ≤ 18 + Σ|R_g|`;
  `sid_le` (`M4/Twin.lean`) gives `|R_g| ≤ sidK g (span)`.

`TBq A = 18 + Σ_{g=1}^{10} sidK g (spanG A g)`, where `spanG A 1 = 2A − ⌈A/6⌉` and
`spanG A g = tspan A` otherwise. Values: 482 at A = 10010, 565 at 16121, 654 at 25000 (`tb_check.py`).

`twin_data_W1` also exports the M3-style count `twinlessNB Rest ≤ 18 + Σ_g |S_g|`, with the hull
fits of `S_g`, for W1's proof of the premise.
-/

namespace PowerProducts
namespace M4W

open M3I M4I M4Q XP

/-- The largest `k` with `k(2g+2) + sidF k ≤ s` (search with fuel). -/
def sidKAux (g s : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if (k + 1) * (2 * g + 2) + sidF (k + 1) ≤ s then sidKAux g s f (k + 1) else k

def sidK (g s : ℕ) : ℕ := sidKAux g s (s + 1) 0

theorem sidKAux_spec (g s : ℕ) : ∀ f k, s < k + f → M4T.sidChk g s (sidKAux g s f k) = true
  | 0, k, h => by
    have : k + 1 ≤ (k + 1) * (2 * g + 2) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [sidKAux, M4T.sidChk]
    apply decide_eq_true
    omega
  | f + 1, k, h => by
    unfold sidKAux
    split_ifs with hc
    · exact sidKAux_spec g s f (k + 1) (by omega)
    · simp only [M4T.sidChk]
      apply decide_eq_true
      omega

theorem sidK_spec (g s : ℕ) : M4T.sidChk g s (sidK g s) = true :=
  sidKAux_spec g s (s + 1) 0 (by omega)

/-- The window per family: `[⌈A/6⌉, B]` for `g = 1`, `[⌈A/6⌉, Atop]` otherwise. -/
def spanG (A g : ℕ) : ℕ := if g = 1 then 2 * A - (A + 5) / 6 else tspan A

/-- **The quad twin bound for W1.** -/
def TBq (A : ℕ) : ℕ := 18 + sum10 (fun g => sidK g (spanG A g))

theorem sum10_le_on {k k' : ℕ → ℕ} (h : ∀ g, 1 ≤ g → g ≤ 10 → k g ≤ k' g) :
    sum10 k ≤ sum10 k' := by
  rw [M4Z.sum10_eq, M4Z.sum10_eq]
  exact Finset.sum_le_sum (fun i hi => h (i + 1) (by omega) (by simp at hi; omega))

theorem pd_one (q : ℕ) : PD 1 q := by
  unfold PD
  rw [inD_iff 1 _ (Nat.mod_lt _ (by norm_num))]
  exact ⟨0, q % 210, by norm_num, Nat.mod_lt _ (by norm_num), rfl, rfl, by omega⟩

/-- **Twin data of `Rest = SQ.filter (p ≠ 1) ++ SQW ++ R1`** (W1's `TwinCount` hypotheses). -/
theorem twin_data_W1 (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ))
    (SQW R1 : List Quad)
    (hroom : A + 412 ≤ hi) (hhi2 : hi ≤ 2 * A + 26) (hB : B + 312 = hi) (hAt100 : Atop ≤ A + 100)
    (G : XP.GSet E L A hi Atop kh B SQ LP) (hLP10 : LP.length ≤ 10)
    (hWsq : ∀ q ∈ SQW, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20)
    (hWcard : ((SQW.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5)
    (hR1sq : ∀ q ∈ R1, SqN q ∧ q.2.1 = q.1 + 1) (hR1ord : R1.Pairwise (fun s t => s.2.2.2 < t.1))
    (hR1L : ∀ c ∈ R1.flatMap sqList, c ∈ L) :
    ∃ S : ℕ → Finset ℕ,
      HullFitS 1 ((A + 5) / 6) B (S 1) ∧
      (∀ g, 2 ≤ g → g ≤ 10 → HullFitS g ((A + 5) / 6) Atop (S g)) ∧
      B + 1 ≤ (A + 5) / 6 + spanG A 1 ∧ Atop + 1 ≤ (A + 5) / 6 + tspan A ∧
      otherNB S (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤ 18 := by
  obtain ⟨S, hS, hfam⟩ := M4X.twin_bound4 G
  set f : Quad → ℕ := fun s => s.2.2.1 - s.1 with hf
  set S1 := ((R1.filter nonBlk).map f).toFinset with hS1def
  -- the gap-1 family from `R1`
  have shape : ∀ s ∈ R1, s.2.2.2 = s.1 + f s + 1 ∧ 2 ≤ f s ∧ (A + 5) / 6 ≤ s.1 ∧
      s.2.2.2 ≤ B := by
    intro s hs
    obtain ⟨⟨hsq, h1, h2⟩, he⟩ := hR1sq s hs
    have c1 : s.1 ∈ L := hR1L _ (List.mem_flatMap.2 ⟨s, hs, by simp [sqList]⟩)
    have c4 : s.2.2.2 ∈ L := hR1L _ (List.mem_flatMap.2 ⟨s, hs, by simp [sqList]⟩)
    have e1 := (G.hL _).1 c1
    have e4 := (G.hL _).1 c4
    have := G.hlo _ e1.1
    simp only [IsSq] at hsq
    simp only [hf]
    omega
  have hS1 : HullFitS 1 ((A + 5) / 6) B S1 := by
    obtain ⟨hsub, hpw, hlen⟩ := dedup_key f (R1.filter nonBlk)
    set T0 := (R1.filter nonBlk).pwFilter (fun x y => f x ≠ f y) with hT0
    have hmem : ∀ s ∈ T0, s ∈ R1 := fun s hs => (List.mem_filter.1 (hsub.subset hs)).1
    have hsnd : (T0.map (fun s => (s.1, f s))).map Prod.snd = T0.map f := by
      simp [List.map_map, Function.comp_def]
    have hnd : (T0.map f).Nodup := List.pairwise_map.2 hpw
    refine ⟨T0.map (fun s => (s.1, f s)), by rw [hsnd]; exact hnd, ?_, ?_, ?_, ?_⟩
    · rw [hsnd]
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rw [List.mem_toFinset] at hx ⊢
        exact (hsub.map f).subset hx
      · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
    · rw [List.pairwise_map]
      refine (hR1ord.sublist (hsub.trans List.filter_sublist)).imp_of_mem ?_
      intro s t hs ht hst
      have := (shape s (hmem s hs)).1
      show s.1 + f s + 1 < t.1
      omega
    · intro u hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      have := shape s (hmem s hs)
      exact ⟨this.2.2.1, by omega⟩
    · intro u hu
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
      exact ⟨pd_one _, by have := shape s (hmem s hs); omega⟩
  -- the families
  refine ⟨fun g => if g = 1 then S1 else S g, by simpa using hS1,
    fun g h2 h10 => by simpa [show g ≠ 1 by omega] using hS g (by omega) h10,
    by unfold spanG; simp only [if_pos]; omega, atop_le_span hAt100, ?_⟩
  -- the other odd shapes
  unfold otherNB oddNB
  set I := ((SQ.filter nonBlk).filter (Irr Atop kh)).map ish with hI
  set W := (SQW.filter nonBlk).map ish with hWd
  have hsub : ((oddKeys (((SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1).filter
      nonBlk).map ish)).filter (fun z => famB (fun g => if g = 1 then S1 else S g) z = false)) ⊆
      I.toFinset ∪ W.toFinset := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hz, hzf⟩ := hz
    have hz' : z ∈ ((SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1).filter nonBlk).map
        ish := List.mem_toFinset.1 (Finset.mem_filter.1 (show z ∈ oddKeys _ from hz)).1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz'
    rw [List.mem_filter, List.mem_append, List.mem_append] at hs
    obtain ⟨(hs | hs) | hs, hnb⟩ := hs
    · obtain ⟨hsSQ, hp⟩ := List.mem_filter.1 hs
      by_cases hirr : Irr Atop kh s = true
      · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem
          (List.mem_filter.2 ⟨List.mem_filter.2 ⟨hsSQ, hnb⟩, hirr⟩)))
      · exfalso
        have hF := hfam s hsSQ hnb (by simpa using hirr)
        have hp' : sqP s ≠ 1 := by simpa using hp
        obtain ⟨⟨-, hs1, -⟩, -⟩ := G.sq_bounds hsSQ
        simp only [sqP] at hp'
        have hne : (ish s).1.toNat ≠ 1 := by simp only [ish]; omega
        have : famB (fun g => if g = 1 then S1 else S g) (ish s) = true := by
          simp only [famB] at hF ⊢
          have hF' := of_decide_eq_true hF
          apply decide_eq_true
          refine ⟨hF'.1, hF'.2.1, hF'.2.2.1, ?_⟩
          simp only [hne, ↓reduceIte]
          exact hF'.2.2.2
        rw [this] at hzf
        exact absurd hzf (by simp)
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem
        (List.mem_filter.2 ⟨hs, hnb⟩)))
    · exfalso
      have hm : f s ∈ S1 :=
        List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, hnb⟩))
      obtain ⟨⟨hsq, h1, h2⟩, he⟩ := hR1sq s hs
      have : famB (fun g => if g = 1 then S1 else S g) (ish s) = true := by
        simp only [famB, ish]
        apply decide_eq_true
        refine ⟨by omega, by omega, by omega, ?_⟩
        have e1 : ((s.2.1 : ℤ) - s.1).toNat = 1 := by omega
        have e2 : ((s.2.2.1 : ℤ) - s.1).toNat = f s := by simp only [hf]; omega
        simp only [e1, e2, ↓reduceIte]
        exact hm
      rw [this] at hzf
      exact absurd hzf (by simp)
  have hIc : I.toFinset.card ≤ 3 := by
    have h1 := List.toFinset_card_le I
    have h3 : I.length ≤ 3 := by rw [hI, List.length_map]; exact G.irr_len
    omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **W1's `TwinCount`, for `twQ`, with the twin-pair premise.** -/
def TwinCountQ (A₀ : ℕ) (TB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ))
    (SQW R1 : List Quad),
    A₀ ≤ A → A + 412 ≤ hi → hi ≤ 2 * A + 26 → B + 312 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) →
    XP.GSet E L A hi Atop kh B SQ LP → LP.length ≤ 10 →
    (SQW.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' (B + 205) 108) →
    (∀ q ∈ SQW, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) →
    ((SQW.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5 →
    (∀ q ∈ R1, SqN q ∧ q.2.1 = q.1 + 1) → R1.Pairwise (fun s t => s.2.2.2 < t.1) →
    (∀ c ∈ R1.flatMap sqList, c ∈ L) →
    twinlessNB (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) + 91 ≤
      (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1).length →
    twQ (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤ TB A

/-- **`TwinCountQ` holds with `TBq`, for every `A`.** -/
theorem twinCountQ : TwinCountQ 0 TBq := by
  intro E L A hi Atop kh B SQ LP SQW R1 _ hroom hhi2 hB _ hAt100 _ G hLP10 _ hWsq hWcard hR1sq
    hR1ord hR1L hcond
  obtain ⟨S, hS1, hS, hsp1, hspA, hoth⟩ := twin_data_W1 E L A hi Atop kh B SQ LP SQW R1 hroom
    hhi2 hB hAt100 G hLP10 hWsq hWcard hR1sq hR1ord hR1L
  have hsqR : ∀ q ∈ SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1, SqN q := by
    intro q hq
    simp only [List.mem_append, List.mem_filter] at hq
    rcases hq with (⟨hq, -⟩ | hq) | hq
    · exact (G.sq_bounds hq).1
    · exact (hWsq q hq).1
    · exact (hR1sq q hq).1
  obtain ⟨-, hQ⟩ := M4Z.twQSpec _ S 18 hsqR hoth
  obtain ⟨R, hRS, hRN, htw⟩ := hQ hcond
  have hb : sum10 (fun g => (R g).card) ≤ sum10 (fun g => sidK g (spanG A g)) :=
    sum10_le_on (fun g h1 h10 => by
    rcases Nat.lt_or_ge g 2 with h | h
    · obtain rfl : g = 1 := by omega
      exact M4T.sid_le (M4T.hullFitS_subset hS1 (hRS 1)) (hRN 1) hsp1 (sidK_spec 1 _)
    · have e : spanG A g = tspan A := by unfold spanG; rw [if_neg (by omega)]
      rw [e]
      exact M4T.sid_le (M4T.hullFitS_subset (hS g h h10) (hRS g)) (hRN g) hspA (sidK_spec g _))
  unfold TBq
  omega

/-- **The M3-style count** (for W1's proof of the premise): the shapes of `Rest` are at most
`18 + Σ_g |S_g|` with the hull fits of `twin_data_W1`. -/
theorem twinless_W1 (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ))
    (SQW R1 : List Quad)
    (hroom : A + 412 ≤ hi) (hhi2 : hi ≤ 2 * A + 26) (hB : B + 312 = hi) (hAt100 : Atop ≤ A + 100)
    (G : XP.GSet E L A hi Atop kh B SQ LP) (hLP10 : LP.length ≤ 10)
    (hWsq : ∀ q ∈ SQW, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20)
    (hWcard : ((SQW.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5)
    (hR1sq : ∀ q ∈ R1, SqN q ∧ q.2.1 = q.1 + 1) (hR1ord : R1.Pairwise (fun s t => s.2.2.2 < t.1))
    (hR1L : ∀ c ∈ R1.flatMap sqList, c ∈ L) :
    ∃ S : ℕ → Finset ℕ,
      HullFitS 1 ((A + 5) / 6) B (S 1) ∧
      (∀ g, 2 ≤ g → g ≤ 10 → HullFitS g ((A + 5) / 6) Atop (S g)) ∧
      twinlessNB (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤
        18 + sum10 (fun g => (S g).card) := by
  obtain ⟨S, hS1, hS, -, -, hoth⟩ := twin_data_W1 E L A hi Atop kh B SQ LP SQW R1 hroom
    hhi2 hB hAt100 G hLP10 hWsq hWcard hR1sq hR1ord hR1L
  have hsqR : ∀ q ∈ SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1, SqN q := by
    intro q hq
    simp only [List.mem_append, List.mem_filter] at hq
    rcases hq with (⟨hq, -⟩ | hq) | hq
    · exact (G.sq_bounds hq).1
    · exact (hWsq q hq).1
    · exact (hR1sq q hq).1
  exact ⟨S, hS1, hS, (M4Z.twQSpec _ S 18 hsqR hoth).1⟩

/-- `TBq` at the W1 anchor. -/
theorem TBq_10010 : TBq 10010 = 482 := by decide +kernel

end M4W
end PowerProducts

#print axioms PowerProducts.M4W.twinCountQ
#print axioms PowerProducts.M4W.twinless_W1
#print axioms PowerProducts.M4W.TBq_10010
