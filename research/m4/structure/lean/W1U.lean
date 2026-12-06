import W1Interfaces
import ERun

/-!
# W1 with a bounded ladder range (`A ≤ A₁`) and room 457

Copies of `XSpecW`, `LadSpec`, `LadPick`, `xSpecW_ofF`, `ladSpec_of`, `w1_of_specsU`, `w1_of_partsLU`
with the extra hypothesis `A ≤ A₁` (a constant-size ladder needs bounded `A`) and room 457 (the pool
ladder's seed must lie below `B = hi − 312`). Generated from `W1Interfaces.lean`.
-/

namespace PowerProducts
namespace W1

open M3I

/-- (Erun) on the exponent list: a 3-run in every 127-window of `(A/2, A]`. -/
def ERuns (A : ℕ) (E : List ℕ) : Prop :=
  ∀ z, A < 2 * z → z + 126 ≤ A → ∃ x, z ≤ x ∧ x + 2 ≤ z + 126 ∧ x ∈ E ∧ x + 1 ∈ E ∧ x + 2 ∈ E

def XSpecWU (A₀ A₁ R : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (A hi Atop kh : ℕ) (Del E : List ℕ),
    A₀ ≤ A → A ≤ A₁ → A + R ≤ hi → hi ≤ 2 * A + 26 → E.Nodup → E.length % 4 = 0 →
    (E.countP (fun x => x % 2 = 1)) % 2 = 0 → EFacts A hi Del E Atop kh → ERuns A E →
    hi ≤ 2 * E.length + 26 →
    ∃ (blk0 : Quad) (Lad Fill Rest : List Quad),
      ((blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList).Perm E ∧
      (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) ∧
      IsBlk blk0 ∧ (∀ q ∈ Lad, q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧ 50 ≤ Fill.length ∧
      33 ≤ Lad.length ∧ Lad.length ≤ LB A ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧
      (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) ∧
      (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      tw Rest ≤ TB A

def LadSpecU (A₀ A₁ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)) (SQW : List Quad),
    A₀ ≤ A → A ≤ A₁ → A + 457 ≤ hi → hi ≤ 2 * A + 26 → B + 312 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) → ERuns A E →
    (∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E) →
    XP.GSet E L A hi Atop kh B SQ LP → LP.length ≤ 10 →
    (SQW.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' (B + 205) 108) →
    (∀ q ∈ SQW, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) →
    (SQW.filter (fun q => 10 < sqP q)).length ≤ 1 →
    ((SQW.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5 →
    (∀ c ∈ (SQ ++ SQW).flatMap sqList, c ∈ E) →
    hi ≤ 2 * E.length + 26 → 4 * (SQ ++ SQW).length + 204 = E.length →
    ∃ (Lad Rest : List Quad),
      ((Lad ++ Rest).flatMap sqList).Perm ((SQ ++ SQW).flatMap sqList) ∧
      (∀ q ∈ Lad ++ Rest, SqN q) ∧ (∀ q ∈ Lad, q.2.1 = q.1 + 1) ∧
      33 ≤ Lad.length ∧ Lad.length ≤ LB A ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧
      (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) ∧
      (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      tw Rest ≤ TB A

def LadPickU (A₀ A₁ : ℕ) (LB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)),
    A₀ ≤ A → A ≤ A₁ → A + 457 ≤ hi → hi ≤ 2 * A + 26 → B + 312 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) → ERuns A E →
    (∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E) →
    XP.GSet E L A hi Atop kh B SQ LP →
    ∃ (Lad R1 : List Quad),
      ((Lad ++ R1).flatMap sqList).Perm ((SQ.filter (fun q => sqP q = 1)).flatMap sqList) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      33 ≤ Lad.length ∧ Lad.length ≤ LB A ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧ hi ≤ (Lad.map sqQ).sum + 1 + (A + 5) / 6

theorem xSpecW_ofFU (A₀ A₁ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hW : WindowSpec)
    (hR : LadSpecU A₀ A₁ tw TB LB) : XSpecWU A₀ A₁ 457 tw TB LB := by
  intro A hi Atop kh Del E hA hA₁ hroom hhi2 hEnd hE4 hEodd hEF hRun hhiE
  obtain ⟨-, hAAt, hAt100, -, hEmem, hEtop, -, -, hEgap⟩ := hEF
  set B := hi - 312 with hBdef
  have hEtop' : ∀ x, Atop < x → x ≤ hi → x ∈ E := fun x h1 h2 => hEtop x (by omega) h2 (by omega)
  have hlo : ∀ x ∈ E, (A + 5) / 6 ≤ x := fun x hx => by have := hEmem x hx; omega
  set L := (List.range (B + 1)).filter (fun x => decide (x ∈ E)) with hLdef
  have hLmem : ∀ x, x ∈ L ↔ x ∈ E ∧ x ≤ B := by
    intro x
    rw [hLdef, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
  have hLsort : L.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have hLnd : L.Nodup := hLsort.imp (fun h => Nat.ne_of_lt h)
  have hnd2 : (L ++ List.range' (B + 1) 312).Nodup := by
    refine List.nodup_append.2 ⟨hLnd, List.nodup_range', ?_⟩
    intro a ha b hb
    rw [hLmem] at ha
    rw [List.mem_range'_1] at hb
    omega
  have hEperm : E.Perm (L ++ List.range' (B + 1) 312) := by
    rw [List.perm_ext_iff_of_nodup hEnd hnd2]
    intro x
    rw [List.mem_append, hLmem, List.mem_range'_1]
    constructor
    · intro hx
      have := hEmem x hx
      by_cases hxB : x ≤ B
      · exact Or.inl ⟨hx, hxB⟩
      · right; omega
    · rintro (h | h)
      · exact h.1
      · exact hEtop' x (by omega) (by omega)
  have hlen := hEperm.length_eq
  rw [List.length_append, List.length_range'] at hlen
  have hodd := hEperm.countP_eq (fun x => decide (x % 2 = 1))
  rw [List.countP_append] at hodd
  have hc := XP.countP_odd_range' (B + 1) 156
  rw [show 2 * 156 = 312 by rfl] at hc
  have hLodd : L.countP (fun x => decide (x % 2 = 1)) % 2 = 0 := by omega
  obtain ⟨SQ, LP, hGP⟩ := gp_aux L hLsort (by omega)
  have G : XP.GSet E L A hi Atop kh B SQ LP :=
    ⟨hLmem, hLsort, hEtop', by omega, by omega, hlo, hEgap, hGP⟩
  have hcnt := hGP.1.countP_eq (fun x => decide (x % 2 = 1))
  rw [List.countP_append] at hcnt
  have hsqodd := XP.countP_odd_flat_sq SQ (fun q hq => (G.sq_bounds hq).1.1)
  have hlpodd := XP.countP_odd_pcells LP
  have hLPodd : (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0 := by omega
  have hlen2 := hGP.1.length_eq
  rw [List.length_append, length_flat_sq, XP.length_flat_pcells] at hlen2
  have hpar := XP.len_filter_parity LP
  have hLPev : (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0 := by omega
  obtain ⟨hlpb, hbig⟩ := G.lp_bounds
  have hLPin : ∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < B + 205 := fun p hp =>
    ⟨(hlpb p hp).1, (hlpb p hp).2, by have := (G.lp_info hp).2.2; omega⟩
  obtain ⟨SQW, hWperm, hWsq, hWbig, hWcard⟩ := hW LP (B + 205) hGP.2.2.2.1 hLPin hbig hLPodd hLPev
  have hLP10 := XP.LP_length_le LP hGP.2.2.2.1 hlpb hbig hLPodd hLPev
  have hsplit : List.range' (B + 1) 312 = List.range' (B + 1) 204 ++ List.range' (B + 205) 108 := by
    rw [List.range'_append]
  have hperm0 : ((SQ ++ SQW).flatMap sqList ++ List.range' (B + 1) 204).Perm E := by
    refine List.Perm.trans ?_ hEperm.symm
    rw [hsplit, List.perm_iff_count]
    intro z
    have c1 := List.perm_iff_count.1 hGP.1 z
    have c3 := List.perm_iff_count.1 hWperm z
    simp only [List.flatMap_append, List.count_append] at c1 c3 ⊢
    omega
  have hcellE : ∀ c ∈ (SQ ++ SQW).flatMap sqList, c ∈ E := fun c hc =>
    hperm0.subset (List.mem_append_left _ hc)
  obtain ⟨Lad, Rest, hp, hsq, hLad, hLl, hLB, hC, hS, hRest, hR1, htw⟩ :=
    hR E L A hi Atop kh B SQ LP SQW hA hA₁ hroom hhi2 (by omega) hAAt hAt100 hEmem hRun hEtop G hLP10 hWperm
      hWsq hWbig hWcard hcellE hhiE (by
        have := hperm0.length_eq
        rw [List.length_append, length_flat_sq, List.length_range'] at this
        omega)
  have hcells := blocks_cells (B + 1) 50
  rw [show 4 + 4 * 50 = 204 by rfl] at hcells
  refine ⟨(B + 1, B + 1 + 1, B + 1 + 2, B + 1 + 3), Lad, fillBlocks (B + 1 + 4) 50, Rest, ?_, ?_,
    ?_, hLad, fillBlocks_blk _ _, by rw [fillBlocks_length], hLl, hLB, hC, hS, hRest, hR1, htw⟩
  · refine List.Perm.trans ?_ hperm0
    rw [List.perm_iff_count]
    intro z
    have c1 := List.perm_iff_count.1 hp z
    have c2 := congrArg (List.count z) hcells
    simp only [List.flatMap_cons, List.flatMap_append, List.count_append] at c1 c2 ⊢
    omega
  · intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | (hq | hq) | hq
    · simp [SqN, IsSq]; omega
    · exact hsq q (List.mem_append_left _ hq)
    · exact XP.blk_sqn (fillBlocks_blk _ _ q hq)
    · exact hsq q (List.mem_append_right _ hq)
  · simp [IsBlk, IsSq]; omega

theorem ladSpec_ofU (A₀ A₁ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hP : LadPickU A₀ A₁ LB)
    (hT : TwinCount A₀ tw TB LB) : LadSpecU A₀ A₁ tw TB LB := by
  intro E L A hi Atop kh B SQ LP SQW hA hA₁ hroom hhi2 hB hAAt hAt100 hEmem hRun hEtop G hLP10 hWperm hWsq hWbig
    hWcard hcellE hhiE hlenE
  obtain ⟨Lad, R1, hp1, hsq1, hord, hLl, hLB, hC, hS, hNEED⟩ :=
    hP E L A hi Atop kh B SQ LP hA hA₁ hroom hhi2 hB hAAt hAt100 hEmem hRun hEtop G
  have hpart := (List.filter_append_perm (fun q => decide (sqP q = 1)) SQ).flatMap_right sqList
  have hpermF : ((Lad ++ (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1)).flatMap
      sqList).Perm ((SQ ++ SQW).flatMap sqList) := by
    rw [List.perm_iff_count]
    intro z
    have c1 := List.perm_iff_count.1 hp1 z
    have c2 := List.perm_iff_count.1 hpart z
    simp only [List.flatMap_append, List.count_append] at c1 c2 ⊢
    omega
  have hR1L : ∀ c ∈ R1.flatMap sqList, c ∈ L := by
    intro c hc
    have h1 : c ∈ (Lad ++ R1).flatMap sqList := by
      rw [List.flatMap_append]; exact List.mem_append_right _ hc
    have h2 := hp1.subset h1
    have h3 : c ∈ SQ.flatMap sqList := by
      obtain ⟨q, hq, hcq⟩ := List.mem_flatMap.1 h2
      exact List.mem_flatMap.2 ⟨q, (List.mem_filter.1 hq).1, hcq⟩
    exact G.hGP.1.symm.subset (List.mem_append_left _ h3)
  have htw := hT E L A hi Atop kh B SQ LP SQW R1 hA (by omega) hhi2 hB hAAt hAt100 hEmem G hLP10 hWperm
    hWsq hWcard (fun q hq => hsq1 q (List.mem_append_right _ hq)) hord hR1L hhiE hlenE
    (by have := hp1.length_eq; rw [length_flat_sq, length_flat_sq, List.length_append] at this; omega)
    (by have := hp1.length_eq; rw [length_flat_sq, length_flat_sq, List.length_append] at this; omega)
  have hcellR : ∀ q ∈ Lad ++ (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1),
      ∀ c ∈ sqList q, c ∈ E := fun q hq c hc =>
    hcellE c (hpermF.subset (List.mem_flatMap.2 ⟨q, hq, hc⟩))
  have hsqR : ∀ q ∈ SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1,
      SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ (q ∈ SQW ∨ sqP q ≤ 10) := by
    intro q hq
    simp only [List.mem_append, List.mem_filter] at hq
    rcases hq with (⟨hq, -⟩ | hq) | hq
    · have := G.sq_bounds hq; exact ⟨this.1, this.2.1, by omega, Or.inr this.2.2⟩
    · have := hWsq q hq; exact ⟨this.1, this.2.1, this.2.2, Or.inl hq⟩
    · have := hsq1 q (List.mem_append_right _ hq)
      simp only [sqP]; exact ⟨this.1, by omega, by omega, Or.inr (by omega)⟩
  refine ⟨Lad, SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1, hpermF, ?_,
    fun q hq => (hsq1 q (List.mem_append_left _ hq)).2, hLl, hLB, hC, hS, ?_, ?_, htw⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (hsq1 q (List.mem_append_left _ hq)).1
    · exact (hsqR q hq).1
  · intro q hq
    obtain ⟨⟨hsq, hq1, hq2⟩, hp1, hp2, -⟩ := hsqR q hq
    have h1 := hEmem _ (hcellR q (List.mem_append_right _ hq) q.1 (by simp [sqList]))
    have h2 := hEmem _ (hcellR q (List.mem_append_right _ hq) q.2.2.2 (by simp [sqList]))
    simp only [IsSq] at hsq
    simp only [sqQ]
    refine ⟨hp1, hp2, ?_⟩
    omega
  · rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
    have e1 : (SQ.filter (fun q => !decide (sqP q = 1))).filter (fun q => 10 < sqP q) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have := (hsqR q (List.mem_append_left _ (List.mem_append_left _ hq))).2.2.2
      have := (G.sq_bounds (List.mem_filter.1 hq).1).2.2
      simp only [decide_eq_true_eq]; omega
    have e2 : R1.filter (fun q => 10 < sqP q) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have := (hsq1 q (List.mem_append_right _ hq)).2
      simp [sqP, this]
    rw [e1, e2]
    simpa using hWbig

theorem w1_of_specsUU (n₁ n₂ A₀ A₁ R c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hA₀ : 1280 ≤ A₀)
    (hL : LayoutW n₁ A₀ R) (hX : XSpecWU A₀ A₁ R tw TB LB) (hN : NumWU A₀ A₁ c₁ c₂ c₃ TB LB)
    (hAn : ∀ n r A, n < n₂ → r = n % 4 →
      (coreL r).length + (coreR r).length + 4 * gcount r A = n → A ≤ A₁)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → n < n₂ → Nonempty (Solution n) := by
  intro n hn hn2
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hA, hroom, hsw, hE, hB⟩ := hL n hn
  unfold LayoutBody at hB
  dsimp only at hB
  obtain ⟨hr, hcore, hperm, hgads, hn4, hElen, -, -, -, -, -, -, -, hodd, hgc, hcnt, -, -, hN2, -⟩ := hB
  have hEdef : expList A (2 * n) (coreJ r) Del Add =
      ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (2 * n - coreJ r - A)).filter (fun x => x ∉ Del)) := rfl
  have hEnd : (expList A (2 * n) (coreJ r) Del Add).Nodup := by
    rw [hEdef]
    exact (hperm.nodup_iff.2 List.nodup_range').of_append_right
  have hc13 := (core_length (r := r) (by rw [hr]; exact Nat.mod_lt _ (by norm_num))).2.2
  have hhiE : 2 * n - coreJ r ≤ 2 * (expList A (2 * n) (coreJ r) Del Add).length + 26 := by
    rw [hEdef, hElen]; omega
  obtain ⟨blk0, Lad, Fill, Rest, hQperm, hsq, hb0, hLad, hFill, hFl, hLl, hLB, hC, hS, hRest,
      hR1, htw⟩ :=
    hX A (2 * n - coreJ r) Atop kh Del (expList A (2 * n) (coreJ r) Del Add) hA (hAn n r A hn2 hr (by rw [← hgc]; exact hn4)) hroom
      (by omega) hEnd (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd) hE
      (fun z hz hzA => ER.run_in_window (ER.del_sparse hsw (by omega)) hz hzA) hhiE
  have c1 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile6.1 _ tile6.2
  have c2 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile10.1 _ tile10.2
  have c3 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile18.1 _ tile18.2
  have cs := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile32.1 _ tile32.2
  rw [show V4.val (1, 1, 0, 0) = 6 by decide] at c1
  rw [show V4.val (1, 0, 1, 0) = 10 by decide] at c2
  rw [show V4.val (1, 2, 0, 0) = 18 by decide] at c3
  rw [show V4.val (5, 0, 0, 0) = 32 by decide] at cs
  obtain ⟨n6, n10, n18, n32, hT⟩ := hN A hA (hAn n r A hn2 hr (by rw [← hgc]; exact hn4))
  have hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll := by
    intro g hg
    obtain ⟨h1, h2, h3, -⟩ := hgads g hg
    exact ⟨⟨h2.1, h3⟩, (typ_mem_of h1).1⟩
  have hlen : gads.length = 1 + Lad.length + Fill.length + Rest.length := by
    have h := hQperm.length_eq
    rw [length_flat_sq, hEdef, hElen] at h
    simp only [List.length_cons, List.length_append] at h
    omega
  obtain ⟨gs, hgsok, hgsbal, hgsperm⟩ :=
    hZ gads blk0 Lad Fill Rest hg hsq hb0 hLad hFill hFl hLl hC hS hRest hR1 hlen
      (by unfold cntTy; omega) (by unfold cntTy; omega) (by unfold cntTy; omega)
      (by unfold cntTy; omega) (by unfold cntTy; omega)
  refine solution_of_QGs n _ _ hcore gs hgsok hgsbal ?_
  refine (List.Perm.append_left _ (hgsperm.trans (List.Perm.append_left _ hQperm))).trans ?_
  rw [hEdef, ← List.append_assoc]
  exact hperm

theorem w1_of_partsLUU (n₁ n₂ A₀ A₁ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB : ℕ → ℕ) (ℓ : ℕ)
    (hA₀ : 10010 ≤ A₀) (hℓ : ℓ ≤ 95)
    (hL : LayoutW n₁ A₀ 457) (hP : LadPickU A₀ A₁ (fun _ => ℓ)) (hT : TwinCountQ A₀ tw TB)
    (hN : NumWU A₀ A₁ c₁ c₂ c₃ TB (fun _ => ℓ))
    (hAn : ∀ n r A, n < n₂ → r = n % 4 →
      (coreL r).length + (coreR r).length + 4 * gcount r A = n → A ≤ A₁)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → n < n₂ → Nonempty (Solution n) :=
  w1_of_specsUU n₁ n₂ A₀ A₁ 457 c₁ c₂ c₃ tw TB (fun _ => ℓ) (by omega) hL
    (xSpecW_ofFU A₀ A₁ tw TB _ windowSpec
      (ladSpec_ofU A₀ A₁ tw TB _ hP (twinCount_of_Q A₀ tw TB _ hA₀ (fun _ => hℓ) hT))) hN hAn hZ

end W1
end PowerProducts

#print axioms PowerProducts.W1.w1_of_partsLUU
