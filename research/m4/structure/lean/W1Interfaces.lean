import PowerProducts.M3Interfaces
import PowerProducts.M3Specs
import PowerProducts.LemmaZM3
import PowerProducts.ExpPartitionM3

/-!
# W1: interfaces and composition (research/m4/structure/w0_proof.md)

Scratch module (not part of the Lake library). Every `…W` below is a *definition of a `Prop`*;
`w1_of_specs` is a real theorem: if the specs hold, every `n ≥ n₁` has a solution.

W1 = M3's layout and balance back end with a new exponent partition:
* `LayoutW n₁ A₀` (I4): `layout_m3e`'s conclusion for small A, without M3's room facts, with the
  only room W1 needs: `A + 210 ≤ hi` (windows 108 above `Atop ≤ A + 100`).
* `XSpecW A₀ tw TB LB` (I1 + I3 + windows): squares of `E` = rung-0 block, floating ladder `Lad`
  (gap-1 pairs at any distance; at most `LB A` squares), ≥ 50 `Fill` blocks taken anywhere in `E`,
  and `Rest` with twin count `tw Rest ≤ TB A`.
* `ZSpecW tw c₁ c₂ c₃`: `ZSpec` with the twinless count abstracted (`tw`; quads: Stage-1 agent's
  `ZSpec4`) and the target table abstracted (greedy X signs: H2). `ZSpec` itself is the instance
  `tw = twinlessNB`, `(c₁, c₂, c₃) = (221, 105, 93)` (`zSpecW_m3`, from `lemmaZ_m3`).
* `NumW`: the numeric conditions (targets, star pair, (T)).
-/

namespace PowerProducts
namespace W1

open M3I

/-- **Z, abstracted.** Exactly `M3I.ZSpec` with `twinlessNB` replaced by `tw` and the target
table `(221, 105, 93)` by `(c₁, c₂, c₃)`. -/
def ZSpecW (tw : List Quad → ℕ) (c₁ c₂ c₃ : ℕ) : Prop :=
  ∀ (gads : List (Tile × ℕ)) (blk0 : Quad) (Lad Fill Rest : List Quad),
    (∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll) →
    (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) →
    IsBlk blk0 → (∀ q ∈ Lad, q.2.1 = q.1 + 1) → (∀ q ∈ Fill, IsBlk q) → 50 ≤ Fill.length →
    33 ≤ Lad.length →
    (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) →
    310 ≤ (Lad.map sqQ).sum →
    (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) →
    (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 →
    gads.length = 1 + Lad.length + Fill.length + Rest.length →
    2 ≤ cntTy gads typStar →
    c₁ ≤ cntTy gads typAB1 → c₂ ≤ cntTy gads typAB2 → c₃ ≤ cntTy gads typAB3 →
    tw Rest + Lad.length + 5 ≤ cntTy gads typAB1 + cntTy gads typAB2 + cntTy gads typAB3 →
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm
        (gads.flatMap (fun g => gadNums g.1 g.2) ++ (blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList)

/-- M3's balance node is the instance `tw = twinlessNB`, table `(221, 105, 93)`. -/
theorem zSpecW_m3 : ZSpecW twinlessNB 221 105 93 := lemmaZ_m3

/-- **I4: layout for small A.** The conclusion of `layout_m3e` without `LowFacts`, plus the room
W1 needs (`A + 210 ≤ hi`, so that the 108-cell patch fits above `Atop ≤ A + 100`). -/
def LayoutW (n₁ A₀ : ℕ) : Prop :=
  ∀ n, n₁ ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    A₀ ≤ A ∧ A + 210 ≤ 2 * n - coreJ r ∧ SWBlock r A Del Add Atop ∧
    EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    LayoutBody n r A gads Del Add

/-- **X for W1 (I1 + I3 + windows/parity).** The exponent partition: rung-0 block, floating
ladder (squares made of two gap-1 pairs, anywhere), filler blocks (anywhere in `E`), `Rest`.
`LB A` bounds the ladder length, `TB A` the twin count `tw` of `Rest`. -/
def XSpecW (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (A hi Atop kh : ℕ) (Del E : List ℕ),
    A₀ ≤ A → A + 210 ≤ hi → hi ≤ 2 * A + 26 → E.Nodup → E.length % 4 = 0 →
    (E.countP (fun x => x % 2 = 1)) % 2 = 0 → EFacts A hi Del E Atop kh →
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

/-- **Numeric conditions**: targets, a star pair, and (T): `TB + LB + 5 + 6 ≤ Φ₆ + Φ₁₀ + Φ₁₈`. -/
def NumW (A₀ c₁ c₂ c₃ : ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ A, A₀ ≤ A → c₁ + 2 ≤ roughCount (A / 6) ∧ c₂ + 2 ≤ roughCount (A / 10) ∧
    c₃ + 2 ≤ roughCount (A / 18) ∧ 4 ≤ roughCount (A / 32) ∧
    TB A + LB A + 5 + 6 ≤ roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18)

/-- **M for W1.** -/
theorem w1_of_specs (n₁ A₀ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀) (hX : XSpecW A₀ tw TB LB) (hN : NumW A₀ c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → Nonempty (Solution n) := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hA, hroom, -, hE, hB⟩ := hL n hn
  unfold LayoutBody at hB
  dsimp only at hB
  obtain ⟨-, hcore, hperm, hgads, -, hElen, -, -, -, -, -, -, -, hodd, -, hcnt, -, -, hN2, -⟩ := hB
  have hEdef : expList A (2 * n) (coreJ r) Del Add =
      ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (2 * n - coreJ r - A)).filter (fun x => x ∉ Del)) := rfl
  have hEnd : (expList A (2 * n) (coreJ r) Del Add).Nodup := by
    rw [hEdef]
    exact (hperm.nodup_iff.2 List.nodup_range').of_append_right
  obtain ⟨blk0, Lad, Fill, Rest, hQperm, hsq, hb0, hLad, hFill, hFl, hLl, hLB, hC, hS, hRest,
      hR1, htw⟩ :=
    hX A (2 * n - coreJ r) Atop kh Del (expList A (2 * n) (coreJ r) Del Add) hA hroom
      (by omega) hEnd (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd) hE
  have c1 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile6.1 _ tile6.2
  have c2 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile10.1 _ tile10.2
  have c3 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile18.1 _ tile18.2
  have cs := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile32.1 _ tile32.2
  rw [show V4.val (1, 1, 0, 0) = 6 by decide] at c1
  rw [show V4.val (1, 0, 1, 0) = 10 by decide] at c2
  rw [show V4.val (1, 2, 0, 0) = 18 by decide] at c3
  rw [show V4.val (5, 0, 0, 0) = 32 by decide] at cs
  obtain ⟨n6, n10, n18, n32, hT⟩ := hN A hA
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


/-! ## X for W1, reduced to a reshape step

`xSpecW_of` proves `XSpecW` from M3's proven pieces (gap pairing `gp_aux` on `E ∩ [1, B]` with
`B = hi − 108`, windows `WindowSpec` on the patch `(B, hi]`) and one new node `ReshapeSpec`:
re-cut the gap squares and window squares into rung-0 block, floating ladder, Fill and Rest.
`ReshapeSpec` is where the new mathematics lives (floating ladder: H3; Fill blocks inside E:
H1/H3; twin count `tw` with quads: Stage-1 agent). -/

/-- **Reshape (I1 + I3).** Input: the gap-pairing setting `GSet` on `E ∩ [1, B]`, `B + 108 = hi`,
and the window squares `SQW` of the patch. Output: a re-cut of the same cells. -/
def ReshapeSpec (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)) (SQW : List Quad),
    A₀ ≤ A → A + 210 ≤ hi → hi ≤ 2 * A + 26 → B + 108 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) →
    XP.GSet E L A hi Atop kh B SQ LP → LP.length ≤ 10 →
    (SQW.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' (B + 1) 108) →
    (∀ q ∈ SQW, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) →
    (SQW.filter (fun q => 10 < sqP q)).length ≤ 1 →
    ((SQW.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5 →
    ∃ (blk0 : Quad) (Lad Fill Rest : List Quad),
      ((blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList).Perm ((SQ ++ SQW).flatMap sqList) ∧
      (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) ∧
      IsBlk blk0 ∧ (∀ q ∈ Lad, q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧ 50 ≤ Fill.length ∧
      33 ≤ Lad.length ∧ Lad.length ≤ LB A ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧
      (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ (Lad.map sqQ).sum + 1) ∧
      (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      tw Rest ≤ TB A

theorem xSpecW_of (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hW : WindowSpec)
    (hR : ReshapeSpec A₀ tw TB LB) : XSpecW A₀ tw TB LB := by
  intro A hi Atop kh Del E hA hroom hhi2 hEnd hE4 hEodd hEF
  obtain ⟨-, hAAt, hAt100, -, hEmem, hEtop, -, -, hEgap⟩ := hEF
  set B := hi - 108 with hBdef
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
  have hnd2 : (L ++ List.range' (B + 1) 108).Nodup := by
    refine List.nodup_append.2 ⟨hLnd, List.nodup_range', ?_⟩
    intro a ha b hb
    rw [hLmem] at ha
    rw [List.mem_range'_1] at hb
    omega
  have hEperm : E.Perm (L ++ List.range' (B + 1) 108) := by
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
  have hc := XP.countP_odd_range' (B + 1) 54
  rw [show 2 * 54 = 108 by rfl] at hc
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
  have hLPin : ∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < B + 1 := fun p hp =>
    ⟨(hlpb p hp).1, (hlpb p hp).2, by have := (G.lp_info hp).2.2; omega⟩
  obtain ⟨SQW, hWperm, hWsq, hWbig, hWcard⟩ := hW LP (B + 1) hGP.2.2.2.1 hLPin hbig hLPodd hLPev
  have hLP10 := XP.LP_length_le LP hGP.2.2.2.1 hlpb hbig hLPodd hLPev
  have hperm0 : ((SQ ++ SQW).flatMap sqList).Perm E := by
    refine List.Perm.trans ?_ hEperm.symm
    rw [List.perm_iff_count]
    intro z
    have c1 := List.perm_iff_count.1 hGP.1 z
    have c3 := List.perm_iff_count.1 hWperm z
    simp only [List.flatMap_append, List.count_append] at c1 c3 ⊢
    omega
  obtain ⟨blk0, Lad, Fill, Rest, hp, rest⟩ :=
    hR E L A hi Atop kh B SQ LP SQW hA hroom hhi2 (by omega) hAAt hAt100 hEmem G hLP10 hWperm
      hWsq hWbig hWcard
  exact ⟨blk0, Lad, Fill, Rest, hp.trans hperm0, rest⟩

/-- **W1 from its open nodes.** Layout for small A (I4), the reshape (I1 + I3, quads' twin count),
the numeric conditions and the balance node. Windows are M3's (windowSpec, PROVEN). -/
theorem w1_of_parts (n₁ A₀ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀) (hR : ReshapeSpec A₀ tw TB LB) (hN : NumW A₀ c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → Nonempty (Solution n) :=
  w1_of_specs n₁ A₀ c₁ c₂ c₃ tw TB LB hL (xSpecW_of A₀ tw TB LB windowSpec hR) hN hZ

end W1
end PowerProducts

#print axioms PowerProducts.W1.w1_of_specs
#print axioms PowerProducts.W1.zSpecW_m3
#print axioms PowerProducts.W1.xSpecW_of
#print axioms PowerProducts.W1.w1_of_parts
