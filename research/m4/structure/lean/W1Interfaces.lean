import PowerProducts.M3Interfaces
import PowerProducts.M3Specs
import PowerProducts.LemmaZM3
import PowerProducts.ExpPartitionM3

/-!
# W1: interfaces and composition (research/m4/structure/w0_proof.md)

Scratch module (not part of the Lake library). Every `…W` below is a *definition of a `Prop`*;
`w1_of_specs` is a real theorem: if the specs hold, every `n ≥ n₁` has a solution.

W1 = M3's layout and balance back end with a new exponent partition:
* `LayoutW n₁ A₀ R` (I4): `layout_m3e`'s conclusion for small A, without M3's room facts, with
  room `A + R ≤ hi` (R = 210: windows 108 above `Atop ≤ A + 100`; R = 412: also 51 blocks).
* `XSpecW A₀ R tw TB LB` (I1 + I3 + windows): squares of `E` = rung-0 block, floating ladder `Lad`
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
def LayoutW (n₁ A₀ R : ℕ) : Prop :=
  ∀ n, n₁ ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    A₀ ≤ A ∧ A + R ≤ 2 * n - coreJ r ∧ SWBlock r A Del Add Atop ∧
    EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    LayoutBody n r A gads Del Add

/-- **X for W1 (I1 + I3 + windows/parity).** The exponent partition: rung-0 block, floating
ladder (squares made of two gap-1 pairs, anywhere), filler blocks (anywhere in `E`), `Rest`.
`LB A` bounds the ladder length, `TB A` the twin count `tw` of `Rest`. -/
def XSpecW (A₀ R : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (A hi Atop kh : ℕ) (Del E : List ℕ),
    A₀ ≤ A → A + R ≤ hi → hi ≤ 2 * A + 26 → E.Nodup → E.length % 4 = 0 →
    (E.countP (fun x => x % 2 = 1)) % 2 = 0 → EFacts A hi Del E Atop kh →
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

/-- **Numeric conditions**: targets, a star pair, and (T): `TB + LB + 5 + 6 ≤ Φ₆ + Φ₁₀ + Φ₁₈`. -/
def NumW (A₀ c₁ c₂ c₃ : ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ A, A₀ ≤ A → c₁ + 2 ≤ roughCount (A / 6) ∧ c₂ + 2 ≤ roughCount (A / 10) ∧
    c₃ + 2 ≤ roughCount (A / 18) ∧ 4 ≤ roughCount (A / 32) ∧
    TB A + LB A + 5 + 6 ≤ roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18)

/-- **M for W1.** -/
theorem w1_of_specs (n₁ A₀ R c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀ R) (hX : XSpecW A₀ R tw TB LB) (hN : NumW A₀ c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → Nonempty (Solution n) := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hA, hroom, -, hE, hB⟩ := hL n hn
  unfold LayoutBody at hB
  dsimp only at hB
  obtain ⟨hr, hcore, hperm, hgads, hn4, hElen, -, -, -, -, -, -, -, hodd, -, hcnt, -, -, hN2, -⟩ := hB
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
    hX A (2 * n - coreJ r) Atop kh Del (expList A (2 * n) (coreJ r) Del Add) hA hroom
      (by omega) hEnd (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd) hE hhiE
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
    (hR : ReshapeSpec A₀ tw TB LB) : XSpecW A₀ 210 tw TB LB := by
  intro A hi Atop kh Del E hA hroom hhi2 hEnd hE4 hEodd hEF hhiE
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
    (hL : LayoutW n₁ A₀ 210) (hR : ReshapeSpec A₀ tw TB LB) (hN : NumW A₀ c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → Nonempty (Solution n) :=
  w1_of_specs n₁ A₀ 210 c₁ c₂ c₃ tw TB LB hL (xSpecW_of A₀ tw TB LB windowSpec hR) hN hZ


/-! ## Phase 1a: Fill from the top interval (room `A + 412 ≤ hi`)

`xSpecW_ofF`: cut `E ∩ [1, B]` with `B = hi − 312`; the 204 cells `(B, B + 204]` (all in `E`,
`Atop ≤ B`) are the rung-0 block and 50 Fill blocks, explicitly; the 108 cells above are M3's
window patch. What is left is `LadSpec`: the floating ladder from `SQ ++ SQW` and the twin count.
`LadSpec` splits further into `LadPick` (H3: ladder from the gap-1 squares of `SQ`, the other
gap-1 pairs re-matched with ordered disjoint hulls) and `TwinCount` (the twin count of
`SQ.filter (p ≠ 1) ++ SQW ++ R1`, an explicit hypothesis until the quad lemmas are in). -/

/-- `m` consecutive blocks `(s + 4j, …, s + 4j + 3)`, `j < m`. -/
def fillBlocks (s : ℕ) : ℕ → List Quad
  | 0 => []
  | m + 1 => fillBlocks s m ++ [(s + 4 * m, s + 4 * m + 1, s + 4 * m + 2, s + 4 * m + 3)]

theorem fillBlocks_length (s : ℕ) : ∀ m, (fillBlocks s m).length = m
  | 0 => rfl
  | m + 1 => by simp [fillBlocks, fillBlocks_length s m]

theorem fillBlocks_blk (s : ℕ) : ∀ m, ∀ q ∈ fillBlocks s m, IsBlk q
  | 0 => by simp [fillBlocks]
  | m + 1 => by
    intro q hq
    simp only [fillBlocks, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact fillBlocks_blk s m q hq
    · simp [IsBlk, IsSq]; omega

theorem fillBlocks_cells (s : ℕ) : ∀ m, (fillBlocks s m).flatMap sqList = List.range' s (4 * m)
  | 0 => rfl
  | m + 1 => by
    rw [fillBlocks, List.flatMap_append, fillBlocks_cells s m,
      show 4 * (m + 1) = 4 * m + 4 by ring, ← List.range'_append]
    simp [sqList, List.range'_succ]

/-- Cells of `[s, s + 4m)` with `m + 1` blocks: rung-0 block `(s, …, s + 3)` and `fillBlocks`. -/
theorem blocks_cells (s m : ℕ) :
    sqList (s, s + 1, s + 2, s + 3) ++ (fillBlocks (s + 4) m).flatMap sqList =
      List.range' s (4 + 4 * m) := by
  rw [fillBlocks_cells, ← List.range'_append]
  simp [sqList, List.range'_succ]

/-- **Ladder + twin count (phase 1a).** Input as `ReshapeSpec`, with `B + 312 = hi` and the window
patch at `B + 205`; all cells of `SQ ++ SQW` lie in `E`. Output: ladder `Lad` and `Rest`, a re-cut
of the cells of `SQ ++ SQW`. -/
def LadSpec (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)) (SQW : List Quad),
    A₀ ≤ A → A + 412 ≤ hi → hi ≤ 2 * A + 26 → B + 312 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) →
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

/-- **X for W1, phase 1a: proven from `WindowSpec` and `LadSpec`** (room `A + 412 ≤ hi`). -/
theorem xSpecW_ofF (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hW : WindowSpec)
    (hR : LadSpec A₀ tw TB LB) : XSpecW A₀ 412 tw TB LB := by
  intro A hi Atop kh Del E hA hroom hhi2 hEnd hE4 hEodd hEF hhiE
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
    hR E L A hi Atop kh B SQ LP SQW hA hroom hhi2 (by omega) hAAt hAt100 hEmem G hLP10 hWperm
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

/-- **W1, phase 1a, from its open nodes.** -/
theorem w1_of_partsF (n₁ A₀ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀ 412) (hR : LadSpec A₀ tw TB LB) (hN : NumW A₀ c₁ c₂ c₃ TB LB)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → Nonempty (Solution n) :=
  w1_of_specs n₁ A₀ 412 c₁ c₂ c₃ tw TB LB hL (xSpecW_ofF A₀ tw TB LB windowSpec hR) hN hZ


/-! ### `LadSpec` split: ladder (H3) and twin count (quads)

`R1` = the gap-1 squares of `SQ` that are not used by the ladder, re-matched with ordered
disjoint hulls (e.g. consecutively). `Rest = SQ.filter (p ≠ 1) ++ SQW ++ R1`. -/

/-- **Floating ladder (H3, I3 form).** From the gap-1 squares of the gap pairing `SQ`: a ladder
`Lad` and the re-matched remainder `R1` (same cells), with `ΣQ + 1 + ⌈A/6⌉ ≥ hi` (so every square
of `E` has `q ≤ ΣQ + 1`). -/
def LadPick (A₀ : ℕ) (LB : ℕ → ℕ) : Prop :=
  ∀ (E L : List ℕ) (A hi Atop kh B : ℕ) (SQ : List Quad) (LP : List (ℕ × ℕ)),
    A₀ ≤ A → A + 412 ≤ hi → hi ≤ 2 * A + 26 → B + 312 = hi → A ≤ Atop → Atop ≤ A + 100 →
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) →
    XP.GSet E L A hi Atop kh B SQ LP →
    ∃ (Lad R1 : List Quad),
      ((Lad ++ R1).flatMap sqList).Perm ((SQ.filter (fun q => sqP q = 1)).flatMap sqList) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      33 ≤ Lad.length ∧ Lad.length ≤ LB A ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧ hi ≤ (Lad.map sqQ).sum + 1 + (A + 5) / 6

/-- **Twin count (explicit hypothesis; quads: Stage-1 agent).** For every re-matched gap-1
remainder `R1` (ordered disjoint hulls, cells in `L`), the twin count of
`Rest = SQ.filter (p ≠ 1) ++ SQW ++ R1` is at most `TB A`. -/
def TwinCount (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) : Prop :=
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
    hi ≤ 2 * E.length + 26 → 4 * (SQ ++ SQW).length + 204 = E.length →
    R1.length ≤ (SQ.filter (fun q => sqP q = 1)).length →
    (SQ.filter (fun q => sqP q = 1)).length ≤ R1.length + LB A →
    tw (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤ TB A

/-- **`LadSpec` from the ladder (H3) and the twin count.** -/
theorem ladSpec_of (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hP : LadPick A₀ LB)
    (hT : TwinCount A₀ tw TB LB) : LadSpec A₀ tw TB LB := by
  intro E L A hi Atop kh B SQ LP SQW hA hroom hhi2 hB hAAt hAt100 hEmem G hLP10 hWperm hWsq hWbig
    hWcard hcellE hhiE hlenE
  obtain ⟨Lad, R1, hp1, hsq1, hord, hLl, hLB, hC, hS, hNEED⟩ :=
    hP E L A hi Atop kh B SQ LP hA hroom hhi2 hB hAAt hAt100 hEmem G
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
  have htw := hT E L A hi Atop kh B SQ LP SQW R1 hA hroom hhi2 hB hAAt hAt100 hEmem G hLP10 hWperm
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

/-- **W1 phase 1a from the open nodes**: layout (room 412), ladder (H3), twin count, numerics,
balance. -/
theorem w1_of_partsL (n₁ A₀ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀ 412) (hP : LadPick A₀ LB) (hT : TwinCount A₀ tw TB LB)
    (hN : NumW A₀ c₁ c₂ c₃ TB LB) (hZ : ZSpecW tw c₁ c₂ c₃) :
    ∀ n, n₁ ≤ n → Nonempty (Solution n) :=
  w1_of_partsF n₁ A₀ c₁ c₂ c₃ tw TB LB hL (ladSpec_of A₀ tw TB LB hP hT) hN hZ

/-! ## NumW: the numeric conditions from `roughCount_bound` -/

/-- **NumW from linear inequalities** (`8x ≤ 35 Φ(x) + 53`). The targets are checked at `A₀`
(monotone); (T) is a hypothesis linear in `A / 6`, `A / 10`, `A / 18`. -/
theorem numW_of (A₀ c₁ c₂ c₃ : ℕ) (TB LB : ℕ → ℕ)
    (h6 : 35 * (c₁ + 2) + 53 ≤ 8 * (A₀ / 6)) (h10 : 35 * (c₂ + 2) + 53 ≤ 8 * (A₀ / 10))
    (h18 : 35 * (c₃ + 2) + 53 ≤ 8 * (A₀ / 18)) (h32 : 193 ≤ 8 * (A₀ / 32))
    (hT : ∀ A, A₀ ≤ A → 35 * (TB A + LB A + 11) + 159 ≤ 8 * (A / 6) + 8 * (A / 10) + 8 * (A / 18)) :
    NumW A₀ c₁ c₂ c₃ TB LB := by
  intro A hA
  have m6 : A₀ / 6 ≤ A / 6 := Nat.div_le_div_right hA
  have m10 : A₀ / 10 ≤ A / 10 := Nat.div_le_div_right hA
  have m18 : A₀ / 18 ≤ A / 18 := Nat.div_le_div_right hA
  have m32 : A₀ / 32 ≤ A / 32 := Nat.div_le_div_right hA
  have b6 := (roughCount_bound (A / 6)).1
  have b10 := (roughCount_bound (A / 10)).1
  have b18 := (roughCount_bound (A / 18)).1
  have b32 := (roughCount_bound (A / 32)).1
  have := hT A hA
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **NumW with constant bounds** `TB = t`, `LB = l`: everything is checked at `A₀`. -/
theorem numW_const (A₀ c₁ c₂ c₃ t l : ℕ)
    (h6 : 35 * (c₁ + 2) + 53 ≤ 8 * (A₀ / 6)) (h10 : 35 * (c₂ + 2) + 53 ≤ 8 * (A₀ / 10))
    (h18 : 35 * (c₃ + 2) + 53 ≤ 8 * (A₀ / 18)) (h32 : 193 ≤ 8 * (A₀ / 32))
    (hT : 35 * (t + l + 11) + 159 ≤ 8 * (A₀ / 6) + 8 * (A₀ / 10) + 8 * (A₀ / 18)) :
    NumW A₀ c₁ c₂ c₃ (fun _ => t) (fun _ => l) := by
  refine numW_of A₀ c₁ c₂ c₃ _ _ h6 h10 h18 h32 (fun A hA => ?_)
  have m6 : A₀ / 6 ≤ A / 6 := Nat.div_le_div_right hA
  have m10 : A₀ / 10 ≤ A / 10 := Nat.div_le_div_right hA
  have m18 : A₀ / 18 ≤ A / 18 := Nat.div_le_div_right hA
  omega

/-- Example: the M3 target table at `A₀ = 7614` (`A₀ / 18 = 423`). -/
example : 35 * (93 + 2) + 53 ≤ 8 * (7614 / 18) ∧ 35 * (221 + 2) + 53 ≤ 8 * (7614 / 6) ∧
    35 * (105 + 2) + 53 ≤ 8 * (7614 / 10) ∧ 193 ≤ 8 * (7614 / 32) := by decide


/-! ## TwinCountQ: the Stage-1 twin count with its premise, and the premise for the 412 route

Stage-1's `twQ` count needs `twinlessNB Rest + 91 ≤ |Rest|`. We prove it from M3's hull bound
(`GSet.twin_bound` + `hullFit_lin`, closed form, every `A ≥ 10010`), the window count, and a sum
bound for the re-matched gap-1 squares `R1` (`r1_twin`). Needs `|Lad| ≤ 95`. -/

/-- Ordered disjoint hulls inside `[lo, hi]` have total length `≤ hi + 1 − lo`. -/
theorem sum_hulls_le : ∀ (l : List Quad) (lo hi : ℕ), l.Pairwise (fun s t => s.2.2.2 < t.1) →
    (∀ q ∈ l, lo ≤ q.1 ∧ q.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ hi) →
    (l.map (fun q => q.2.2.2 + 1 - q.1)).sum ≤ hi + 1 - lo
  | [], _, _, _, _ => by simp
  | h :: t, lo, hi, hp, hin => by
    rw [List.pairwise_cons] at hp
    have hh := hin h (by simp)
    have ih := sum_hulls_le t (h.2.2.2 + 1) hi hp.2 (fun q hq => by
      have := hin q (by simp [hq]); have := hp.1 q hq; omega)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_toFinset_le (f : ℕ → ℕ) : ∀ l : List ℕ, ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
    have ih := sum_toFinset_le f l
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

/-- `m` distinct naturals `≥ 3`: `m (m + 9) ≤ 2 Σ (x + 2)`. -/
theorem distinct_sum_ge : ∀ (m : ℕ) (S : Finset ℕ), S.card = m → (∀ x ∈ S, 3 ≤ x) →
    m * (m + 9) ≤ 2 * ∑ x ∈ S, (x + 2)
  | 0, _, _, _ => by simp
  | m + 1, S, hc, h3 => by
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set M := S.max' hne
    have hM : M ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 3 M := fun x hx =>
      Finset.mem_Icc.2 ⟨h3 x hx, Finset.le_max' S x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, hc] at hcard
    have ih := distinct_sum_ge m (S.erase M) (by rw [Finset.card_erase_of_mem hM, hc]; rfl)
      (fun x hx => h3 x (Finset.mem_of_mem_erase hx))
    rw [← Finset.add_sum_erase S _ hM]
    have : (m + 1) * (m + 1 + 9) = m * (m + 9) + 2 * m + 10 := by ring
    omega

/-- **Twin bound for the re-matched gap-1 squares**: ordered disjoint hulls in `[lo, hi]`. -/
theorem r1_twin (R1 : List Quad) (lo hi : ℕ) (hsq : ∀ q ∈ R1, SqN q ∧ q.2.1 = q.1 + 1)
    (hord : R1.Pairwise (fun s t => s.2.2.2 < t.1)) (hin : ∀ q ∈ R1, lo ≤ q.1 ∧ q.2.2.2 ≤ hi) :
    twinlessNB R1 * (twinlessNB R1 + 9) ≤ 2 * (hi + 1 - lo) := by
  set N := R1.filter nonBlk with hN
  have hNsub : N.Sublist R1 := List.filter_sublist
  have hish : N.map ish = (N.map sqQ).map (fun (Q : ℕ) => ((1 : ℤ), (Q : ℤ))) := by
    rw [List.map_map]
    refine List.map_congr_left (fun q hq => ?_)
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hsq q (hNsub.subset hq)
    simp only [ish, sqQ, Function.comp, h4]
    refine Prod.ext (by push_cast; ring) ?_
    simp only; push_cast [Nat.cast_sub (show q.1 ≤ q.2.2.1 by omega)]; ring
  have ht1 : twinlessNB R1 ≤ (N.map sqQ).toFinset.card := by
    unfold twinlessNB
    rw [← hN, hish]
    refine (XP.card_oddKeys_le_toFinset _).trans ?_
    refine (Finset.card_le_card (t := (N.map sqQ).toFinset.image (fun (Q : ℕ) => ((1 : ℤ), (Q : ℤ))))
      (fun z hz => ?_)).trans Finset.card_image_le
    rw [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha)
  have h3 : ∀ x ∈ (N.map sqQ).toFinset, 3 ≤ x := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hnb := (List.mem_filter.1 hq).2
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hsq q (hNsub.subset hq)
    simp only [nonBlk, Bool.not_eq_true', decide_eq_false_iff_not, IsBlk, IsSq] at hnb
    simp only [sqQ]
    by_contra hc
    exact hnb ⟨h1, h4, by omega⟩
  have hs1 := sum_toFinset_le (fun x => x + 2) (N.map sqQ)
  have hs2 := sum_hulls_le N lo hi (hord.sublist hNsub) (fun q hq => by
    have := hin q (hNsub.subset hq); obtain ⟨⟨h1, h2, h3⟩, -⟩ := hsq q (hNsub.subset hq)
    simp only [IsSq] at h1; omega)
  have heq : ((N.map sqQ).map (fun x => x + 2)).sum = (N.map (fun q => q.2.2.2 + 1 - q.1)).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left (fun q hq => ?_)
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hsq q (hNsub.subset hq)
    simp only [IsSq] at h1
    simp only [Function.comp, sqQ]; omega
  have hd := distinct_sum_ge _ _ rfl h3
  have hmono := Nat.mul_le_mul ht1 (Nat.add_le_add_right ht1 9)
  omega

/-- **Twin count (Stage-1 form)**: as `TwinCount`, with the premise `twinlessNB Rest + 91 ≤ |Rest|`. -/
def TwinCountQ (A₀ : ℕ) (tw : List Quad → ℕ) (TB : ℕ → ℕ) : Prop :=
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
    tw (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤ TB A

/-- **The premise, closed form** (every `A ≥ 10010`, `|Lad| ≤ 95`): `hullFit_lin` per gap,
`|E| ≥ (hi − 26)/2`, and `m (m + 9) ≤ 2 (hi + 1 − ⌈A/6⌉)` for the `R1` twin count `m`. -/
theorem prem_closed (A Atop hi e L R m ℓ : ℕ) (k : ℕ → ℕ) (hA : 10010 ≤ A) (hAt : Atop ≤ A + 100)
    (hk : ∀ g, 1 ≤ g → g ≤ 10 → M3I.HullFit g ((A + 5) / 6) Atop (k g))
    (hroom : A + 412 ≤ hi) (hhiE : hi ≤ 2 * e + 26) (he : 4 * (L + R) + 204 = e)
    (hL : L ≤ ℓ) (hℓ : ℓ ≤ 95) (hm : m * (m + 9) ≤ 2 * (hi + 1 - (A + 5) / 6)) :
    ((List.range' 1 10).map k).sum + 3 + 15 + m + 91 ≤ R := by
  rw [sum_range'_ten]
  have hw := atop_le_span hAt
  have e1 := hullFit_lin (by norm_num) (by norm_num) (hk 1 (by norm_num) (by norm_num)) hw
  have e2 := hullFit_lin (by norm_num) (by norm_num) (hk 2 (by norm_num) (by norm_num)) hw
  have e3 := hullFit_lin (by norm_num) (by norm_num) (hk 3 (by norm_num) (by norm_num)) hw
  have e4 := hullFit_lin (by norm_num) (by norm_num) (hk 4 (by norm_num) (by norm_num)) hw
  have e5 := hullFit_lin (by norm_num) (by norm_num) (hk 5 (by norm_num) (by norm_num)) hw
  have e6 := hullFit_lin (by norm_num) (by norm_num) (hk 6 (by norm_num) (by norm_num)) hw
  have e7 := hullFit_lin (by norm_num) (by norm_num) (hk 7 (by norm_num) (by norm_num)) hw
  have e8 := hullFit_lin (by norm_num) (by norm_num) (hk 8 (by norm_num) (by norm_num)) hw
  have e9 := hullFit_lin (by norm_num) (by norm_num) (hk 9 (by norm_num) (by norm_num)) hw
  have e10 := hullFit_lin (by norm_num) (by norm_num) (hk 10 (by norm_num) (by norm_num)) hw
  simp only [denG, dG, uG] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hs6 : 6 * tspan A ≤ 5 * A + 612 := by unfold tspan; omega
  have hg : hi + 1 - (A + 5) / 6 + (A + 5) / 6 = hi + 1 := by omega
  have hi6 : A ≤ 6 * ((A + 5) / 6) := by omega
  by_contra hcon
  simp only [not_le] at hcon
  have h128 : 128 < m := by linarith
  have hprod : m * 138 ≤ m * (m + 9) := Nat.mul_le_mul_left m (by omega)
  linarith


/-- Dropping the gap-1 squares does not create odd shapes. -/
theorem twinlessNB_filter_p (SQ : List Quad) (hsq : ∀ q ∈ SQ, SqN q) :
    twinlessNB (SQ.filter (fun q => !decide (sqP q = 1))) ≤
      (oddKeys ((SQ.filter nonBlk).map ish)).card := by
  unfold twinlessNB
  have heq : ((SQ.filter (fun q => !decide (sqP q = 1))).filter nonBlk).map ish =
      ((SQ.filter nonBlk).map ish).filter (fun z => decide (z.1 ≠ 1)) := by
    rw [List.filter_map, List.filter_filter, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hsq q hq
    have key : sqP q = 1 ↔ (ish q).1 = 1 := by simp only [sqP, ish]; omega
    by_cases h : sqP q = 1
    · have h' : (ish q).1 = 1 := key.1 h
      simp [Function.comp, h, h']
    · have h' : (ish q).1 ≠ 1 := fun e => h (key.2 e)
      simp [Function.comp, h, h']
  rw [heq]
  refine Finset.card_le_card (fun b hb => ?_)
  rw [mem_oddKeys] at hb ⊢
  have hpos : 0 < (((SQ.filter nonBlk).map ish).filter (fun z => decide (z.1 ≠ 1))).count b := by
    omega
  have hmem := List.count_pos_iff.1 hpos
  have hb1 := (List.mem_filter.1 hmem).2
  rwa [List.count_filter (p := fun z : ℤ × ℤ => decide (z.1 ≠ 1)) (a := b) hb1] at hb

/-- **`TwinCount` from Stage-1's `TwinCountQ`** for `A₀ ≥ 10010` and `LB ≤ 95`: the premise
`twinlessNB Rest + 91 ≤ |Rest|` from `twin_bound`, the windows, `r1_twin` and `prem_closed`. -/
theorem twinCount_of_Q (A₀ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ) (hA₀ : 10010 ≤ A₀)
    (hLB : ∀ A, LB A ≤ 95) (hT : TwinCountQ A₀ tw TB) : TwinCount A₀ tw TB LB := by
  intro E L A hi Atop kh B SQ LP SQW R1 hA hroom hhi2 hB hAAt hAt100 hEmem G hLP10 hWperm hWsq
    hWcard hR1sq hR1ord hR1L hhiE hlenE hR1a hR1b
  refine hT E L A hi Atop kh B SQ LP SQW R1 hA hroom hhi2 hB hAAt hAt100 hEmem G hLP10 hWperm hWsq
    hWcard hR1sq hR1ord hR1L ?_
  have hsplit : twinlessNB (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1) ≤
      twinlessNB (SQ.filter (fun q => !decide (sqP q = 1))) + (LP.length + 5) + twinlessNB R1 := by
    unfold twinlessNB
    rw [List.filter_append, List.filter_append, List.map_append, List.map_append]
    refine (card_oddKeys_append_le _ _).trans ?_
    have h1 := card_oddKeys_append_le
      (((SQ.filter (fun q => !decide (sqP q = 1))).filter nonBlk).map ish)
      ((SQW.filter nonBlk).map ish)
    have h2 := (XP.card_oddKeys_le_toFinset ((SQW.filter nonBlk).map ish)).trans hWcard
    omega
  obtain ⟨k, hk, hkb⟩ := G.twin_bound
  have hS2 := twinlessNB_filter_p SQ (fun q hq => (G.sq_bounds hq).1)
  have hcell : ∀ q ∈ R1, (A + 5) / 6 ≤ q.1 ∧ q.2.2.2 ≤ hi := by
    intro q hq
    have c1 := hR1L q.1 (List.mem_flatMap.2 ⟨q, hq, by simp [sqList]⟩)
    have c2 := hR1L q.2.2.2 (List.mem_flatMap.2 ⟨q, hq, by simp [sqList]⟩)
    exact ⟨G.hlo _ ((G.hL _).1 c1).1, (hEmem _ ((G.hL _).1 c2).1).2.2⟩
  have hm := r1_twin R1 ((A + 5) / 6) hi hR1sq hR1ord hcell
  have hlen1 := (List.filter_append_perm (fun q => decide (sqP q = 1)) SQ).length_eq
  rw [List.length_append] at hlen1
  have hp := prem_closed A Atop hi E.length ((SQ.filter (fun q => sqP q = 1)).length - R1.length)
    (SQ.filter (fun q => !decide (sqP q = 1)) ++ SQW ++ R1).length (twinlessNB R1) 95 k
    (by omega) hAt100 hk hroom hhiE
    (by simp only [List.length_append] at hlenE ⊢; omega)
    (by have := hLB A; omega) le_rfl hm
  have h10 := hLP10
  omega

/-- Numeric conditions on a bounded range `A₀ ≤ A ≤ A₁`. -/
def NumWU (A₀ A₁ c₁ c₂ c₃ : ℕ) (TB LB : ℕ → ℕ) : Prop :=
  ∀ A, A₀ ≤ A → A ≤ A₁ → c₁ + 2 ≤ roughCount (A / 6) ∧ c₂ + 2 ≤ roughCount (A / 10) ∧
    c₃ + 2 ≤ roughCount (A / 18) ∧ 4 ≤ roughCount (A / 32) ∧
    TB A + LB A + 5 + 6 ≤ roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18)

/-- **M for W1 on `n₁ ≤ n < n₂`**, with `A ≤ A₁` from the count. -/
theorem w1_of_specsU (n₁ n₂ A₀ A₁ R c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB LB : ℕ → ℕ)
    (hL : LayoutW n₁ A₀ R) (hX : XSpecW A₀ R tw TB LB) (hN : NumWU A₀ A₁ c₁ c₂ c₃ TB LB)
    (hAn : ∀ n r A, n < n₂ → r = n % 4 →
      (coreL r).length + (coreR r).length + 4 * gcount r A = n → A ≤ A₁)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → n < n₂ → Nonempty (Solution n) := by
  intro n hn hn2
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hA, hroom, -, hE, hB⟩ := hL n hn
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
    hX A (2 * n - coreJ r) Atop kh Del (expList A (2 * n) (coreJ r) Del Add) hA hroom
      (by omega) hEnd (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd) hE hhiE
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

/-- **W1, 412 route, bounded form**: `n₁ ≤ n < n₂`, with `TwinCountQ` (Stage 1). -/
theorem w1_of_partsLU (n₁ n₂ A₀ A₁ c₁ c₂ c₃ : ℕ) (tw : List Quad → ℕ) (TB : ℕ → ℕ) (ℓ : ℕ)
    (hA₀ : 10010 ≤ A₀) (hℓ : ℓ ≤ 95)
    (hL : LayoutW n₁ A₀ 412) (hP : LadPick A₀ (fun _ => ℓ)) (hT : TwinCountQ A₀ tw TB)
    (hN : NumWU A₀ A₁ c₁ c₂ c₃ TB (fun _ => ℓ))
    (hAn : ∀ n r A, n < n₂ → r = n % 4 →
      (coreL r).length + (coreR r).length + 4 * gcount r A = n → A ≤ A₁)
    (hZ : ZSpecW tw c₁ c₂ c₃) : ∀ n, n₁ ≤ n → n < n₂ → Nonempty (Solution n) :=
  w1_of_specsU n₁ n₂ A₀ A₁ 412 c₁ c₂ c₃ tw TB (fun _ => ℓ) hL
    (xSpecW_ofF A₀ tw TB _ windowSpec
      (ladSpec_of A₀ tw TB _ hP (twinCount_of_Q A₀ tw TB _ hA₀ (fun _ => hℓ) hT))) hN hAn hZ

end W1
end PowerProducts

#print axioms PowerProducts.W1.w1_of_specs
#print axioms PowerProducts.W1.zSpecW_m3
#print axioms PowerProducts.W1.xSpecW_of
#print axioms PowerProducts.W1.w1_of_parts
#print axioms PowerProducts.W1.xSpecW_ofF
#print axioms PowerProducts.W1.w1_of_partsF
#print axioms PowerProducts.W1.ladSpec_of
#print axioms PowerProducts.W1.w1_of_partsL
#print axioms PowerProducts.W1.numW_of
#print axioms PowerProducts.W1.numW_const
#print axioms PowerProducts.W1.r1_twin
#print axioms PowerProducts.W1.prem_closed
#print axioms PowerProducts.W1.twinCount_of_Q
#print axioms PowerProducts.W1.w1_of_partsLU
