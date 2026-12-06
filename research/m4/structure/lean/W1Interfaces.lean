import PowerProducts.M3Interfaces
import PowerProducts.M3Specs
import PowerProducts.LemmaZM3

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

end W1
end PowerProducts

#print axioms PowerProducts.W1.w1_of_specs
#print axioms PowerProducts.W1.zSpecW_m3
