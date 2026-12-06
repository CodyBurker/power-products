import PowerProducts.M3Interfaces
import PowerProducts.M3Specs
import PowerProducts.LemmaZM3
import PowerProducts.M4.Quads

/-!
# M4 stage 1: interfaces and composition (target n ≥ 6698)

`research/m4/levers/report.md` §4 (stage 1 = lever b1 "zero-sum quads" + the M3 certificates
extended down to A = 12810). Every `…Spec…` below is a *definition of a `Prop`*; `m4_of_specs` is
a real theorem: if the specs hold, every `n ≥ 6698` has a solution. Nothing is assumed.

Changes against M3 (`PowerProducts/M3Interfaces.lean`):
* **twin count with quads.** `twQ Rest`: if `Rest` has at least 45 twin pairs (`twinlessNB Rest
  + 91 ≤ |Rest|`), the least number of odd non-block shapes left after removing zero-sum quads
  (`quadRem`); otherwise `twinlessNB Rest` (M3's count). Balance node Z: `ZSpecW twQ c₁ c₂ c₃`.
* `ZSpecW tw c₁ c₂ c₃` is copied **verbatim** from the W1 workstream
  (`research/m4/structure/lean/W1Interfaces.lean` on `m4/structure`, commit 908e909; there in
  namespace `PowerProducts.W1`): `M3I.ZSpec` with `twinlessNB` replaced by `tw` and the targets
  `(221, 105, 93)` by `(c₁, c₂, c₃)`. Copied, not imported, because that branch is not merged.
* `TargetSpecT c₁ c₂ c₃`: the target table `(310, c₁, c₂, c₃)` (M3: `targetSpec`).
* X exports, instead of the counts `k_g`, the q-sets `S g` of the regular gap-`g` squares
  (`HullFitS`: any subset of `S g` is again a hull family) and the bound 18 on the other odd
  shapes (`otherNB`); `TwQSpec` turns this into the bound on `twQ`.
* (T) (`TwinSpec4`) has two parts: (T1) enough twin pairs for the quad rule
  (`Σ|S_g| + 159 + n̄sq ≤ #gadgets`) and (T2) the weak-Sidon remainder bound
  (`Σ|R_g| + 28 + n̄sq ≤ Φ₆ + Φ₁₀ + Φ₁₈` for all `NoQuad` subsets `R_g ⊆ S_g`).
* Ladder: regime 0 allowed (`NEED ≥ 8058`), `33 ≤ |Lad|`, `NEED ≤ ΣQ + 1` (Lemma 10 needs only
  this; it removes the M3 exception `NEED = 12179`).
* Layout: `12810 ≤ A` for `n ≥ 6698` (room intervals and `A_ge_of_count` extended down).
-/

namespace PowerProducts
namespace M4I

open M3I M4Q

/-! ## The twin count with quads -/

/-- Labels of a shape `(P, Q)`: min side and max side. -/
def shP (z : ℤ × ℤ) : ℕ := z.1.toNat

def shQ (z : ℤ × ℤ) : ℕ := z.2.toNat

/-- The odd-multiplicity non-block shapes of a list of squares (`twinlessNB` is its size). -/
def oddNB (Rest : List Quad) : Finset (ℤ × ℤ) := oddKeys ((Rest.filter nonBlk).map ish)

theorem card_oddNB (Rest : List Quad) : (oddNB Rest).card = twinlessNB Rest := rfl

/-- The least remainder of a set of shapes after removing zero-sum quads (four shapes with the
same min side and `Q_a + Q_b = Q_c + Q_d`). -/
noncomputable def quadRem (K : Finset (ℤ × ℤ)) : ℕ :=
  sInf {k | ∃ (Qs : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))) (Rm : List (ℤ × ℤ)),
    K.toList.Perm (flatQ Qs ++ Rm) ∧ (∀ x ∈ Qs, IsQuad shP shQ x) ∧ Rm.length = k}

/-- **The twin count with quads.** With at least 45 twin pairs in `Rest`
(`twinlessNB Rest + 91 ≤ |Rest|`) the quad remainder, otherwise M3's count. -/
noncomputable def twQ (Rest : List Quad) : ℕ :=
  if twinlessNB Rest + 91 ≤ Rest.length then quadRem (oddNB Rest) else twinlessNB Rest

/-! ## Z: balance (abstracted twin count and targets) -/

/-- **Z, abstracted** (verbatim copy of `W1.ZSpecW`, see the module doc). Exactly `M3I.ZSpec`
with `twinlessNB` replaced by `tw` and the target table `(221, 105, 93)` by `(c₁, c₂, c₃)`. -/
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

/-- **Target table `(310, c₁, c₂, c₃)`** (the second clause of `M3I.TargetSpec` with the last
three entries as parameters). -/
def TargetSpecT (c₁ c₂ c₃ : ℕ) : Prop :=
  ∀ (Y : List (((Fin 4 → ℤ) × (Fin 4 → ℤ)) × Bool)) (s1 s2 : Bool),
    (Y.map Prod.fst).Nodup →
    (∀ y ∈ Y, y.1 ∈ tyAll ∧ y.1 ≠ typAB1 ∧ y.1 ≠ typAB2 ∧ y.1 ≠ typAB3) →
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 0|
        ≤ 310 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 1|
        ≤ c₁ ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 2|
        ≤ c₂ ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 3|
        ≤ c₃

/-! ## X: exported twin data -/

/-- **Hull fit of a set** `S` of `q`'s: gap-`g` hulls `[a, a + q + g] ⊂ [lo, hi]`, ordered and
disjoint, with the distinct admissible `q`'s exactly `S`. Every subset is again one. -/
def HullFitS (g lo hi : ℕ) (S : Finset ℕ) : Prop :=
  ∃ T : List (ℕ × ℕ), (T.map Prod.snd).Nodup ∧ (T.map Prod.snd).toFinset = S ∧
    T.Pairwise (fun s t => s.1 + s.2 + g < t.1) ∧ (∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) ∧
    ∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2

/-- A shape `(g, q)` of the families `g ∈ [1, 10]`, `q ∈ S g`. -/
def famB (S : ℕ → Finset ℕ) (z : ℤ × ℤ) : Bool :=
  decide (1 ≤ z.1 ∧ z.1 ≤ 10 ∧ 0 ≤ z.2 ∧ z.2.toNat ∈ S z.1.toNat)

/-- The odd non-block shapes outside the families. -/
def otherNB (S : ℕ → Finset ℕ) (Rest : List Quad) : ℕ :=
  ((oddNB Rest).filter (fun z => famB S z = false)).card

/-- `Σ_{g=1}^{10} k g`. -/
def sum10 (k : ℕ → ℕ) : ℕ := ((List.range' 1 10).map k).sum

/-! ## N: the ladder, regime 0 included -/

/-- The designed region (as `M3I.LadderAt`, with `33 ≤ |Lad|` and `NEED ≤ ΣQ + 1`). -/
def LadderAt4 (NEED D B : ℕ) (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ) : Prop :=
  ((blk0 :: (Lad ++ Fill)).flatMap sqList ++ List.range' P0 108).Perm (List.range' (B + 1) D) ∧
    IsBlk blk0 ∧ (∀ q ∈ Lad, SqN q ∧ q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧
    Fill.length = 50 ∧ Lad.length + 1 ≤ nsqBarI NEED ∧ 33 ≤ Lad.length ∧
    NEED ≤ (Lad.map sqQ).sum + 1 ∧ ∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C

/-- **N for M4.** For every `NEED ≥ 8058` the designed region fits on `(B, B + D]`,
`D ≤ D̄(NEED)`, for every base `B`. -/
def LadderSpec4 : Prop :=
  ∀ NEED, 8058 ≤ NEED → ∃ D, D % 4 = 0 ∧ D ≤ Dbar NEED ∧
    ∀ B, ∃ (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ), LadderAt4 NEED D B blk0 Lad Fill P0

/-- **X for M4.** As `M3I.XSpec` (from `A ≥ 12810`), with the M4 ladder clauses and the twin data
`S` (regular gap-`g` squares, `g ≤ 10`) and `otherNB S Rest ≤ 18`. -/
def XSpec4 : Prop :=
  ∀ (A hi Atop kh : ℕ) (Del E : List ℕ),
    12810 ≤ A → A + 200 < hi → RoomOK A hi → E.Nodup → E.length % 4 = 0 →
    (E.countP (fun x => x % 2 = 1)) % 2 = 0 → EFacts A hi Del E Atop kh →
    ∃ (blk0 : Quad) (Lad Fill Rest : List Quad),
      ((blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList).Perm E ∧
      (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) ∧
      IsBlk blk0 ∧ (∀ q ∈ Lad, q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧ Fill.length = 50 ∧
      33 ≤ Lad.length ∧ Lad.length + 1 ≤ nsqBarI (hi - (A + 5) / 6) ∧
      hi - (A + 5) / 6 ≤ (Lad.map sqQ).sum + 1 ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ hi - (A + 5) / 6) ∧
      (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      ∃ S : ℕ → Finset ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFitS g ((A + 5) / 6) Atop (S g)) ∧
        otherNB S Rest ≤ 18

/-! ## Q: from the exported twin data to `twQ` -/

/-- **Q.** The family split of the odd shapes, and the quad remainder: when `Rest` has at least
45 twin pairs, `twQ Rest ≤ m + Σ_g |R_g|` for weak Sidon `R_g ⊆ S_g`. -/
def TwQSpec : Prop :=
  ∀ (Rest : List Quad) (S : ℕ → Finset ℕ) (m : ℕ), (∀ q ∈ Rest, SqN q) → otherNB S Rest ≤ m →
    twinlessNB Rest ≤ m + sum10 (fun g => (S g).card) ∧
    (twinlessNB Rest + 91 ≤ Rest.length → ∃ R : ℕ → Finset ℕ, (∀ g, R g ⊆ S g) ∧
      (∀ g, NoQuad (R g)) ∧ twQ Rest ≤ m + sum10 (fun g => (R g).card))

/-! ## (T) with quads -/

/-- (T1) and (T2) for given hull data (`G` = number of gadgets). -/
def TwinIneq4 (A hi Atop G : ℕ) : Prop :=
  ∀ S : ℕ → Finset ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFitS g ((A + 5) / 6) Atop (S g)) →
    sum10 (fun g => (S g).card) + 159 + nsqBarI (hi - (A + 5) / 6) ≤ G ∧
    ∀ R : ℕ → Finset ℕ, (∀ g, R g ⊆ S g) → (∀ g, NoQuad (R g)) →
      sum10 (fun g => (R g).card) + 28 + nsqBarI (hi - (A + 5) / 6) ≤
        roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18)

/-- **(T) for M4**, every `A ≥ 12810`. -/
def TwinSpec4 : Prop :=
  ∀ A hi Atop G t, 12810 ≤ A → hi + 4 * t = 8 * gadgetCount A → G + t = gadgetCount A →
    2 ≤ t → t ≤ 4 → RoomOK A hi → 100000 * hi ≤ 107346 * A + 34200000 → Atop ≤ A + 100 →
    TwinIneq4 A hi Atop G

/-! ## L0 + E for `n ≥ 6698` -/

/-- `M3I.LowFacts` with `12810 ≤ A`. -/
def LowFacts4 (n r A : ℕ) : Prop :=
  12810 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
    RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000

/-- **L0 + E for M4** (`M3I.LayoutM3eSpec` from `n ≥ 6698`). -/
def LayoutSpec4 : Prop :=
  ∀ n, 6698 ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    LowFacts4 n r A ∧ SWBlock r A Del Add Atop ∧
    EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    LayoutBody n r A gads Del Add

/-! ## M: composition -/

/-- **M4 stage 1.** The specs give a solution for every `n ≥ 6698`. -/
theorem m4_of_specs (hL : LayoutSpec4) (hX : XSpec4) (hT : TwinSpec4) (hQ : TwQSpec)
    (hZ : ZSpecW twQ 221 105 93) : ∀ n, 6698 ≤ n → Nonempty (Solution n) := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hlow, -, hE, hB⟩ := hL n hn
  obtain ⟨hA, hid, hroom, hhi⟩ := hlow
  unfold LayoutBody at hB
  dsimp only at hB
  obtain ⟨-, hcore, hperm, hgads, -, hElen, -, -, -, -, -, -, -, hodd, hgc, hcnt, -, hAN, -, -⟩ :=
    hB
  have hEdef : expList A (2 * n) (coreJ r) Del Add =
      ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (2 * n - coreJ r - A)).filter (fun x => x ∉ Del)) := rfl
  have hEnd : (expList A (2 * n) (coreJ r) Del Add).Nodup := by
    rw [hEdef]
    exact (hperm.nodup_iff.2 List.nodup_range').of_append_right
  have hAt : Atop ≤ A + 100 := hE.2.2.1
  -- X
  obtain ⟨blk0, Lad, Fill, Rest, hQperm, hsq, hb0, hLad, hFill, hFl, hLl, hnsq, hNEED, hC, hRest,
      hR1, S, hS, hoth⟩ :=
    hX A (2 * n - coreJ r) Atop kh Del (expList A (2 * n) (coreJ r) Del Add) hA hAN hroom hEnd
      (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd) hE
  -- gadget type counts
  have c1 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile6.1 _ tile6.2
  have c2 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile10.1 _ tile10.2
  have c3 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile18.1 _ tile18.2
  have cs := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile32.1 _ tile32.2
  rw [show V4.val (1, 1, 0, 0) = 6 by decide] at c1
  rw [show V4.val (1, 0, 1, 0) = 10 by decide] at c2
  rw [show V4.val (1, 2, 0, 0) = 18 by decide] at c3
  rw [show V4.val (5, 0, 0, 0) = 32 by decide] at cs
  have b6 := (roughCount_bound (A / 6)).1
  have b10 := (roughCount_bound (A / 10)).1
  have b18 := (roughCount_bound (A / 18)).1
  have b32 := (roughCount_bound (A / 32)).1
  have hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll := by
    intro g hg
    obtain ⟨h1, h2, h3, -⟩ := hgads g hg
    exact ⟨⟨h2.1, h3⟩, (typ_mem_of h1).1⟩
  have hlen : gads.length = 1 + Lad.length + Fill.length + Rest.length := by
    have h := hQperm.length_eq
    rw [length_flat_sq, hEdef, hElen] at h
    simp only [List.length_cons, List.length_append] at h
    omega
  -- (T) and the twin count
  have e := gcount_add_coreT r A (by omega)
  have ht := coreT_le r
  obtain ⟨hT1, hT2⟩ := hT A (2 * n - coreJ r) Atop gads.length (coreT r) hA hid (by omega)
    ht.1 ht.2 hroom hhi hAt S hS
  have hsqR : ∀ q ∈ Rest, SqN q := fun q h => hsq q (by simp [h])
  obtain ⟨hQ1, hQ2⟩ := hQ Rest S 18 hsqR hoth
  obtain ⟨R, hRS, hRN, htw⟩ := hQ2 (by omega)
  have hT2' := hT2 R hRS hRN
  obtain ⟨gs, hgsok, hgsbal, hgsperm⟩ :=
    hZ gads blk0 Lad Fill Rest hg hsq hb0 hLad hFill (by omega) hLl hC (by omega)
      (fun q hq => by have := hRest q hq; omega) hR1 hlen
      (by unfold cntTy; omega) (by unfold cntTy; omega) (by unfold cntTy; omega)
      (by unfold cntTy; omega) (by unfold cntTy; omega)
  refine solution_of_QGs n _ _ hcore gs hgsok hgsbal ?_
  refine (List.Perm.append_left _ (hgsperm.trans (List.Perm.append_left _ hQperm))).trans ?_
  rw [hEdef, ← List.append_assoc]
  exact hperm

end M4I
end PowerProducts

#print axioms PowerProducts.M4I.m4_of_specs
