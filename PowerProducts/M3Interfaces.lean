import PowerProducts.LayoutLow
import PowerProducts.TwinlessLag
import PowerProducts.GapPairing
import PowerProducts.Large

/-!
# M3: precise interfaces of the remaining nodes (audit item R11)

Library module (moved from `research/scratch/m3/lean/Interfaces.lean` on 2026-12-06). Each
`…Spec` below is a *definition of a `Prop`*: the exact statement a node of `research/m3_proof.md`
§6.2 has to prove. Nothing here is assumed; there are no proof placeholders and no axioms. The
composition `m3_of_specs` is a real theorem: if the specs hold, every `n ≥ 8462` has a solution.
So the remaining work is exactly "prove each spec".

Node → spec (document section; library lemmas it is meant to reuse):

* L0+E `LayoutM3eSpec` (§3.1, §2.1, R1) — statement of `layout_m3e`
  (`PowerProducts/LayoutM3.lean`; `layoutM3eSpec` in `PowerProducts/M3Specs.lean`, PROVEN); built on
  `layout_low`, `layout_m3`, `swap_facts`, `mem_gadget_top`, `mem_classRun_one`, `rho_gap`.
  The library-only part (`layout_low`) is checked against `LowFacts`/`LayoutBody` below
  (`layout_low_fits`).
* N `LadderSpec` (§2.2, Lemmas 4–5, R7) — Quad form of `ladder_exists`, for `NEED > 12179`
  (`PowerProducts/Ladder.lean`; `ladderSpec` in `PowerProducts/M3Specs.lean`, PROVEN).
* W `WindowSpec` (§2.4, Lemma 7, R9) — the patch with the leftovers joined in; from
  `patch_lemma` (`PowerProducts/WindowsTargets.lean`); `windowSpec` in `PowerProducts/M3Specs.lean`,
  PROVEN.
* T `TargetSpec` (§2.6, Lemma 12) — the target table (310, 221, 105, 93) and `#non-AB types ≤ 45`
  (`target_bound_ty` of `PowerProducts/WindowsTargets.lean`); `targetSpec` in
  `PowerProducts/M3Specs.lean`, PROVEN.
* X `XSpec` (§2.2–§2.5, `exp_partition_m3`) — the squares of `E`; consumes the `EFacts` block,
  `sorted_gaps` (LayoutM3.lean), `gp_aux` (GapPairing.lean, **with its clause 6**: the leftover of
  a gap lies below all squares of that gap), `LadderSpec`, `WindowSpec`,
  `card_oddKeys_flatten_le` (TwinlessLag.lean), `inR_iff`, `inD_iff`.
* G-T `TwinLowSpec` (§2.5, §4.2, R5) — (T) on [16122, 16817] with the exact bound
  `twinless_D_exact` (4 `decide` intervals); `twinLowSpec` in `PowerProducts/TwinGrid.lean`, PROVEN.
* F `TwinHighSpec` (§4.1, §4.3, R8) — (T) for A ≥ 16818 in closed form, from
  `twinless_D_lag`, `roughCount_bound`; one regime suffices (R7); `twinHighSpec` in
  `PowerProducts/TwinGrid.lean`, PROVEN (linearisation at fixed `u_g`, no square roots).
* F `NumSpec` (§4.1 (Tg), (F), star) — PROVEN below (`numSpec`).
* Z `ZSpec` (§2.6, `lemmaZ_m3`) — balance; reuses `exists_key_pairs`, `lz_extract`,
  `cancel_pairs`, `plus_gadgets`, `absorb`, `parity_fix`, `Complete.exists_signs`,
  `exists_signs_perm`, `complete_append_of_le`, `complete_cons`, `length_eq_card_oddKeys`,
  `TargetSpec`.
* M `m3_of_specs` (§2.7) — PROVEN below from the specs, like `power_products_of_polylog`.

Fit check: `PowerProducts/M3Specs.lean` proves `LayoutM3eSpec`, `WindowSpec`, `TargetSpec`,
`LadderSpec` and `TwinSpec` against these very definitions (`layoutM3eSpec`, `windowSpec`,
`targetSpec`, `ladderSpec`, `twinSpec`).
Name note: `M3I.nsqBarI` = `nsqBar` of `PowerProducts/Ladder.lean`.

Already PROVEN in the library and used as is: K (`TwinlessLag.lean`), C (`card_oddKeys_*`),
P (`gp_aux`, `gap_pairing_bound`), L1/L3/G-R/F7 (`LayoutLow.lean`).
-/

namespace PowerProducts
namespace M3I

/-! ## Shared notions -/

/-- Min side `p` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqP (q : Quad) : ℕ := q.2.1 - q.1

/-- Max side `Q` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqQ (q : Quad) : ℕ := q.2.2.1 - q.1

/-- A strictly normalised square: `x < x + p < x + Q` (implies `NormSq`). Every square of M3 is
of this form (blocks `(1,2)`, ladder `(1,Q)`, gap squares `(g,q)` with `g < q`, windows). -/
def SqN (q : Quad) : Prop := IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1

theorem SqN.normSq {q : Quad} (h : SqN q) : NormSq q := ⟨h.1, h.2.1.le, (h.2.1.trans h.2.2).le⟩

/-- `n̄sq(NEED) = 42 + ⌈(NEED − 12179)/476⌉`, the ladder square bound (rung 0 included), valid for
every NEED (Lemma 5(c), audit R7). Same body as `nsqBar` of `PowerProducts/Ladder.lean`
(renamed here to avoid a clash when that file enters the library). -/
def nsqBarI (x : ℕ) : ℕ := 42 + (x - 12179 + 475) / 476

theorem nsqBarI_mono {x y : ℕ} (h : x ≤ y) : nsqBarI x ≤ nsqBarI y := by
  unfold nsqBarI
  have := Nat.div_le_div_right (c := 476) (show x - 12179 + 475 ≤ y - 12179 + 475 by omega)
  omega

/-- Non-block test (`Bool`). -/
def nonBlk (q : Quad) : Bool := !decide (IsBlk q)

/-- The twinless count of the non-block squares of a list: shapes of odd multiplicity. All blocks
form one more shape, counted separately (+1) by the consumer. -/
def twinlessNB (Rest : List Quad) : ℕ := (oddKeys ((Rest.filter nonBlk).map ish)).card

/-- **Hull fit** (the hypotheses of `twinless_D_exact` / `twinless_D_lag`): `k` gap-`g` squares
`(a, g, q)` with distinct admissible `q` (`q mod 210 ∈ D_g`, `q ≥ g + 1`) and pairwise disjoint,
ordered hulls `[a, a + q + g] ⊂ [lo, hi]`. -/
def HullFit (g lo hi k : ℕ) : Prop :=
  ∃ T : List (ℕ × ℕ), T.length = k ∧ T.Pairwise (fun s t => s.1 + s.2 + g < t.1) ∧
    (∀ s ∈ T, lo ≤ s.1 ∧ s.1 + s.2 + g ≤ hi) ∧ (T.map Prod.snd).Nodup ∧
    ∀ s ∈ T, PD g s.2 ∧ g + 1 ≤ s.2

/-! ## L0 + E: the layout with swap structure and the facts about `E` -/

/-- The numeric layout facts of `layout_low` (F7, exact identity, room (R), F5 upper bound). -/
def LowFacts (n r A : ℕ) : Prop :=
  16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
    RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000

open Classical in
/-- The body of `layout` / `layout_low` (conclusion without `103 A ≤ 100 (N − j)`). -/
def LayoutBody (n r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) : Prop :=
  let N := 2 * n
  let cl := (coreL r).map (CoreEntry.pair N)
  let cr := (coreR r).map (CoreEntry.pair N)
  let E := ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
    ((List.range' (A + 1) (N - coreJ r - A)).filter (fun x => x ∉ Del))
  r = n % 4 ∧
  prodPow cl = prodPow cr ∧
  (flattenPairs (cl ++ cr) ++ gads.flatMap (fun g => gadNums g.1 g.2) ++ E).Perm
    (List.range' 1 N) ∧
  (∀ g ∈ gads, (g.1 ∈ fixedTiles ∨ ∃ b, g.1 = t0Tile b) ∧ g.1.Good ∧ 0 < g.2 ∧
    Nat.Coprime g.2 210) ∧
  (coreL r).length + (coreR r).length + 4 * gads.length = n ∧
  E.length = 4 * gads.length ∧
  Del.length ≤ 4 ∧ Add.length ≤ 4 ∧ Del.Nodup ∧ Add.Nodup ∧
  (∀ x ∈ Add, 0 < x ∧ cellMax x = A ∧ ¬ coreCell r x ∧ A ≤ 6 * x ∧ x ≤ A) ∧
  (∀ x ∈ Add, x ∉ Del) ∧
  (∀ x ∈ Del, 0 < x ∧ A < 10 * x ∧ x ≤ A + 100 ∧ A < cellMax x ∧ ¬ coreCell r x) ∧
  (E.countP (fun x => x % 2 = 1)) % 2 = 0 ∧
  gads.length = gcount r A ∧
  (∀ τ, gads.countP (fun g => g.1 = τ) + 1 ≥
    ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card ∧
    gads.countP (fun g => g.1 = τ) ≤
    ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card + 1) ∧
  4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16

/-- Sanity check: `layout_low` (library) is exactly `LowFacts ∧ LayoutBody`. -/
theorem layout_low_fits (n : ℕ) (hn : 8462 ≤ n) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ),
      LowFacts n r A ∧ LayoutBody n r A gads Del Add :=
  layout_low n hn

/-- **R1: the swap structure** (as in `layout_m3x`, LayoutM3.lean). -/
def SWBlock (r A : ℕ) (Del Add : List ℕ) (Atop : ℕ) : Prop :=
  (1 ≤ A ∧ topCell A ∧ ¬ coreCell r A) ∧
  ((Del = [] ∧ Add = [] ∧ Atop = A) ∨
    ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
      Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
      Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
      Nat.Coprime (swapK τ' A) 210 ∧
      A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
      (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
      ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
        (τ' = tauB ∧
          Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A])))

/-- **Node E facts** (Lemmas 1, 2, 3, 3′, R2) for an exponent list `E ⊂ [1, hi]`, as concluded by
`expList_facts` (LayoutM3.lean) for `E = expList A N j Del Add`, `hi = N − j`. `kh` is the only
rough number of `(A/6, A]` that may be missing (`kh = 0` if none), `Atop` the only number of
`(A, hi]` that may be missing. -/
def EFacts (A hi : ℕ) (Del E : List ℕ) (Atop kh : ℕ) : Prop :=
  (kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
      Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
    A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
    (∀ x ∈ E, 0 < x ∧ A ≤ 6 * x ∧ x ≤ hi) ∧
    (∀ x, A < x → x ≤ hi → x ≠ Atop → x ∈ E) ∧
    (∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ E) ∧
    (Del ≠ [] → A ∈ E) ∧
    (∀ a ∈ E, ∀ b ∈ E, a < b → (∀ y, a < y → y < b → y ∉ E) →
      (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
      (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20)))

/-- **L0 + E (R1, node E).** Statement of `layout_m3e` (`PowerProducts/LayoutM3.lean`); PROVEN as
`layoutM3eSpec` (`PowerProducts/M3Specs.lean`). -/
def LayoutM3eSpec : Prop :=
  ∀ n, 8462 ≤ n → ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
    LowFacts n r A ∧ SWBlock r A Del Add Atop ∧
    EFacts A (2 * n - coreJ r) Del (expList A (2 * n) (coreJ r) Del Add) Atop kh ∧
    LayoutBody n r A gads Del Add

/-! ## N: the ladder (designed region) -/

/-- The designed region of §2.2 on `(B, B + D]`: rung-0 block `blk0`, ladder squares `Lad`
(`(x, 1, Q)`, e1 coefficient `Q = sqQ`, other coefficient `1`), filler blocks `Fill`, and the
patch region `[P0, P0 + 108)` (left free for the windows). -/
def LadderAt (NEED D B : ℕ) (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ) : Prop :=
  ((blk0 :: (Lad ++ Fill)).flatMap sqList ++ List.range' P0 108).Perm (List.range' (B + 1) D) ∧
    IsBlk blk0 ∧ (∀ q ∈ Lad, SqN q ∧ q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧
    Fill.length = 50 ∧ Lad.length + 1 ≤ nsqBarI NEED ∧ (12179 < NEED → 42 ≤ Lad.length) ∧
    NEED ≤ (Lad.map sqQ).sum ∧ ∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C

/-- **N (Lemmas 4, 5 with R7).** For every `NEED > 12179` there is a length `D ≡ 0 (mod 4)` with
`D ≤ D̄(NEED)` (the bound `room_all` certifies, `RoomOK`) such that the designed region fits on
`(B, B + D]` for every base `B`. From `ladder_exists` (`PowerProducts/Ladder.lean`) by mapping its
`Lad` record to Quad lists (`blkQuad`, `rungQuad`); PROVEN as `ladderSpec`
(`PowerProducts/M3Specs.lean`).

Correction (2026-12-06, approved by the supervisor): the first version quantified over every
`NEED`. It is false for this design at the single value `NEED = 12179`: `D ≤ Dbar 12179 = 476`
allows 42 ladder squares, whose `Q`'s sum to at most `12178 < NEED` (the document's Lemma 10 only
needs `ΣQ + 1 ≥ NEED`, which the rung-0 `1` supplies). The only consumer, X (`exp_partition_m3`),
uses `NEED ≈ 0.88 A ≥ 14000`, so the restriction `12179 < NEED` loses nothing. -/
def LadderSpec : Prop :=
  ∀ NEED, 12179 < NEED → ∃ D, D % 4 = 0 ∧ D ≤ Dbar NEED ∧
    ∀ B, ∃ (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ), LadderAt NEED D B blk0 Lad Fill P0

/-! ## W: windows and patch -/

/-- **W (Lemma 7, R9).** Leftover pairs `(a, g)` (cells `a, a + g`; gaps distinct, `1 ≤ g ≤ 20`,
at most one `g > 10`, even numbers of odd and of even gaps, all below the patch) and the patch
`[P0, P0 + 108)` are exactly covered by squares: one patch square `(a, g, t − a)` per leftover and
window squares/blocks. Non-block shapes: at most `|LP| + 5` (patch squares, and window shapes
`(1,3), (1,5), (1,7), (1,9), (1, g_b)`). Only the patch square of the leftover with `g > 10` has
min side `> 10`. From `patch_core` + `cfg_all` (WindowsTargets.lean). -/
def WindowSpec : Prop :=
  ∀ (LP : List (ℕ × ℕ)) (P0 : ℕ),
    (LP.map Prod.snd).Nodup → (∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < P0) →
    (LP.filter (fun p => 10 < p.2)).length ≤ 1 →
    (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0 →
    (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0 →
    ∃ SQ : List Quad, (SQ.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' P0 108) ∧
      (∀ q ∈ SQ, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) ∧
      (SQ.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      ((SQ.filter nonBlk).map ish).toFinset.card ≤ LP.length + 5

/-! ## T: target table -/

/-- Defect of an X gadget of type `T` with a block in orientation `sw` (signs `+, +`), as in
`plus_gadgets` with `ish = (1, 2)`. -/
def defX (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (sw : Bool) : Fin 4 → ℤ :=
  if sw then T.1 + (2 : ℤ) • T.2 else (2 : ℤ) • T.1 + T.2

/-- **T (Lemma 12).** At most 45 non-AB types; the singles `X` (at most one gadget per non-AB
type, plus two star gadgets, any orientations) have `|basisCoord (−R) b| ≤ (310, 221, 105, 93)`. -/
def TargetSpec : Prop :=
  (tyAll.filter (fun T => T ≠ typAB1 ∧ T ≠ typAB2 ∧ T ≠ typAB3)).card ≤ 45 ∧
  ∀ (Y : List (((Fin 4 → ℤ) × (Fin 4 → ℤ)) × Bool)) (s1 s2 : Bool),
    (Y.map Prod.fst).Nodup →
    (∀ y ∈ Y, y.1 ∈ tyAll ∧ y.1 ≠ typAB1 ∧ y.1 ≠ typAB2 ∧ y.1 ≠ typAB3) →
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 0|
        ≤ 310 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 1|
        ≤ 221 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 2|
        ≤ 105 ∧
    |basisCoord (-((Y.map (fun y => defX y.1 y.2)).sum + defX typStar s1 + defX typStar s2)) 3|
        ≤ 93

/-! ## X: the exponent partition `exp_partition_m3` -/

/-- **X (`exp_partition_m3`, Lemmas 1–7 and the twinless split of §2.5).** For an exponent list
`E` with the facts of node E, `|E| ≡ 0 (mod 4)`, an even number of odd elements, and the room
(R), `E` is the disjoint union of
* the rung-0 block `blk0` and the ladder squares `Lad` (complete e1 coefficients `1 :: Q`'s with
  `Σ Q ≥ NEED := hi − ⌈A/6⌉`, `|Lad| + 1 ≤ n̄sq(NEED)`, `|Lad| ≥ 42`),
* 50 filler blocks `Fill`,
* the rest `Rest`: min side in `[1, 20]`, at most one with min side `> 10`, max side `≤ NEED`;
  its non-block twinless count is `≤ Σ_{g=1}^{10} k_g + 18`, where `k_g` gap-`g` hulls with distinct
  admissible `q` fit into `[⌈A/6⌉, Atop]` (`HullFit`; bounded by node K / G-T).
Proof plan: sort `E` (`sorted_gaps`), cut off `(B, hi]`, `B = hi − D` (`LadderSpec`, `RoomOK`),
`gp_aux` on `E ∩ [1, B]` (clause 6 is needed for the count 18), `WindowSpec` on the leftovers
(parity: a square has an even number of odd cells), categories via `card_oddKeys_flatten_le`. -/
def XSpec : Prop :=
  ∀ (A hi Atop kh : ℕ) (Del E : List ℕ),
    16122 ≤ A → A + 200 < hi → RoomOK A hi → E.Nodup → E.length % 4 = 0 →
    (E.countP (fun x => x % 2 = 1)) % 2 = 0 → EFacts A hi Del E Atop kh →
    ∃ (blk0 : Quad) (Lad Fill Rest : List Quad),
      ((blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList).Perm E ∧
      (∀ q ∈ blk0 :: (Lad ++ Fill ++ Rest), SqN q) ∧
      IsBlk blk0 ∧ (∀ q ∈ Lad, q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧ Fill.length = 50 ∧
      42 ≤ Lad.length ∧ Lad.length + 1 ≤ nsqBarI (hi - (A + 5) / 6) ∧
      hi - (A + 5) / 6 ≤ (Lad.map sqQ).sum ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      (∀ q ∈ Rest, 1 ≤ sqP q ∧ sqP q ≤ 20 ∧ sqQ q ≤ hi - (A + 5) / 6) ∧
      (Rest.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      ∃ k : ℕ → ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFit g ((A + 5) / 6) Atop (k g)) ∧
        twinlessNB Rest ≤ ((List.range' 1 10).map k).sum + 18

/-! ## (T): twin supply (G-T and F) -/

/-- The (T) inequality for given hull counts: `Σ k_g + 19 + n̄sq + 3 ≤ Φ₆ + Φ₁₀ + Φ₁₈ − 6`. -/
def TwinIneq (A hi Atop : ℕ) : Prop :=
  ∀ k : ℕ → ℕ, (∀ g, 1 ≤ g → g ≤ 10 → HullFit g ((A + 5) / 6) Atop (k g)) →
    ((List.range' 1 10).map k).sum + 19 + nsqBarI (hi - (A + 5) / 6) + 3 + 6 ≤
      roughCount (A / 6) + roughCount (A / 10) + roughCount (A / 18)

/-- **G-T (R5).** (T) on `[16122, 16817]`: exact greedy bound `twinless_D_exact` per `g`, four
monotone intervals `[16122,16183], [16184,16279], [16280,16493], [16494,16817]` (`decide`).
With the lag bound alone this fails up to 16569 (audit R5). PROVEN as `twinLowSpec`
(`PowerProducts/TwinGrid.lean`). -/
def TwinLowSpec : Prop :=
  ∀ A hi Atop, 16122 ≤ A → A ≤ 16817 → 100000 * hi ≤ 107346 * A + 34200000 →
    Atop ≤ A + 100 → TwinIneq A hi Atop

/-- **F, (T) closed form (R8).** For `A ≥ 16818`: `twinless_D_lag_int` per `g`,
`ρ = Nat.sqrt (10⁴ · span)`, `roughCount_bound`; one regime (the regime-1 `n̄sq` bound is valid
for all NEED, R7), `nlinarith` with correctly rounded constants. PROVEN as `twinHighSpec`
(`PowerProducts/TwinGrid.lean`) without square roots: the lag bound plus `(k − u_g)² ≥ 0` at fixed
`u_g` makes (T) linear in `A` (one exact interval `[16818, 16899]`, `linarith` from 16900). -/
def TwinHighSpec : Prop :=
  ∀ A hi Atop, 16818 ≤ A → 100000 * hi ≤ 107346 * A + 34200000 →
    Atop ≤ A + 100 → TwinIneq A hi Atop

/-- (T) for every `A ≥ 16122`. -/
def TwinSpec : Prop :=
  ∀ A hi Atop, 16122 ≤ A → 100000 * hi ≤ 107346 * A + 34200000 →
    Atop ≤ A + 100 → TwinIneq A hi Atop

theorem twinSpec_of (hL : TwinLowSpec) (hH : TwinHighSpec) : TwinSpec := by
  intro A hi Atop hA hhi hAt
  rcases Nat.lt_or_ge A 16818 with h | h
  · exact hL A hi Atop hA (by omega) hhi hAt
  · exact hH A hi Atop h hhi hAt

/-! ## F: the other numeric conditions ((Tg), (F), star) -/

/-- (Tg) targets `221 ≤ Φ₆ − 2`, `105 ≤ Φ₁₀ − 2`, `93 ≤ Φ₁₈ − 2`, and a star pair `2 ≤ Φ₃₂ − 2`. -/
def NumSpec : Prop :=
  ∀ A, 16122 ≤ A → 223 ≤ roughCount (A / 6) ∧ 107 ≤ roughCount (A / 10) ∧
    95 ≤ roughCount (A / 18) ∧ 4 ≤ roughCount (A / 32)

theorem numSpec : NumSpec := by
  intro A hA
  have b6 := (roughCount_bound (A / 6)).1
  have b10 := (roughCount_bound (A / 10)).1
  have b18 := (roughCount_bound (A / 18)).1
  have b32 := (roughCount_bound (A / 32)).1
  omega

/-! ## Z: balance `lemmaZ_m3` -/

/-- Gadget count of a type. -/
def cntTy (gads : List (Tile × ℕ)) (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ℕ :=
  gads.countP (fun g => decide (g.1.typ = T))

/-- **Z (`lemmaZ_m3`, Lemmas 8–12).** Hypotheses exactly as exported by X plus the gadget counts:
the non-AB gadgets are key-paired, a star pair is extracted, X (≤ 47 gadgets) gets filler blocks
(`plus_gadgets`), same-type pairs get twin squares (`cancel_pairs`), all AB gadgets absorb
`blk0`, `Lad`, 3 flip blocks, the twinless squares, the unused filler blocks and the surplus twin
pairs (`absorb`, `parity_fix`, `Complete.exists_signs`). (T) appears as `hT`:
`#AB ≥ nsq + 3 + T` with `nsq = |Lad| + 1`, `T ≤ twinlessNB Rest + 1` (all blocks one shape). -/
def ZSpec : Prop :=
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
    221 ≤ cntTy gads typAB1 → 105 ≤ cntTy gads typAB2 → 93 ≤ cntTy gads typAB3 →
    twinlessNB Rest + Lad.length + 5 ≤ cntTy gads typAB1 + cntTy gads typAB2 + cntTy gads typAB3 →
    ∃ gs : List QG, (∀ g ∈ gs, g.Ok) ∧ (gs.map QG.defZ).sum = 0 ∧
      (gs.flatMap QG.nums).Perm
        (gads.flatMap (fun g => gadNums g.1 g.2) ++ (blk0 :: (Lad ++ Fill ++ Rest)).flatMap sqList)

/-! ## M: composition -/

/-- **M (`power_products_m3`).** The specs give a solution for every `n ≥ 8462`. -/
theorem m3_of_specs (hL : LayoutM3eSpec) (hX : XSpec) (hT : TwinSpec) (hZ : ZSpec) :
    ∀ n, 8462 ≤ n → Nonempty (Solution n) := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, Atop, kh, hlow, -, hE, hB⟩ := hL n hn
  obtain ⟨hA, -, hroom, hhi⟩ := hlow
  unfold LayoutBody at hB
  dsimp only at hB
  obtain ⟨-, hcore, hperm, hgads, -, hElen, -, -, -, -, -, -, -, hodd, -, hcnt, -, hAN, -, -⟩ := hB
  have hEdef : expList A (2 * n) (coreJ r) Del Add =
      ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (2 * n - coreJ r - A)).filter (fun x => x ∉ Del)) := rfl
  have hEnd : (expList A (2 * n) (coreJ r) Del Add).Nodup := by
    rw [hEdef]
    exact (hperm.nodup_iff.2 List.nodup_range').of_append_right
  have hAt : Atop ≤ A + 100 := hE.2.2.1
  -- X
  obtain ⟨blk0, Lad, Fill, Rest, hQperm, hsq, hb0, hLad, hFill, hFl, hLl, hnsq, hNEED, hC, hRest,
      hR1, k, hk, htw⟩ :=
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
  obtain ⟨n6, n10, n18, n32⟩ := numSpec A hA
  have hTw := hT A (2 * n - coreJ r) Atop hA hhi hAt k hk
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
    hZ gads blk0 Lad Fill Rest hg hsq hb0 hLad hFill (by omega) (by omega) hC (by omega)
      (fun q hq => by have := hRest q hq; omega) hR1 hlen
      (by unfold cntTy; omega) (by unfold cntTy; omega) (by unfold cntTy; omega)
      (by unfold cntTy; omega) (by unfold cntTy; omega)
  refine solution_of_QGs n _ _ hcore gs hgsok hgsbal ?_
  refine (List.Perm.append_left _ (hgsperm.trans (List.Perm.append_left _ hQperm))).trans ?_
  rw [hEdef, ← List.append_assoc]
  exact hperm

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.m3_of_specs
#print axioms PowerProducts.M3I.layout_low_fits
#print axioms PowerProducts.M3I.numSpec
