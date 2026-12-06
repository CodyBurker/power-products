import PowerProducts.LayoutLow
import PowerProducts.TwinlessLag
import PowerProducts.GapPairing

/-!
# Node X: `exp_partition_m3` (`research/m3_proof.md` §2.2–§2.5, Lemmas 4–9)

Scratch file. Proves `M3I.XSpec` from the two node specs it consumes:

  `theorem xSpec_of (hL : M3I.LadderSpec) (hW : M3I.WindowSpec) : M3I.XSpec`

Proof (as in the document): `B := hi − D` with `D` the ladder length (`LadderSpec`, `RoomOK`
gives `B ≥ A + 100 ≥ Atop`); `L` := the elements of `E` up to `B`, in increasing order;
`gp_aux` on `L` (with its clause 6: a leftover lies below every square of its gap); the
leftovers go to `WindowSpec`; the twinless count is split into the irregular gap squares
(≤ 3: one containing the pair that straddles `Atop`, one gap-1 square with one pair on each side
of `Atop`, one containing `kh`), the window squares (≤ |LP| + 5 ≤ 15 shapes) and the regular gap
squares of gap `g ≤ 10`, whose distinct shapes give a `HullFit`.

The block "COPIED FROM Interfaces.lean" below is a verbatim copy of the needed definitions of
`research/scratch/m3/lean/Interfaces.lean` (now `PowerProducts/M3Interfaces.lean`), to be
replaced by an import at integration.
-/

namespace PowerProducts
namespace M3I

/-! ### BEGIN COPIED FROM Interfaces.lean (verbatim; deduplicate at integration) -/

/-- Min side `p` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqP (q : Quad) : ℕ := q.2.1 - q.1

/-- Max side `Q` of a square `(x, x+p, x+Q, x+p+Q)`. -/
def sqQ (q : Quad) : ℕ := q.2.2.1 - q.1

/-- A strictly normalised square: `x < x + p < x + Q` (implies `NormSq`). Every square of M3 is
of this form (blocks `(1,2)`, ladder `(1,Q)`, gap squares `(g,q)` with `g < q`, windows). -/
def SqN (q : Quad) : Prop := IsSq q ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1

/-- `n̄sq(NEED) = 42 + ⌈(NEED − 12179)/476⌉`, the ladder square bound (rung 0 included), valid for
every NEED (Lemma 5(c), audit R7). Same body as `nsqBar` of `research/scratch/m3/lean/Ladder.lean`
(renamed here to avoid a clash when that file enters the library). -/
def nsqBarI (x : ℕ) : ℕ := 42 + (x - 12179 + 475) / 476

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

/-- The designed region of §2.2 on `(B, B + D]`: rung-0 block `blk0`, ladder squares `Lad`
(`(x, 1, Q)`, e1 coefficient `Q = sqQ`, other coefficient `1`), filler blocks `Fill`, and the
patch region `[P0, P0 + 108)` (left free for the windows). -/
def LadderAt (NEED D B : ℕ) (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ) : Prop :=
  ((blk0 :: (Lad ++ Fill)).flatMap sqList ++ List.range' P0 108).Perm (List.range' (B + 1) D) ∧
    IsBlk blk0 ∧ (∀ q ∈ Lad, SqN q ∧ q.2.1 = q.1 + 1) ∧ (∀ q ∈ Fill, IsBlk q) ∧
    Fill.length = 50 ∧ Lad.length + 1 ≤ nsqBarI NEED ∧ (12179 < NEED → 42 ≤ Lad.length) ∧
    NEED ≤ (Lad.map sqQ).sum ∧ ∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C

/-- **N (Lemmas 4, 5 with R7).** For every `NEED` there is a length `D ≡ 0 (mod 4)` with
`D ≤ D̄(NEED)` (the bound `room_all` certifies, `RoomOK`) such that the designed region fits on
`(B, B + D]` for every base `B`. From `ladder_exists_mono` (Ladder.lean) by mapping its `Lad`
record to Quad lists (`blkQuad`, `rungQuad`). -/
def LadderSpec : Prop :=
  ∀ NEED, ∃ D, D % 4 = 0 ∧ D ≤ Dbar NEED ∧
    ∀ B, ∃ (blk0 : Quad) (Lad Fill : List Quad) (P0 : ℕ), LadderAt NEED D B blk0 Lad Fill P0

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

/-! ### END COPIED FROM Interfaces.lean -/

theorem xSpec_of (hL : LadderSpec) (hW : WindowSpec) : XSpec := by
  sorry

end M3I
end PowerProducts

#print axioms PowerProducts.M3I.xSpec_of
