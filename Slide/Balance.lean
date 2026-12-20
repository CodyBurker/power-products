import Slide.Layout
import Slide.Spec
import LN.LayoutBlocks
import LN.ClosureExplicit

/-!
# The balance hypotheses of `solution_of_inventory_unsorted` for LA's inventory (agent LN, round 5)

For an arbitrary `P : Params` (`Slide/Layout.lean`), with `N = 2n`:

* `T3_spec`, `T5_spec`, `T6_spec`, `Qrest_spec`, `Qa_spec`: lengths 3/5/6/4 and zero sums of every
  block of the inventory (unconditional); `Fl_ssum`.
* `hsplit_slide`: `(Fl ++ Qa) ~ T3 ++ T5 ++ T6 ++ Q`.
* `hQ_slide`: `Forall₂ IsAPQuad bank Qa`.
* `hpar_slide`: `Σ D` over `Fl` is even, if `σ` is odd (the switch triple `i = F`;
  `triple_parity_switch`).
* `hM_slide`: every block of `Fl` has `|D| ≤ M = 6n`, if all its elements are `≤ 2n`
  (`Fl_le` hypothesis; it follows from `hnum`).
* `hsmall_slide`: `M ≤ 10K + Σ_{b ∈ Fl, |D b| ≤ 10K} |D b|` with `K = |bank|`, from the numeric
  hypotheses `|κ| ≤ 10K` and `6n ≤ 10K + c·|κ|`, where `κ = cB0 − cS0` is the common `D` of the
  `c` C-triples.
* `balance_slide`: all of them together, in the exact form of `solution_of_inventory_unsorted`.
-/

namespace PowerProducts.Slide

open PowerProducts PowerProducts.TileFrame

/-! ## Shapes of blocks -/

/-- every block of `pairUp d l` is a pair block -/
theorem mem_pairUp (d : ℕ) : ∀ (l : List ℕ) (q : Block), q ∈ pairUp d l → ∃ x y, q = pairBlock d x y
  | x :: y :: r, q, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, y, rfl⟩
    · exact mem_pairUp d r q h
  | [], q, h => by simp [pairUp] at h
  | [_], q, h => by simp [pairUp] at h

theorem pairUp_lenssum (d : ℕ) (l : List ℕ) : ∀ q ∈ pairUp d l, q.length = 4 ∧ ssum q = 0 := by
  intro q hq
  obtain ⟨x, y, rfl⟩ := mem_pairUp d l q hq
  exact ⟨rfl, pairBlock_ssum d x y⟩

theorem mem_aTriples {s0 vb k : ℕ} {b : Block} (h : b ∈ aTriples s0 vb k) :
    ∃ s v, b = tripleBlock s v := by
  simp only [aTriples, List.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h; exact ⟨_, _, rfl⟩

theorem mem_cTriples {s0 b0 k : ℕ} {b : Block} (h : b ∈ cTriples s0 b0 k) :
    ∃ j, b = tripleBlock (s0 + 2 * j) (b0 + 2 * j) := by
  simp only [cTriples, List.mem_map] at h
  obtain ⟨j, -, rfl⟩ := h; exact ⟨j, rfl⟩

theorem mem_aFives {s0 vb : ℕ} {xs : List ℕ} {b : Block} (h : b ∈ aFives s0 vb xs) :
    ∃ s v x, b = fiveBlock s v x := by
  simp only [aFives, List.mem_iff_get, List.get_eq_getElem, List.getElem_zipWith] at h
  obtain ⟨i, rfl⟩ := h; exact ⟨_, _, _, rfl⟩

theorem mem_sixes1 {y H : ℕ} {b : Block} (h : b ∈ sixes1 y H) : ∃ z, b = six1 z := by
  simp only [sixes1, List.mem_map] at h
  obtain ⟨j, -, rfl⟩ := h; exact ⟨_, rfl⟩

theorem mem_sixes3 {y H : ℕ} {b : Block} (h : b ∈ sixes3 y H) : ∃ z, b = six3 z := by
  simp only [sixes3, List.mem_map] at h
  obtain ⟨j, -, rfl⟩ := h; exact ⟨_, rfl⟩

/-! ## `|D| ≤ 3N` from "all elements `≤ N`" -/

/-- a block whose elements are all `≤ N` has `|D| ≤ 3N` -/
def Good (N : ℕ) (b : Block) : Prop := (∀ x ∈ b.map Prod.fst, x ≤ N) → |wsum 0 b| ≤ 3 * (N : ℤ)

theorem good_triple (N s v : ℕ) : Good N (tripleBlock s v) := by
  intro h
  have h1 := h s (by simp [tripleBlock]); have h2 := h v (by simp [tripleBlock])
  rw [tripleBlock_D, abs_le]; constructor <;> omega

theorem good_triple' (N s v : ℕ) : Good N (tripleBlock' s v) := by
  intro h
  have h1 := h s (by simp [tripleBlock']); have h2 := h v (by simp [tripleBlock'])
  rw [tripleBlock'_D, abs_le]; constructor <;> omega

theorem good_five (N s v x : ℕ) : Good N (fiveBlock s v x) := by
  intro h
  have h1 := h s (by simp [fiveBlock]); have h2 := h v (by simp [fiveBlock])
  have h3 := h (x + 4) (by simp [fiveBlock])
  rw [fiveBlock_D, abs_le]; constructor <;> omega

theorem good_six1 (N y : ℕ) : Good N (six1 y) := by
  intro h
  have h1 := h (y + 6) (by simp [six1])
  rw [six1_D, abs_le]; constructor <;> omega

theorem good_six3 (N y : ℕ) : Good N (six3 y) := by
  intro h
  have h1 := h (y + 7) (by simp [six3])
  rw [six3_D, abs_le]; constructor <;> omega

theorem good_pair (N d x y : ℕ) : Good N (pairBlock d x y) := by
  intro h
  have h1 := h (x + d) (by simp [pairBlock]); have h2 := h (y + d) (by simp [pairBlock])
  rw [pairBlock_D, abs_le]; constructor <;> omega

theorem good_win0 (N r : ℕ) : Good N (winLA0 r) := by
  intro h
  have h1 := h (r + 6) (by simp [winLA0])
  rw [winLA0_D, abs_le]; constructor <;> omega

theorem good_win1 (N r : ℕ) : Good N (winLA1 r) := by
  intro h
  have h1 := h (r + 7) (by simp [winLA1])
  rw [winLA1_D, abs_le]; constructor <;> omega

namespace Params

variable (P : Params)

theorem windowBlock_eq : P.windowBlock = if P.t6 = 0 then winLA0 P.r3Start else winLA1 P.r3Start := by
  unfold windowBlock winLA0 winLA1; split_ifs <;> rfl

/-! ## Lengths and zero sums (the `l3 l5 l6 l4` and `hF` hypotheses) -/

theorem switch_spec : P.switch.length = 3 ∧ ssum P.switch = 0 := by
  unfold switch; split_ifs
  · exact ⟨rfl, tripleBlock_ssum _ _⟩
  · exact ⟨rfl, tripleBlock'_ssum _ _⟩

theorem T3_spec : ∀ b ∈ P.T3, b.length = 3 ∧ ssum b = 0 := by
  intro b hb
  simp only [T3, T3rest, List.mem_cons, List.mem_append] at hb
  rcases hb with rfl | (hb | hb) | hb
  · exact P.switch_spec
  · exact aTriples_spec _ _ _ b hb
  · exact cTriples_spec _ _ _ b hb
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact ⟨rfl, tripleBlock_ssum _ _⟩
    · simp at hb

theorem T5_spec : ∀ b ∈ P.T5, b.length = 5 ∧ ssum b = 0 := fun b hb => aFives_spec _ _ _ b hb

theorem T6_spec : ∀ b ∈ P.T6, b.length = 6 ∧ ssum b = 0 := by
  intro b hb
  simp only [T6, sixes] at hb
  split_ifs at hb
  · exact sixes1_spec _ _ b hb
  · exact sixes3_spec _ _ b hb

theorem windowBlock_spec : P.windowBlock.length = 4 ∧ ssum P.windowBlock = 0 := by
  rw [windowBlock_eq]; split_ifs
  · exact ⟨rfl, winLA0_ssum _⟩
  · exact ⟨rfl, winLA1_ssum _⟩

theorem Qrest_spec : ∀ b ∈ P.Qrest, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  simp only [Qrest, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact P.windowBlock_spec
    · simp at hb
  · exact pairUp_lenssum 4 _ b hb
  · exact pairUp_lenssum 2 _ b hb

theorem Qa_spec : ∀ b ∈ P.Qa, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  simp only [Qa, List.mem_map] at hb
  obtain ⟨x, -, rfl⟩ := hb
  exact ⟨rfl, pairBlock_ssum _ _ _⟩

theorem Q_spec : ∀ b ∈ P.Q, b.length = 4 ∧ ssum b = 0 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact P.Qrest_spec b hb
  · exact P.Qa_spec b hb

theorem Fl_ssum : ∀ b ∈ P.Fl, ssum b = 0 := by
  intro b hb
  simp only [Fl, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (P.T3_spec b hb).2
  · exact (P.T5_spec b hb).2
  · exact (P.T6_spec b hb).2
  · exact (P.Qrest_spec b hb).2

/-! ## `hsplit`, `hQ` -/

theorem hsplit_slide : (P.Fl ++ P.Qa).Perm (P.T3 ++ P.T5 ++ P.T6 ++ P.Q) := by
  simp [Fl, Q, List.append_assoc]

theorem hQ_slide : List.Forall₂ IsAPQuad P.bank P.Qa := by
  unfold Qa
  induction P.bank with
  | nil => exact List.Forall₂.nil
  | cons x l ih => exact List.Forall₂.cons (apBlock_isAPQuad x) ih

/-! ## `hpar`: the parity switch -/

theorem Fl_sum : (P.Fl.map (wsum 0)).sum = wsum 0 P.switch + (P.core.map (wsum 0)).sum := by
  simp [Fl, T3, core, List.sum_append]

theorem hpar_slide (hσ : P.σ % 2 = 1) : Even (P.Fl.map (wsum 0)).sum := by
  rw [Fl_sum, Int.even_iff]
  have hs : P.sF % 2 = 1 := by unfold sF; omega
  unfold switch
  split_ifs with h
  · omega
  · rw [tripleBlock'_D]
    rw [tripleBlock_D] at h
    omega

/-! ## `hM` -/

theorem Fl_good : ∀ b ∈ P.Fl, Good (2 * P.n) b := by
  intro b hb
  simp only [Fl, T3, T3rest, T5, fives, T6, sixes, Qrest, List.mem_append, List.mem_cons] at hb
  rcases hb with (((rfl | (hb | hb) | hb) | hb) | hb) | (hb | hb) | hb
  · unfold switch; split_ifs
    · exact good_triple _ _ _
    · exact good_triple' _ _ _
  · obtain ⟨s, v, rfl⟩ := mem_aTriples hb; exact good_triple _ _ _
  · obtain ⟨j, rfl⟩ := mem_cTriples hb; exact good_triple _ _ _
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact good_triple _ _ _
    · simp at hb
  · obtain ⟨s, v, x, rfl⟩ := mem_aFives hb; exact good_five _ _ _ _
  · split_ifs at hb
    · obtain ⟨z, rfl⟩ := mem_sixes1 hb; exact good_six1 _ _
    · obtain ⟨z, rfl⟩ := mem_sixes3 hb; exact good_six3 _ _
  · split_ifs at hb
    · simp only [List.mem_singleton] at hb; subst hb
      rw [windowBlock_eq]; split_ifs
      · exact good_win0 _ _
      · exact good_win1 _ _
    · simp at hb
  · obtain ⟨x, y, rfl⟩ := mem_pairUp 4 _ _ hb; exact good_pair _ _ _ _
  · obtain ⟨x, y, rfl⟩ := mem_pairUp 2 _ _ hb; exact good_pair _ _ _ _

/-- `hM` with `M = 6n = 3N`, given that every element of every mirrored block is `≤ 2n` -/
theorem hM_slide (hle : ∀ b ∈ P.Fl, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n) :
    ∀ b ∈ P.Fl, |wsum 0 b| ≤ P.M := by
  intro b hb
  have := P.Fl_good b hb (hle b hb)
  unfold M; push_cast at this; linarith

/-! ## `hsmall` -/

/-- the common `D` of the C-triples -/
def κ : ℤ := (P.cB0 : ℤ) - P.cS0

theorem cRun_D : ∀ b ∈ P.cRun, wsum 0 b = P.κ := by
  intro b hb
  obtain ⟨j, rfl⟩ := mem_cTriples hb
  rw [tripleBlock_D, κ]; push_cast; ring

theorem cRun_sublist : P.cRun.Sublist P.Fl := by
  unfold Fl T3 T3rest
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.Qrest)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.T6)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ P.T5)
  refine List.Sublist.trans ?_ (List.sublist_cons_self _ _)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.sublist_append_right _ _

theorem length_cRun : P.cRun.length = P.c := by simp [cRun, cTriples]

/-- `hsmall` with `K = |bank|`: from `|κ| ≤ 10K` and `M ≤ 10K + c·|κ|` -/
theorem hsmall_slide (hκ : |P.κ| ≤ 10 * (P.bank.length : ℤ))
    (hcκ : P.M ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|) :
    P.M ≤ 10 * (P.bank.length : ℤ) +
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).sum := by
  have hsub : ((P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).Sublist
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))) :=
    (P.cRun_sublist.map _).filter _
  have hle := hsub.sum_le_sum (fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter ha); exact abs_nonneg _)
  have heq : (P.cRun.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ)) =
      List.replicate P.c |P.κ| := by
    rw [List.filter_eq_self.2, List.eq_replicate_iff]
    · refine ⟨by simp [length_cRun], fun a ha => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [P.cRun_D b hb]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [P.cRun_D b hb]; simpa using hκ
  rw [heq, List.sum_replicate, nsmul_eq_mul] at hle
  linarith


/-! ## The closure part of `hnum` (explicit `closure_runs` for LA's definitions) -/

/-- **The closure of the free runs.** The `F` pairs given to the fives, the non-window closing
quads and the bank's AP quads use exactly the free O-runs `Os`, the free V-runs `Vs` and the hole
pair. Hypotheses: the number of O-dominoes is even (after the window), `|pairs4| + F` even. -/
theorem closure_slide (hO : Even (P.Os.map Prod.snd).sum) (hpar : Even (P.pairs4.length + P.F)) :
    (pairsFlat 4 P.fivePairs ++
      (pairUp 4 (P.pairs4.drop P.F) ++ pairUp 2 P.left2).flatMap (List.map Prod.fst) ++
      P.Qa.flatMap (List.map Prod.fst)).Perm
    (P.Os.flatMap (fun r => orun r.1 r.2) ++ P.Vs.flatMap (fun r => vrun r.1 r.2) ++
      pairsFlat 4 P.holePairs) := by
  have hL2 : Even P.left2.length := by
    rw [Nat.even_iff, left2, even_leftover]; exact Nat.even_iff.1 hO
  have h := closure_explicit P.apA P.left2 P.pairs4 P.F hL2 hpar
  have eQ : P.Qa.flatMap (List.map Prod.fst) = P.bank.flatMap ap4 := (apBlocks_spec P.bank).2.2
  rw [eQ]
  exact h.trans (closure_runs_rhs P.Os P.Vs P.holePairs)

/-- the fives' exponents: the A-pairs part and the pairs `{x, x+4}` of `fivePairs` -/
theorem T5_exps : (bexps P.T5).Perm
    (run P.σ 2 P.fivePairs.length ++ run (2 * P.σ + 4 * (P.a - P.F)) 4 P.fivePairs.length ++
      run (P.σ + (2 * P.σ + 4 * (P.a - P.F)) + 2 * (P.fivePairs.length - 1) + 4) 2
        P.fivePairs.length ++ pairsFlat 4 P.fivePairs) := by
  refine (aFives_exps _ _ _).trans (List.Perm.append_left _ ?_)
  unfold pairsFlat
  exact List.Perm.flatMap_left _ (fun x _ => List.Perm.swap _ _ [])

/-! ## Everything together -/

/-- **The balance hypotheses** of `solution_of_inventory_unsorted` for `F := Fl`, `Qa := Qa`,
`xs := bank`, `M := 6n`. Numeric inputs: `σ` odd, `K ≥ 2`, `|κ| ≤ 10K`, `6n ≤ 10K + c|κ|`, and
every element of a mirrored block is `≤ 2n` (from `hnum`). -/
theorem balance_slide (hσ : P.σ % 2 = 1) (hK : 2 ≤ P.bank.length)
    (hκ : |P.κ| ≤ 10 * (P.bank.length : ℤ))
    (hcκ : P.M ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|)
    (hle : ∀ b ∈ P.Fl, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n) :
    (P.Fl ++ P.Qa).Perm (P.T3 ++ P.T5 ++ P.T6 ++ P.Q) ∧
    (∀ b ∈ P.Fl, ssum b = 0) ∧ List.Forall₂ IsAPQuad P.bank P.Qa ∧ 2 ≤ P.bank.length ∧
    (∀ b ∈ P.Fl, |wsum 0 b| ≤ P.M) ∧
    P.M ≤ 10 * (P.bank.length : ℤ) +
      ((P.Fl.map fun b => |wsum 0 b|).filter (· ≤ 10 * (P.bank.length : ℤ))).sum ∧
    Even (P.Fl.map (wsum 0)).sum :=
  ⟨P.hsplit_slide, P.Fl_ssum, P.hQ_slide, hK, P.hM_slide hle, P.hsmall_slide hκ hcκ,
    P.hpar_slide hσ⟩

end Params


/-! ## Elements are `≤ 2n` (the `hle` input, from `hnum`) -/

theorem le_of_mem_uncoveredU {N : ℕ} {start use : ℕ → ℕ}
    (huse : ∀ k ∈ oddCols N, start k + use k ≤ height N k) {x : ℕ}
    (hx : x ∈ uncoveredU N start use) : x ≤ N := by
  simp only [uncoveredU, List.mem_flatMap, uncoveredCol, List.mem_append, List.mem_map,
    List.mem_range] at hx
  obtain ⟨k, hk, hx⟩ := hx
  have hu := huse k hk
  have hk' := mem_oddCols.1 hk
  have h1 : 1 ≤ k := by omega
  have h2 : k ≤ N := by omega
  rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (lt_height h1 h2).1 (by omega)
  · exact (lt_height h1 h2).1 (by omega)

theorem le_of_hnum {N : ℕ} {start use : ℕ → ℕ} {A B C : List ℕ}
    (huse : ∀ k ∈ oddCols N, start k + use k ≤ height N k)
    (hnum : (A ++ B ++ C).Perm (uncoveredU N start use ++ frameExps N)) {x : ℕ} (hx : x ∈ B) :
    x ≤ N := by
  have : x ∈ uncoveredU N start use ++ frameExps N :=
    hnum.subset (List.mem_append_left _ (List.mem_append_right _ hx))
  rcases List.mem_append.1 this with h | h
  · exact le_of_mem_uncoveredU huse h
  · exact (mem_frameExps.1 h).2.1

namespace Params

variable (P : Params)

/-- `hle` follows from `hnum` and `huse` -/
theorem hle_of_hnum {start use : ℕ → ℕ}
    (huse : ∀ k ∈ oddCols (2 * P.n), start k + use k ≤ height (2 * P.n) k)
    (hnum : (P.pieces.flatMap Piece.cells ++ (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++
        P.pieces.flatMap Piece.exps).Perm (uncoveredU (2 * P.n) start use ++ frameExps (2 * P.n))) :
    ∀ b ∈ P.Fl, ∀ x ∈ b.map Prod.fst, x ≤ 2 * P.n := by
  intro b hb x hx
  refine le_of_hnum huse hnum (B := (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap
    (List.map Prod.fst)) ?_
  rw [List.mem_flatMap]
  exact ⟨b, P.hsplit_slide.subset (List.mem_append_left _ hb), hx⟩

/-- `solution_of_inventory_unsorted` with every balance and size hypothesis discharged for the
inventory of `P`: what remains is the board (`huse`, `c3 c5 c6`, `hcount`, `hnum`), the pieces
(`hvalid`, `hexc`) and the numbers (`σ` odd, `K ≥ 2`, `|κ| ≤ 10K`, `6n ≤ 10K + c|κ|`, elements
`≤ 2n` follow from `hnum`). -/
theorem solution_of_slide (start use : ℕ → ℕ)
    (huse : ∀ k ∈ oddCols (2 * P.n), 3 ≤ use k ∧ start k + use k ≤ height (2 * P.n) k)
    (c3 : P.T3.length = classCount use (oddCols (2 * P.n)) 3)
    (c5 : P.T5.length = classCount use (oddCols (2 * P.n)) 1)
    (c6 : P.T6.length = classCount use (oddCols (2 * P.n)) 2)
    (hcount : (frameBases (2 * P.n)).length + (P.pieces.flatMap Piece.cells).length +
        (P.pieces.flatMap Piece.exps).length =
        2 * (uncoveredU (2 * P.n) start use).length + (frameExps (2 * P.n)).length)
    (hnum : (P.pieces.flatMap Piece.cells ++ (P.T3 ++ P.T5 ++ P.T6 ++ P.Q).flatMap (List.map Prod.fst) ++
        P.pieces.flatMap Piece.exps).Perm (uncoveredU (2 * P.n) start use ++ frameExps (2 * P.n)))
    (hvalid : ∀ p ∈ P.pieces, p.Valid) (hexc : (P.pieces.map Piece.excess).sum = 0)
    (hσ : P.σ % 2 = 1) (hK : 2 ≤ P.bank.length)
    (hκ : |P.κ| ≤ 10 * (P.bank.length : ℤ))
    (hcκ : P.M ≤ 10 * (P.bank.length : ℤ) + P.c * |P.κ|)
    :
    Nonempty (Solution P.n) := by
  obtain ⟨hs, hF, hQ, hK', hM, hsm, hpar⟩ :=
    P.balance_slide hσ hK hκ hcκ (P.hle_of_hnum (fun k hk => (huse k hk).2) hnum)
  exact solution_of_inventory_unsorted P.n start use P.T3 P.T5 P.T6 P.Q P.pieces huse
    (fun b hb => (P.T3_spec b hb).1) (fun b hb => (P.T5_spec b hb).1)
    (fun b hb => (P.T6_spec b hb).1) (fun b hb => (P.Q_spec b hb).1) c3 c5 c6 hcount hnum
    hvalid hexc P.Fl P.Qa P.bank hs hF hQ hK' P.M hM hsm hpar

end Params

/-- for the real parameters, `σ` is odd -/
theorem params_sigma_odd (n : ℕ) : (params n).σ % 2 = 1 := (sigma_spec (2 * n)).1


/-! ## `BalanceSpec` from the cover and three numeric facts -/

theorem start_add_use_le (n k : ℕ) : start n k + use n k ≤ height (2 * n) k := by
  have : start n k ≤ 1 := by unfold start; split_ifs <;> omega
  have : 1 ≤ height (2 * n) k := by unfold height; omega
  unfold use; omega

namespace Params

variable (P : Params)

/-- the common `D` of the C-triples is `κ = 4(c + h + ι)` (RV's G3), once the subtractions of
`c` and `a` are honest -/
theorem kappa_eq (hσ : P.σ % 2 = 1) (hτ : P.τ % 2 = 1) (hστ : P.σ ≤ P.τ) (hc : 1 ≤ P.c)
    (ha : 1 ≤ P.a) : P.κ = 4 * ((P.c : ℤ) + P.h + P.ι) := by
  have e1 : P.c + (P.m + P.ε + P.h + P.ι) = P.S := by unfold c at hc ⊢; omega
  have e2 : P.a + P.ι + P.c = P.m := by unfold a at ha ⊢; omega
  have e3 : P.σ + 2 * P.S = P.τ + 2 := by unfold S; omega
  unfold κ cB0 cS0
  push_cast
  omega

end Params

/-- **`BalanceSpec` from `CoverSpec`** and the numeric facts `K ≥ 2`, `|κ| ≤ 10K`,
`M ≤ 10K + c·|κ|` (with `K = |bank|`, `M = 15N`). -/
theorem balanceSpec_of (n : ℕ) (hcov : CoverSpec n) (hK : 2 ≤ (params n).bank.length)
    (hκ : |(params n).κ| ≤ 10 * ((params n).bank.length : ℤ))
    (hcκ : (params n).M ≤ 10 * ((params n).bank.length : ℤ) + (params n).c * |(params n).κ|) :
    BalanceSpec n := by
  have hle := (params n).hle_of_hnum (start := start n) (use := use n)
    (fun k _ => start_add_use_le n k) hcov
  obtain ⟨-, -, -, -, hM, hsm, hpar⟩ :=
    (params n).balance_slide (params_sigma_odd n) hK hκ hcκ hle
  exact ⟨hK, hM, hsm, hpar⟩


theorem params_tau_odd {n : ℕ} (hn : 1 ≤ n) : (params n).τ % 2 = 1 := (tau_spec (by omega)).1

theorem params_sigma_le_tau {n : ℕ} (hn : 4 ≤ n) : (params n).σ ≤ (params n).τ := by
  show sigma (2 * n) ≤ tau (2 * n)
  unfold sigma tau; omega

/-- **`BalanceSpec` from the cover, the positions and three numeric facts about `c` and the bank**
(`K = |bank|`, `κ = 4(c + h + ι)`, `M = 30n`): `K ≥ 2`, `4(c + h + ι) ≤ 10K`,
`30n ≤ 10K + 4c(c + h + ι)`. -/
theorem balanceSpec_of_numeric (n : ℕ) (hn : 4 ≤ n) (hcov : CoverSpec n) (hpos : PositionSpec n)
    (hK : 2 ≤ (params n).bank.length)
    (hκ : 4 * ((params n).c + (params n).h + (params n).ι) ≤ 10 * (params n).bank.length)
    (hcκ : 30 * n ≤ 10 * (params n).bank.length +
      4 * (params n).c * ((params n).c + (params n).h + (params n).ι)) :
    BalanceSpec n := by
  have hk := (params n).kappa_eq (params_sigma_odd n) (params_tau_odd (by omega))
    (params_sigma_le_tau hn) hpos.c_pos (by have := hpos.F_lt_a; omega)
  have hnn : |(params n).κ| = 4 * (((params n).c : ℤ) + (params n).h + (params n).ι) := by
    rw [hk, abs_of_nonneg (by positivity)]
  refine balanceSpec_of n hcov hK ?_ ?_
  · rw [hnn]; exact_mod_cast hκ
  · rw [hnn]
    show (30 * ((params n).n : ℤ)) ≤ _
    have : ((30 * n : ℕ) : ℤ) ≤ ((10 * (params n).bank.length +
      4 * (params n).c * ((params n).c + (params n).h + (params n).ι) : ℕ) : ℤ) := by exact_mod_cast hcκ
    push_cast at this
    have e : (params n).n = n := rfl
    rw [e]; nlinarith

end PowerProducts.Slide
