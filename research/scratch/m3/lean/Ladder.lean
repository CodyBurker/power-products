import PowerProducts.LayoutLow
import PowerProducts.Twinless
import PowerProducts.Holes

/-!
# Node N: the designed ladder (`research/m3_proof.md` §2.2, Lemmas 4–5; audit R7, R11)

A *ladder* `L : Lad` placed in a block `[b, b + D)` of consecutive integers consists of
* the rung-0 block `(L.r0, 1, 2)` (cells `r0 … r0+3`), e1 coefficient `1`;
* the ladder squares `(x, 1, Q)` for `(x, Q) ∈ L.sq` (cells `x, x+1, x+Q, x+Q+1`), e1 coefficient
  `Q`, other coefficient `1` (these give the 11 + 11 + 11 ones of Lemma 11);
* the 50 filler blocks `(y, 1, 2)`, `y ∈ L.fill`;
* the patch region `[L.patch, L.patch + 108)`.
`LadAt b D S L`: these cells are a permutation of `[b, b + D)`, the e1 coefficient list
`L.coeffs = L.sq.map Prod.snd ++ [1]` is `Complete` with sum `S`, and `D = 312 + 4 |L.sq|`
(i.e. `D = 308 + 4 nsq`, `nsq = |L.sq| + 1` the number of ladder squares incl. rung 0).

Main results:
* `coreLad_at` — the core (J = 4): `D = 364`, `S = 419`, `nsq = 14`.
* `nest_step` (Lemma 4) — wrapping by a rung `(c + 2j, j)` with `c + 2j ≤ S + 1`.
* `ladder_exists` (Lemma 5 with (c) and R7) — for EVERY `NEED` and every base `b` there is a ladder
  with `NEED ≤ S`, `D ≤ Dbar NEED` (the regime-1 closed form of `PowerProducts/LayoutLow.lean`,
  which is an upper bound in all regimes), and `nsq ≥ 43` (`480 ≤ D`) when `12179 < NEED`.
* `ladder_exists_mono` (R7) — the same with `D ≤ Dbar NEED'`, `nsq ≤ nsqBar NEED'` for any
  `NEED ≤ NEED'`.

The rungs are chosen as in the document (max rung while it does not reach NEED, then the least
rung that does). The proof of `D ≤ Dbar NEED` uses the invariant
`c ≡ 0 (mod 4), 476 ≤ c, 12179 + 119 (c − 476) ≤ S` of the states after the first max rung
(equality at `(476, 12179)`, preserved by max rungs since `476 j ≤ j (c + 2j)`); this replaces the
document's regime table (no regime constants beyond `(476, 12179)` are needed).
-/

namespace PowerProducts

/-- Cells of the block `(x, 1, 2)`. -/
def blkCells (x : ℕ) : List ℕ := [x, x + 1, x + 2, x + 3]

/-- Cells of the ladder square `(x, 1, Q)`, `s = (x, Q)`. -/
def rungCells (s : ℕ × ℕ) : List ℕ := [s.1, s.1 + 1, s.1 + s.2, s.1 + s.2 + 1]

/-- The ladder square `(x, 1, Q)` as a quadruple `(a, b, c, d)` with `a + d = b + c`. -/
def rungQuad (s : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (s.1, s.1 + 1, s.1 + s.2, s.1 + s.2 + 1)

/-- The block `(x, 1, 2)` as a quadruple. -/
def blkQuad (x : ℕ) : ℕ × ℕ × ℕ × ℕ := (x, x + 1, x + 2, x + 3)

theorem rungQuad_isSq (s : ℕ × ℕ) : IsSq (rungQuad s) := by
  simp only [IsSq, rungQuad]; omega

theorem blkQuad_isSq (x : ℕ) : IsSq (blkQuad x) := by
  simp only [IsSq, blkQuad]; omega

theorem sqList_rungQuad (s : ℕ × ℕ) : sqList (rungQuad s) = rungCells s := rfl

theorem sqList_blkQuad (x : ℕ) : sqList (blkQuad x) = blkCells x := rfl

/-- A designed segment: rung-0 block, ladder squares `(x, Q)`, filler blocks, patch start. -/
structure Lad where
  r0 : ℕ
  sq : List (ℕ × ℕ)
  fill : List ℕ
  patch : ℕ

/-- All cells of a designed segment. -/
def Lad.cells (L : Lad) : List ℕ :=
  blkCells L.r0 ++ L.sq.flatMap rungCells ++ L.fill.flatMap blkCells ++ List.range' L.patch 108

/-- The e1 coefficients, largest first: the `Q` of the ladder squares, then the `1` of rung 0. -/
def Lad.coeffs (L : Lad) : List ℕ := L.sq.map Prod.snd ++ [1]

/-- The number of ladder squares (rung 0 included). -/
def Lad.nsq (L : Lad) : ℕ := L.sq.length + 1

/-- A designed segment of length `D` placed at `[b, b + D)` with complete e1 coefficients of
sum `S`. -/
def LadAt (b D S : ℕ) (L : Lad) : Prop :=
  L.cells.Perm (List.range' b D) ∧ L.fill.length = 50 ∧ Complete L.coeffs ∧
    L.coeffs.sum = S ∧ D = 312 + 4 * L.sq.length ∧ (∀ s ∈ L.sq, 2 ≤ s.2)

theorem LadAt.D_eq {b D S : ℕ} {L : Lad} (h : LadAt b D S L) : D = 308 + 4 * L.nsq := by
  have := h.2.2.2.2.1; unfold Lad.nsq; omega

/-! ## Permutation bookkeeping (via multisets) -/

theorem perm_of_coe_eq {l₁ l₂ : List ℕ} (h : (l₁ : Multiset ℕ) = l₂) : l₁.Perm l₂ :=
  Multiset.coe_eq_coe.1 h


/-! ## The core (J = 4) -/

/-- Offsets of the core ladder squares, largest `Q` first: rung `(84, 4)` at 40, rung `(12, 6)`
at 16, rung `(4, 2)` at 8, rung `(2, 1)` at 4. -/
def coreSqOff : List (ℕ × ℕ) :=
  [(40, 84), (42, 84), (44, 84), (46, 84), (16, 12), (18, 12), (20, 12), (22, 12), (24, 12),
    (26, 12), (8, 4), (10, 4), (4, 2)]

/-- Offsets of the 50 filler blocks: 19 in the gap of rung `(84, 4)`, 31 extra. -/
def coreFillOff : List ℕ := (List.range 19).map (fun i => 48 + 4 * i) ++
  (List.range 31).map (fun i => 132 + 4 * i)

/-- The core at base `b`: rung 0 at `b`, patch at `b + 256`, length 364. -/
def coreLad (b : ℕ) : Lad :=
  ⟨b, coreSqOff.map (fun s => (b + s.1, s.2)), coreFillOff.map (b + ·), b + 256⟩

theorem coreLad_cells_zero : (coreLad 0).cells.Perm (List.range' 0 364) := by
  decide +kernel

theorem coreLad_cells (b : ℕ) : (coreLad b).cells = (coreLad 0).cells.map (b + ·) := by
  simp only [Lad.cells, coreLad, List.map_append, List.flatMap_map, List.map_flatMap, blkCells,
    rungCells, List.map_cons, List.map_nil, zero_add]
  rw [show (List.range' (b + 256) 108) = (List.range' 256 108).map (b + ·) by
    rw [List.map_add_range']]
  simp only [Nat.add_assoc, Nat.add_zero]

theorem coreLad_at (b : ℕ) : LadAt b 364 419 (coreLad b) := by
  have hco : (coreSqOff.map (fun s : ℕ × ℕ => (b + s.1, s.2))).map Prod.snd = coreSqOff.map Prod.snd := by
    simp [List.map_map, Function.comp_def]
  refine ⟨?_, by simp [coreLad, coreFillOff], ?_, ?_, ?_, ?_⟩
  · rw [coreLad_cells, show List.range' b 364 = (List.range' 0 364).map (b + ·) by
      rw [List.map_add_range', add_zero]]
    exact coreLad_cells_zero.map _
  · show Complete ((coreSqOff.map (fun s : ℕ × ℕ => (b + s.1, s.2))).map Prod.snd ++ [1])
    rw [hco]
    simp [Complete, coreSqOff]
  · show ((coreSqOff.map (fun s : ℕ × ℕ => (b + s.1, s.2))).map Prod.snd ++ [1]).sum = 419
    rw [hco]
    decide
  · rfl
  · intro s hs
    simp only [coreLad, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simp only [coreSqOff, List.mem_cons, List.not_mem_nil] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      h <;> simp_all

/-! ## Lemma 4: the nest step -/

/-- The `j` squares `(b + 2t, 1, Q)`, `t < j`, of a rung `(Q, j)` placed at `b`. -/
def newSq (b Q j : ℕ) : List (ℕ × ℕ) := (List.range j).map (fun t => (b + 2 * t, Q))

theorem newSq_cells (b Q : ℕ) : ∀ j, ((newSq b Q j).flatMap rungCells : Multiset ℕ) =
    (List.range' b (2 * j) : Multiset ℕ) + (List.range' (b + Q) (2 * j) : Multiset ℕ)
  | 0 => by simp [newSq]
  | j + 1 => by
    have ih := newSq_cells b Q j
    have e1 : newSq b Q (j + 1) = newSq b Q j ++ [(b + 2 * j, Q)] := by
      simp [newSq, List.range_succ]
    have e2 : ∀ x, List.range' x (2 * (j + 1)) = List.range' x (2 * j) ++ [x + 2 * j, x + 2 * j + 1] :=
      fun x => by rw [show 2 * (j + 1) = 2 * j + 2 by ring, ← List.range'_append_1]; rfl
    rw [e1, List.flatMap_append, e2, e2, ← Multiset.coe_add, ih, ← Multiset.coe_add,
      ← Multiset.coe_add]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rungCells]
    have : ([b + 2 * j, b + 2 * j + 1, b + 2 * j + Q, b + 2 * j + Q + 1] : Multiset ℕ) =
        ([b + 2 * j, b + 2 * j + 1] : Multiset ℕ) + ([b + Q + 2 * j, b + Q + 2 * j + 1] : Multiset ℕ) := by
      rw [Multiset.coe_add]
      congr 1
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      exact ⟨trivial, trivial, by omega, by omega⟩
    rw [this]
    abel

/-- Wrapping a segment by the rung `(c + 2j, j)`. -/
def wrap (b c j : ℕ) (L : Lad) : Lad := ⟨L.r0, newSq b (c + 2 * j) j ++ L.sq, L.fill, L.patch⟩

/-- **Lemma 4 (nest step).** A segment at `[b + 2j, b + 2j + c)` with complete coefficients of
sum `S`, wrapped by the rung `(Q, j)`, `Q = c + 2j ≤ S + 1`, is a segment at `[b, b + c + 4j)`
with complete coefficients of sum `S + j Q`. -/
theorem nest_step {b c S j : ℕ} {L : Lad} (hL : LadAt (b + 2 * j) c S L)
    (hQ : c + 2 * j ≤ S + 1) (hc : 2 ≤ c + 2 * j) :
    LadAt b (c + 4 * j) (S + j * (c + 2 * j)) (wrap b c j L) := by
  obtain ⟨hp, hf, hC, hS, hD, h2⟩ := hL
  refine ⟨?_, hf, ?_, ?_, ?_, ?_⟩
  · apply perm_of_coe_eq
    have hp' := Multiset.coe_eq_coe.2 hp
    have hr : (List.range' b (c + 4 * j) : Multiset ℕ) = (List.range' b (2 * j) : Multiset ℕ) +
        (List.range' (b + 2 * j) c : Multiset ℕ) + (List.range' (b + 2 * j + c) (2 * j) : Multiset ℕ) := by
      rw [Multiset.coe_add, Multiset.coe_add, List.range'_append_1, Nat.add_assoc b (2 * j) c,
        List.range'_append_1, show 2 * j + c + 2 * j = c + 4 * j by ring]
    have hn := newSq_cells b (c + 2 * j) j
    rw [show b + (c + 2 * j) = b + 2 * j + c by ring] at hn
    rw [hr, ← hp']
    simp only [Lad.cells, wrap, List.flatMap_append, ← Multiset.coe_add, hn]
    abel
  · show Complete ((newSq b (c + 2 * j) j ++ L.sq).map Prod.snd ++ [1])
    rw [List.map_append, List.append_assoc]
    apply complete_append_of_le hC
    intro x hx
    simp only [newSq, List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨t, -, rfl⟩ := hx
    omega
  · show ((newSq b (c + 2 * j) j ++ L.sq).map Prod.snd ++ [1]).sum = S + j * (c + 2 * j)
    rw [List.map_append, List.append_assoc, List.sum_append]
    unfold Lad.coeffs at hS
    rw [hS]
    simp [newSq, List.map_map, Function.comp_def, List.sum_replicate]
    ring
  · simp only [wrap, List.length_append, newSq, List.length_map, List.length_range]
    omega
  · intro s hs
    simp only [wrap, List.mem_append, newSq, List.mem_map, List.mem_range] at hs
    rcases hs with ⟨t, -, rfl⟩ | hs
    · exact hc
    · exact h2 s hs

/-! ## Lemma 5: the ladder for every NEED -/

/-- A segment of length `c` and sum `S` exists at every base. -/
def StateOK (c S : ℕ) : Prop := ∀ b, ∃ L, LadAt b c S L

theorem nest_state {c S j : ℕ} (h : StateOK c S) (hQ : c + 2 * j ≤ S + 1) (hc : 2 ≤ c + 2 * j) :
    StateOK (c + 4 * j) (S + j * (c + 2 * j)) := fun b => by
  obtain ⟨L, hL⟩ := h (b + 2 * j)
  exact ⟨_, nest_step hL hQ hc⟩

/-- The least rung that reaches `NEED`: some `1 ≤ j ≤ jm` with
`S + (j−1)(c + 2(j−1)) < NEED ≤ S + j (c + 2j)`. -/
theorem least_rung (c S jm NEED : ℕ) (hlt : S < NEED) (hbig : NEED ≤ S + jm * (c + 2 * jm)) :
    ∃ j, 1 ≤ j ∧ j ≤ jm ∧ S + (j - 1) * (c + 2 * (j - 1)) < NEED ∧
      NEED ≤ S + j * (c + 2 * j) := by
  have hex : ∃ j, NEED ≤ S + j * (c + 2 * j) := ⟨jm, hbig⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hbig, ?_, Nat.find_spec hex⟩
  · by_contra h0
    have h := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at h
    omega
  · have hpos : 0 < Nat.find hex := by
      by_contra h0
      have h := Nat.find_spec hex
      rw [show Nat.find hex = 0 by omega] at h
      omega
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    omega

theorem Dbar_ge (x : ℕ) : 476 ≤ Dbar x := by unfold Dbar; omega

/-- The states after the first max rung. -/
def Inv (c S : ℕ) : Prop := c % 4 = 0 ∧ 476 ≤ c ∧ 12179 + 119 * (c - 476) ≤ S

/-- **Lemma 5 from a state with the invariant.** -/
theorem ladder_from_state (NEED : ℕ) :
    ∀ (k c S : ℕ), NEED - S = k → StateOK c S → Inv c S → S < NEED →
      ∃ D S', StateOK D S' ∧ NEED ≤ S' ∧ D ≤ Dbar NEED ∧ 480 ≤ D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c S hk hst hinv hlt
  obtain ⟨h4, hc, hS⟩ := hinv
  set jm := (S + 1 - c) / 2 with hjm
  have hjm1 : 1 ≤ jm := by omega
  have hjmQ : c + 2 * jm ≤ S + 1 := by omega
  by_cases hbig : NEED ≤ S + jm * (c + 2 * jm)
  · obtain ⟨j, hj1, hjj, hprev, hreach⟩ := least_rung c S jm NEED hlt hbig
    refine ⟨c + 4 * j, S + j * (c + 2 * j), nest_state hst (by omega) (by omega), hreach, ?_,
      by omega⟩
    -- c + 4 j ≤ 476 + 4 ⌈(NEED − 12179)/476⌉
    have hm : 476 * (j - 1) ≤ (j - 1) * (c + 2 * (j - 1)) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (j - 1) (show 476 ≤ c + 2 * (j - 1) by omega)
    obtain ⟨u, hu⟩ : ∃ u, c = 476 + 4 * u := ⟨(c - 476) / 4, by omega⟩
    have hdiv : u + j ≤ (NEED - 12179 + 475) / 476 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      subst hu
      have : 119 * (476 + 4 * u - 476) = 476 * u := by omega
      omega
    unfold Dbar
    omega
  · push Not at hbig
    have hm : 476 * jm ≤ jm * (c + 2 * jm) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left jm (show 476 ≤ c + 2 * jm by omega)
    have hpos : 0 < jm * (c + 2 * jm) := Nat.mul_pos (by omega) (by omega)
    have hlt' : NEED - (S + jm * (c + 2 * jm)) < k := by omega
    have i1 : (c + 4 * jm) % 4 = 0 := by omega
    have i2 : 476 ≤ c + 4 * jm := by omega
    have i3 : 12179 + 119 * (c + 4 * jm - 476) ≤ S + jm * (c + 2 * jm) := by
      calc 12179 + 119 * (c + 4 * jm - 476) = (12179 + 119 * (c - 476)) + 476 * jm := by omega
        _ ≤ S + jm * (c + 2 * jm) := Nat.add_le_add hS hm
    exact ih (NEED - (S + jm * (c + 2 * jm))) hlt' (c + 4 * jm) (S + jm * (c + 2 * jm)) rfl
      (nest_state hst hjmQ (by omega)) ⟨i1, i2, i3⟩ hbig

/-- **Lemma 5 (ladder), all NEED.** For every `NEED` and every base `b` there is a designed
segment at `[b, b + D)` with complete e1 coefficients of sum `S ≥ NEED`, `D ≤ Dbar NEED`, and
`nsq ≥ 43` (equivalently `480 ≤ D`) as soon as `NEED > 12179`. -/
theorem ladder_exists (NEED b : ℕ) :
    ∃ D S L, LadAt b D S L ∧ NEED ≤ S ∧ D ≤ Dbar NEED ∧ (12179 < NEED → 480 ≤ D) := by
  suffices h : ∃ D S, StateOK D S ∧ NEED ≤ S ∧ D ≤ Dbar NEED ∧ (12179 < NEED → 480 ≤ D) by
    obtain ⟨D, S, hst, h1, h2, h3⟩ := h
    obtain ⟨L, hL⟩ := hst b
    exact ⟨D, S, L, hL, h1, h2, h3⟩
  have hcore : StateOK 364 419 := fun b => ⟨_, coreLad_at b⟩
  have hD := Dbar_ge NEED
  by_cases h0 : NEED ≤ 419
  · exact ⟨364, 419, hcore, h0, by omega, fun h => by omega⟩
  by_cases h1 : NEED ≤ 12179
  · obtain ⟨j, hj1, hjj, -, hreach⟩ := least_rung 364 419 28 NEED (by omega) (by norm_num; omega)
    exact ⟨364 + 4 * j, 419 + j * (364 + 2 * j), nest_state hcore (by omega) (by omega), hreach,
      by omega, fun h => by omega⟩
  · have h1st : StateOK 476 12179 := nest_state (j := 28) hcore (by norm_num) (by norm_num)
    obtain ⟨D, S, hst, hS, hDb, h480⟩ :=
      ladder_from_state NEED _ 476 12179 rfl h1st ⟨by norm_num, le_rfl, by norm_num⟩ (by omega)
    exact ⟨D, S, hst, hS, hDb, fun _ => h480⟩

/-- `n̄sq(NEED) = 42 + ⌈(NEED − 12179)/476⌉` (Lemma 5(c), regime 1); `Dbar = 308 + 4 n̄sq`. -/
def nsqBar (x : ℕ) : ℕ := 42 + (x - 12179 + 475) / 476

theorem Dbar_eq_nsqBar (x : ℕ) : Dbar x = 308 + 4 * nsqBar x := by
  unfold Dbar nsqBar; omega

/-- The form used in `TwinGrid.lean`: `n̄sq = (Dbar − 308) / 4`. -/
theorem nsqBar_eq_Dbar (x : ℕ) : nsqBar x = (Dbar x - 308) / 4 := by
  rw [Dbar_eq_nsqBar]; omega

theorem nsqBar_mono {x y : ℕ} (h : x ≤ y) : nsqBar x ≤ nsqBar y := by
  have := Dbar_mono h
  rw [Dbar_eq_nsqBar, Dbar_eq_nsqBar] at this
  omega

/-- **Lemma 5 with R7 (monotone comparison).** For `NEED ≤ NEED'`: a ladder for `NEED` at base
`b` with `D ≤ Dbar NEED'`, `nsq ≤ nsqBar NEED'`, `D = 308 + 4 nsq`, `NEED ≤ S`, and
`nsq ≥ 43` when `NEED > 12179`. -/
theorem ladder_exists_mono (NEED NEED' b : ℕ) (hN : NEED ≤ NEED') :
    ∃ S L, LadAt b (308 + 4 * L.nsq) S L ∧ NEED ≤ S ∧ 308 + 4 * L.nsq ≤ Dbar NEED' ∧
      L.nsq ≤ nsqBar NEED' ∧ (12179 < NEED → 43 ≤ L.nsq) := by
  obtain ⟨D, S, L, hL, hS, hD, h480⟩ := ladder_exists NEED b
  have hDe := hL.D_eq
  have hm := Dbar_mono hN
  have e := Dbar_eq_nsqBar NEED'
  refine ⟨S, L, hDe ▸ hL, hS, by omega, by omega, fun h => by have := h480 h; omega⟩

/-- Facts of a ladder used downstream (Lemmas 10, 11, (O)): every cell lies in `[b, b + D)`, the
cells are distinct, the squares are squares, and the ones are available. -/
theorem LadAt.cells_mem {b D S : ℕ} {L : Lad} (h : LadAt b D S L) :
    ∀ x ∈ L.cells, b ≤ x ∧ x < b + D := by
  intro x hx
  have := h.1.subset hx
  rw [List.mem_range'_1] at this
  exact this

theorem LadAt.cells_nodup {b D S : ℕ} {L : Lad} (h : LadAt b D S L) : L.cells.Nodup :=
  h.1.nodup_iff.2 List.nodup_range'

#print axioms coreLad_at
#print axioms nest_step
#print axioms ladder_exists
#print axioms ladder_exists_mono

end PowerProducts
