import PowerProducts.Design
import PowerProducts.Rough
import Mathlib

/-!
# Smooth–rough decomposition and the hybrid tiling (WP2 of `research/plan_full_lean.md`)

Every positive integer is uniquely `val v · k` with `v ∈ ℕ⁴` an exponent vector over 2, 3, 5, 7
and `k` 7-rough (`exists_smooth_rough`, `smooth_rough_unique`). Gadget cells `val(tᵢ)·k`
therefore never collide unless the tile cells and the multipliers agree.
-/

namespace PowerProducts

theorem coprime_210_iff (k : ℕ) :
    Nat.Coprime k 210 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 7 ∣ k := by
  have h : (210 : ℕ) = 2 * 3 * 5 * 7 := by norm_num
  have c : ∀ p, Nat.Prime p → (Nat.Coprime k p ↔ ¬ p ∣ k) := fun p hp => by
    rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd
  rw [h, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    c 2 Nat.prime_two, c 3 Nat.prime_three, c 5 (by norm_num), c 7 (by norm_num)]
  tauto

/-- The factorization of `val v` at the four primes. -/
theorem factorization_val (v : V4) :
    (V4.val v).factorization 2 = v.1 ∧ (V4.val v).factorization 3 = v.2.1 ∧
    (V4.val v).factorization 5 = v.2.2.1 ∧ (V4.val v).factorization 7 = v.2.2.2 := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  simp only [V4.val]
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.prime_two.factorization, Nat.prime_three.factorization,
    p5.factorization, p7.factorization]

theorem factorization_rough {k p : ℕ} (hk : Nat.Coprime k 210) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    k.factorization p = 0 := by
  rw [coprime_210_iff] at hk
  apply Nat.factorization_eq_zero_of_not_dvd
  rcases hp with rfl | rfl | rfl | rfl <;> tauto

/-- **Uniqueness** of the smooth–rough decomposition. -/
theorem smooth_rough_unique {v w : V4} {k l : ℕ} (hk : Nat.Coprime k 210) (hl : Nat.Coprime l 210)
    (h : V4.val v * k = V4.val w * l) : v = w ∧ k = l := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have key : ∀ p, (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) →
      (V4.val v).factorization p = (V4.val w).factorization p := by
    intro p hp
    have := congrArg (fun x => x.factorization p) h
    rw [Nat.factorization_mul (V4.val_pos v).ne' hk0, Nat.factorization_mul (V4.val_pos w).ne' hl0,
      Finsupp.add_apply, Finsupp.add_apply, factorization_rough hk hp,
      factorization_rough hl hp] at this
    simpa using this
  obtain ⟨a1, a2, a3, a4⟩ := factorization_val v
  obtain ⟨b1, b2, b3, b4⟩ := factorization_val w
  have e1 := key 2 (by norm_num)
  have e2 := key 3 (by norm_num)
  have e3 := key 5 (by norm_num)
  have e4 := key 7 (by norm_num)
  have hvw : v = w := by
    obtain ⟨v1, v2, v3, v4⟩ := v
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only at a1 a2 a3 a4 b1 b2 b3 b4
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  subst hvw
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (V4.val_pos v) h⟩

/-- **Existence** of the smooth–rough decomposition. -/
theorem exists_smooth_rough (x : ℕ) (hx : 0 < x) :
    ∃ v : V4, ∃ k, Nat.Coprime k 210 ∧ x = V4.val v * k := by
  obtain ⟨a, x1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' 2 (by norm_num)
  have hx1 : x1 ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨b, x2, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx1 3 (by norm_num)
  have hx2 : x2 ≠ 0 := by rintro rfl; simp at hx1
  obtain ⟨c, x3, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx2 5 (by norm_num)
  have hx3 : x3 ≠ 0 := by rintro rfl; simp at hx2
  obtain ⟨d, k, h7, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx3 7 (by norm_num)
  refine ⟨(a, b, c, d), k, ?_, ?_⟩
  · rw [coprime_210_iff]
    refine ⟨fun h => h2 ?_, fun h => h3 ?_, fun h => h5 ?_, h7⟩
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _
    · exact Dvd.dvd.mul_left h _
  · simp only [V4.val]; ring

/-! ## The hybrid tiling

A tile is four exponent vectors `t1, t2, t3, t4` with `t1 + t4 = t2 + t3` (cells `val tᵢ`,
listed in increasing order). The 7-smooth numbers are tiled by
* T0 tiles `{s, 2s, 3s, 6s}` with `s = 4^a 9^b 5^c 7^d > 1000` (`t0Tile`), and
* 49 fixed tiles (`fixedTiles`, from `data/tilings/hybrid_S1000.json`) covering exactly the
  smooth numbers whose T0 base `4^⌊i/2⌋ 9^⌊j/2⌋ 5^c 7^d` is ≤ 1000.
-/

structure Tile where
  t1 : V4
  t2 : V4
  t3 : V4
  t4 : V4
  deriving DecidableEq, Repr

def Tile.cells (τ : Tile) : List V4 := [τ.t1, τ.t2, τ.t3, τ.t4]

/-- The tile relation `t1 + t4 = t2 + t3` and the cell order with ratio ≤ 6. -/
def Tile.Good (τ : Tile) : Prop :=
  V4.add τ.t1 τ.t4 = V4.add τ.t2 τ.t3 ∧ V4.val τ.t1 < V4.val τ.t2 ∧ V4.val τ.t2 < V4.val τ.t3 ∧
    V4.val τ.t3 < V4.val τ.t4 ∧ V4.val τ.t4 ≤ 6 * V4.val τ.t1

instance (τ : Tile) : Decidable τ.Good := by unfold Tile.Good; infer_instance

/-- The T0 base of an exponent vector: `4^⌊i/2⌋ 9^⌊j/2⌋ 5^c 7^d`. -/
def t0Base (v : V4) : V4 := (2 * (v.1 / 2), 2 * (v.2.1 / 2), v.2.2.1, v.2.2.2)

/-- The T0 tile `{s, 2s, 3s, 6s}` of a base `s`. -/
def t0Tile (b : V4) : Tile :=
  ⟨b, (b.1 + 1, b.2), (b.1, b.2.1 + 1, b.2.2), (b.1 + 1, b.2.1 + 1, b.2.2)⟩

def fixedTiles : List Tile :=
  [⟨(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)⟩,
    ⟨(2, 0, 0, 0), (0, 0, 1, 0), (3, 0, 0, 0), (1, 0, 1, 0)⟩,
    ⟨(0, 0, 0, 1), (0, 2, 0, 0), (1, 0, 0, 1), (1, 2, 0, 0)⟩,
    ⟨(2, 1, 0, 0), (0, 1, 1, 0), (4, 0, 0, 0), (2, 0, 1, 0)⟩,
    ⟨(0, 1, 0, 1), (3, 1, 0, 0), (2, 0, 0, 1), (5, 0, 0, 0)⟩,
    ⟨(0, 0, 2, 0), (1, 1, 1, 0), (0, 0, 1, 1), (1, 1, 0, 1)⟩,
    ⟨(0, 3, 0, 0), (2, 2, 0, 0), (0, 2, 1, 0), (2, 1, 1, 0)⟩,
    ⟨(3, 0, 1, 0), (1, 0, 2, 0), (3, 0, 0, 1), (1, 0, 1, 1)⟩,
    ⟨(4, 1, 0, 0), (1, 3, 0, 0), (6, 0, 0, 0), (3, 2, 0, 0)⟩,
    ⟨(0, 0, 0, 2), (0, 2, 0, 1), (2, 1, 0, 1), (2, 3, 0, 0)⟩,
    ⟨(0, 1, 2, 0), (4, 0, 1, 0), (1, 2, 1, 0), (5, 1, 0, 0)⟩,
    ⟨(0, 4, 0, 0), (0, 1, 1, 1), (0, 3, 1, 0), (0, 0, 2, 1)⟩,
    ⟨(1, 0, 0, 2), (4, 0, 0, 1), (1, 2, 0, 1), (4, 2, 0, 0)⟩,
    ⟨(2, 0, 2, 0), (3, 1, 1, 0), (0, 0, 3, 0), (1, 1, 2, 0)⟩,
    ⟨(7, 0, 0, 0), (2, 0, 1, 1), (6, 1, 0, 0), (1, 1, 1, 1)⟩,
    ⟨(0, 1, 0, 2), (1, 4, 0, 0), (2, 0, 0, 2), (3, 3, 0, 0)⟩,
    ⟨(5, 0, 1, 0), (3, 1, 0, 1), (2, 2, 1, 0), (0, 3, 0, 1)⟩,
    ⟨(3, 0, 2, 0), (5, 0, 0, 1), (0, 2, 2, 0), (2, 2, 0, 1)⟩,
    ⟨(4, 1, 1, 0), (8, 0, 0, 0), (1, 3, 1, 0), (5, 2, 0, 0)⟩,
    ⟨(0, 5, 0, 0), (1, 1, 0, 2), (2, 4, 0, 0), (3, 0, 0, 2)⟩,
    ⟨(0, 0, 1, 2), (1, 0, 3, 0), (0, 0, 0, 3), (1, 0, 2, 1)⟩,
    ⟨(3, 0, 1, 1), (2, 1, 2, 0), (4, 1, 0, 1), (3, 2, 1, 0)⟩,
    ⟨(0, 2, 1, 1), (6, 0, 1, 0), (1, 3, 0, 1), (7, 1, 0, 0)⟩,
    ⟨(0, 1, 3, 0), (4, 0, 2, 0), (0, 4, 1, 0), (4, 3, 0, 0)⟩,
    ⟨(2, 1, 1, 1), (6, 0, 0, 1), (1, 2, 2, 0), (5, 1, 1, 0)⟩,
    ⟨(0, 2, 0, 2), (1, 5, 0, 0), (1, 0, 1, 2), (2, 3, 1, 0)⟩,
    ⟨(2, 0, 3, 0), (0, 1, 2, 1), (4, 0, 1, 1), (2, 1, 0, 2)⟩,
    ⟨(3, 2, 0, 1), (9, 0, 0, 0), (0, 4, 0, 1), (6, 2, 0, 0)⟩,
    ⟨(3, 1, 2, 0), (1, 2, 1, 1), (7, 0, 1, 0), (5, 1, 0, 1)⟩,
    ⟨(0, 0, 4, 0), (0, 3, 2, 0), (2, 0, 2, 1), (2, 3, 0, 1)⟩,
    ⟨(3, 4, 0, 0), (4, 2, 1, 0), (0, 6, 0, 0), (1, 4, 1, 0)⟩,
    ⟨(1, 0, 0, 3), (0, 1, 1, 2), (4, 0, 0, 2), (3, 1, 1, 1)⟩,
    ⟨(1, 1, 3, 0), (8, 1, 0, 0), (0, 0, 3, 1), (7, 0, 0, 1)⟩,
    ⟨(5, 0, 2, 0), (5, 3, 0, 0), (2, 2, 2, 0), (2, 5, 0, 0)⟩,
    ⟨(1, 2, 0, 2), (0, 3, 1, 1), (2, 0, 1, 2), (1, 1, 2, 1)⟩,
    ⟨(6, 1, 1, 0), (3, 0, 3, 0), (7, 2, 0, 0), (4, 1, 2, 0)⟩,
    ⟨(0, 1, 0, 3), (0, 3, 0, 2), (6, 1, 0, 1), (6, 3, 0, 0)⟩,
    ⟨(3, 3, 1, 0), (5, 0, 1, 1), (1, 4, 0, 1), (3, 1, 0, 2)⟩,
    ⟨(0, 5, 1, 0), (1, 0, 4, 0), (0, 5, 0, 1), (1, 0, 3, 1)⟩,
    ⟨(1, 3, 2, 0), (3, 0, 2, 1), (1, 6, 0, 0), (3, 3, 0, 1)⟩,
    ⟨(5, 2, 1, 0), (1, 1, 1, 2), (9, 1, 0, 0), (5, 0, 0, 2)⟩,
    ⟨(2, 1, 3, 0), (4, 1, 1, 1), (0, 1, 4, 0), (2, 1, 2, 1)⟩,
    ⟨(3, 2, 2, 0), (1, 3, 1, 1), (3, 0, 1, 2), (1, 1, 0, 3)⟩,
    ⟨(7, 1, 1, 0), (3, 5, 0, 0), (4, 3, 1, 0), (0, 7, 0, 0)⟩,
    ⟨(4, 1, 0, 2), (0, 1, 3, 1), (7, 1, 0, 1), (3, 1, 3, 0)⟩,
    ⟨(5, 1, 2, 0), (7, 3, 0, 0), (1, 1, 4, 0), (3, 3, 2, 0)⟩,
    ⟨(1, 5, 1, 0), (1, 3, 0, 2), (2, 3, 2, 0), (2, 1, 1, 2)⟩,
    ⟨(5, 1, 1, 1), (1, 5, 0, 1), (5, 3, 1, 0), (1, 7, 0, 0)⟩,
    ⟨(3, 1, 2, 1), (5, 1, 0, 2), (1, 1, 3, 1), (3, 1, 1, 2)⟩]

/-- Is `v` in the fixed part (T0 base ≤ 1000)? -/
def inFixed (v : V4) : Bool := decide (V4.val (t0Base v) ≤ 1000)

/-- The tile of a smooth exponent vector. -/
def tileOf (v : V4) : Tile :=
  if inFixed v then (fixedTiles.find? (fun τ => decide (v ∈ τ.cells))).getD (t0Tile (t0Base v))
  else t0Tile (t0Base v)

theorem t0Base_t0Tile_cells (b : V4) (hb : t0Base b = b) : ∀ w ∈ (t0Tile b).cells, t0Base w = b := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [t0Base, Prod.mk.injEq] at hb
  obtain ⟨h1, h2, -, -⟩ := hb
  simp only [Tile.cells, t0Tile, List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl) <;> simp only [t0Base, Prod.mk.injEq, and_true] <;> omega

theorem t0Base_idem (v : V4) : t0Base (t0Base v) = t0Base v := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp only [t0Base, Prod.mk.injEq, and_true]
  omega

theorem mem_t0Tile (v : V4) : v ∈ (t0Tile (t0Base v)).cells := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp [Tile.cells, t0Tile, t0Base]
  omega

theorem t0Tile_good (b : V4) : (t0Tile b).Good := by
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Tile.Good, t0Tile, V4.add, V4.val, pow_succ]
  refine ⟨by simp [V4.add]; omega, ?_, ?_, ?_, ?_⟩ <;>
  · have : 0 < 2 ^ b1 * 3 ^ b2 * 5 ^ b3 * 7 ^ b4 := by positivity
    nlinarith

theorem le_of_prod4 {a b c d : ℕ} (h : a * b * c * d ≤ 1000) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) : a ≤ 1000 ∧ b ≤ 1000 ∧ c ≤ 1000 ∧ d ≤ 1000 := by
  have hpos : 0 < a * b * c * d := by positivity
  refine ⟨le_trans (Nat.le_of_dvd hpos ?_) h, le_trans (Nat.le_of_dvd hpos ?_) h,
    le_trans (Nat.le_of_dvd hpos ?_) h, le_trans (Nat.le_of_dvd hpos ?_) h⟩
  · exact Dvd.intro (b * c * d) (by ring)
  · exact Dvd.intro (a * c * d) (by ring)
  · exact Dvd.intro (a * b * d) (by ring)
  · exact Dvd.intro (a * b * c) (by ring)

/-- The box containing the fixed part. -/
def fixedBox : List V4 :=
  (List.range 10).flatMap fun a => (List.range 8).flatMap fun b => (List.range 5).flatMap fun c =>
    (List.range 4).map fun d => (a, b, c, d)

theorem mem_fixedBox {v : V4} (h : inFixed v = true) : v ∈ fixedBox := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [inFixed, t0Base, V4.val] at h
  replace h := of_decide_eq_true h
  have h1a := Nat.one_le_pow (2 * (a / 2)) 2 (by norm_num)
  have h1b := Nat.one_le_pow (2 * (b / 2)) 3 (by norm_num)
  have h1c := Nat.one_le_pow c 5 (by norm_num)
  have h1d := Nat.one_le_pow d 7 (by norm_num)
  obtain ⟨h2, h3, h5, h7⟩ := le_of_prod4 h h1a h1b h1c h1d
  have ha : a < 10 := by
    by_contra hc
    have : 2 ^ 10 ≤ 2 ^ (2 * (a / 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hb : b < 8 := by
    by_contra hc
    have : 3 ^ 8 ≤ 3 ^ (2 * (b / 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc : c < 5 := by
    by_contra hc
    have : 5 ^ 5 ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hd : d < 4 := by
    by_contra hc
    have : 7 ^ 4 ≤ 7 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  simp only [fixedBox, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

/-- The kernel-checked facts about the fixed tiles. -/
def fixedOK : Bool :=
  fixedTiles.all (fun τ => decide τ.Good && τ.cells.all (fun w => inFixed w && decide (tileOf w = τ))) &&
  fixedBox.all (fun v => !inFixed v ||
    ((fixedTiles.find? (fun τ => decide (v ∈ τ.cells))).isSome && decide (v ∈ (tileOf v).cells)))

theorem fixedOK_true : fixedOK = true := by decide +kernel

/-! ## The tiling theorem -/

/-- Every smooth vector lies in its tile. -/
theorem mem_tileOf (v : V4) : v ∈ (tileOf v).cells := by
  by_cases h : inFixed v = true
  · have h1 := fixedOK_true
    simp only [fixedOK, Bool.and_eq_true, List.all_eq_true] at h1
    have := h1.2 v (mem_fixedBox h)
    simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  · simp only [tileOf, h]; exact mem_t0Tile v

/-- Every tile is good (relation, increasing cells, ratio ≤ 6). -/
theorem tileOf_good (v : V4) : (tileOf v).Good := by
  by_cases h : inFixed v = true
  · have h1 := fixedOK_true
    simp only [fixedOK, Bool.and_eq_true, List.all_eq_true] at h1
    have hm := mem_tileOf v
    simp only [tileOf, h, if_true] at hm ⊢
    cases hf : fixedTiles.find? (fun τ => decide (v ∈ τ.cells)) with
    | none => simp [hf]; exact t0Tile_good _
    | some τ =>
      have := (h1.1 τ (List.mem_of_find?_eq_some hf)).1
      simpa [hf] using this
  · simp only [tileOf, h]; exact t0Tile_good _

theorem find_isSome {v : V4} (h : inFixed v = true) :
    (fixedTiles.find? (fun τ => decide (v ∈ τ.cells))).isSome = true := by
  have h1 := fixedOK_true
  simp only [fixedOK, Bool.and_eq_true, List.all_eq_true] at h1
  have h2 := h1.2 v (mem_fixedBox h)
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
  exact h2.1

/-- Tiles partition: every cell of the tile of `v` has the same tile. -/
theorem tileOf_of_mem {v w : V4} (hw : w ∈ (tileOf v).cells) : tileOf w = tileOf v := by
  by_cases h : inFixed v = true
  · have h1 := fixedOK_true
    simp only [fixedOK, Bool.and_eq_true, List.all_eq_true] at h1
    have hv : tileOf v = (fixedTiles.find? (fun τ => decide (v ∈ τ.cells))).getD
        (t0Tile (t0Base v)) := by simp [tileOf, h]
    have hs := find_isSome h
    cases hf : fixedTiles.find? (fun τ => decide (v ∈ τ.cells)) with
    | none => rw [hf] at hs; simp at hs
    | some τ =>
      rw [hv, hf, Option.getD_some] at hw ⊢
      have := (h1.1 τ (List.mem_of_find?_eq_some hf)).2 w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
  · have hv : tileOf v = t0Tile (t0Base v) := by simp [tileOf, h]
    rw [hv] at hw ⊢
    have hw' := t0Base_t0Tile_cells (t0Base v) (t0Base_idem v) w hw
    have hfw : inFixed w = false := by
      simp only [inFixed, decide_eq_false_iff_not, hw', not_le]
      simp only [inFixed, decide_eq_true_eq, not_le] at h
      exact h
    rw [show tileOf w = t0Tile (t0Base w) by simp [tileOf, hfw], hw']

end PowerProducts
