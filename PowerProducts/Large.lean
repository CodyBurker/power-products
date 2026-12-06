import PowerProducts.Layout
import PowerProducts.GadCounts
import PowerProducts.LemmaZ
import PowerProducts.ExpPartition
import PowerProducts.QGadget

/-!
# The Power Products conjecture for all sufficiently large n (construction M1)

`power_products_ge : ∀ n ≥ 2⁵⁶ + 42000, Nonempty (Solution n)` and
`power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n)`.

Assembly of `research/asymptotic_proof.md`:
1. `layout` (Lemma B): core, gadgets of top cells, parity swap; `[1, 2n] ~ core ++ gadget cells ++ E`.
2. `exp_partition` (Lemma E): `E ~` squares `Qreg ++ Qirr` with many blocks and 210-squares.
3. Gadget type counts: the tiles of tops 6, 10, 18, 32 give ≥ Φ(A/m) − 2 gadgets of types
   AB1, AB2, AB3, star (`tile_count_ge`, `tile6/10/18/32`, the layout's per-tile counts).
4. `lemmaZ`: valid QGs with total defect 0 using exactly the gadget cells and the squares.
5. `solution_of_QGs`.

Every numeric hypothesis is "linear in A ≥ polylog in A": it is closed by `omega` from
`10⁹ (log₂ A + 1)⁴ ≤ A` (`polylog_explicit`, A ≥ 2⁵⁶) and the integer bounds
`8x ≤ 35 Φ(x) + 53`, `35 Φ(x) ≤ 8x + 53` (`roughCount_bound`) at x = A, A/6, A/10, A/18, A/32.
-/

namespace PowerProducts

open Classical in
/-- Gadgets on the tile of top `v`: at least `Φ(A / v) − 2` of them. -/
theorem gads_tile_count (r A : ℕ) (gads : List (Tile × ℕ))
    (hcnt : ∀ τ, gads.countP (fun g => g.1 = τ) + 1 ≥
      ((Finset.Icc 1 A).filter (fun x => topCell x ∧ ¬ coreCell r x ∧ tileOf (sv x) = τ)).card)
    (v : V4) (hv : (tileOf v).t4 = v) (T : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (hT : (tileOf v).typ = T) :
    roughCount (A / V4.val v) ≤ gads.countP (fun g => decide (g.1.typ = T)) + 2 := by
  have h1 := tile_count_ge r A v hv
  have h2 := hcnt (tileOf v)
  have h3 : gads.countP (fun g => decide (g.1 = tileOf v)) ≤
      gads.countP (fun g => decide (g.1.typ = T)) := by
    apply List.countP_mono_left
    intro g _ hg
    simp only [decide_eq_true_eq] at hg ⊢
    rw [hg, hT]
  omega

/-- **Construction M1**, given a threshold `A₀` beyond which `10⁹ (log₂ A + 1)⁴ ≤ A`. -/
theorem power_products_of_polylog (A₀ : ℕ)
    (hA₀ : ∀ A ≥ A₀, 10 ^ 9 * (Nat.log 2 A + 1) ^ 4 ≤ A) :
    ∀ n ≥ A₀ + 42000, Nonempty (Solution n) := by
  intro n hn
  obtain ⟨r, A, gads, Del, Add, -, hcore, hperm, hgads, -, hElen, hDl, hAl, -, -, hAddm, -,
    hDelm, hodd, -, hcnt, -, hAN, hNA, h103, hnA⟩ := layout n (by omega)
  have hPA := hA₀ A (by omega)
  have hEdef : expList A (2 * n) (coreJ r) Del Add =
      ((smoothList A).flatMap (classRun A)).filter (fun x => x ∉ Del) ++ Add ++
        ((List.range' (A + 1) (2 * n - coreJ r - A)).filter (fun x => x ∉ Del)) := rfl
  -- Lemma E
  obtain ⟨Qreg, Qirr, hQperm, hQnorm, hQsh, hShc, hblk, hQirr, hR⟩ :=
    exp_partition A (2 * n) (coreJ r) Del Add (by omega) (by omega) (by omega) hDl hAl
      (fun x hx => ⟨(hAddm x hx).2.2.2.1, (hAddm x hx).2.2.2.2, (hAddm x hx).2.1⟩)
      (fun x hx => (hDelm x hx).2.2.1)
      (by rw [hEdef, hElen]; omega) (by rw [hEdef]; exact hodd)
  rw [classLo_one, classHi_one] at hQirr hR
  -- numbers of E are ≤ 2n
  have hEsub : ∀ x ∈ expList A (2 * n) (coreJ r) Del Add, x ≤ 2 * n := by
    intro x hx
    rw [hEdef] at hx
    have := hperm.subset (List.mem_append_right _ hx)
    rw [List.mem_range'_1] at this
    omega
  have hq : ∀ q ∈ Qreg ++ Qirr, NormSq q ∧ q.2.1 ≤ 2 * n ∧ q.2.2.1 ≤ 2 * n := by
    intro q hq
    refine ⟨hQnorm q hq, hEsub _ (hQperm.subset ?_), hEsub _ (hQperm.subset ?_)⟩ <;>
      exact List.mem_flatMap.2 ⟨q, hq, by simp [sqList]⟩
  have hg : ∀ g ∈ gads, GOk g ∧ g.1.typ ∈ tyAll ∧
      ∀ i, |g.1.typ.1 i| ≤ (10 : ℤ) ∧ |g.1.typ.2 i| ≤ (10 : ℤ) := by
    intro g hg
    obtain ⟨h1, h2, h3, -⟩ := hgads g hg
    obtain ⟨hm, hb⟩ := typ_mem_of h1
    exact ⟨⟨h2.1, h3⟩, hm, hb⟩
  have hlen : gads.length = Qreg.length + Qirr.length := by
    have h := hQperm.length_eq
    rw [length_flat_sq, List.length_append, hEdef, hElen] at h
    omega
  -- gadget type counts
  have c1 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile6.1 _ tile6.2
  have c2 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile10.1 _ tile10.2
  have c3 := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile18.1 _ tile18.2
  have cs := gads_tile_count r A gads (fun τ => (hcnt τ).1) _ tile32.1 _ tile32.2
  rw [show V4.val (1, 1, 0, 0) = 6 by decide] at c1
  rw [show V4.val (1, 0, 1, 0) = 10 by decide] at c2
  rw [show V4.val (1, 2, 0, 0) = 18 by decide] at c3
  rw [show V4.val (5, 0, 0, 0) = 32 by decide] at cs
  have hTy : tyAll.card ≤ 50 := tyAll_card.trans (by rw [show fixedTiles.length = 49 by rfl])
  -- Φ bounds
  have b0 := roughCount_bound A
  have b6 := roughCount_bound (A / 6)
  have b10 := roughCount_bound (A / 10)
  have b18 := roughCount_bound (A / 18)
  have b32 := roughCount_bound (A / 32)
  have hP1 : 1 ≤ (Nat.log 2 A + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  generalize (Nat.log 2 A + 1) ^ 4 = P at hPA hblk hQirr hR hShc hP1
  -- Lemma Z
  obtain ⟨b0a, b0b, -⟩ := b0
  obtain ⟨b6a, b6b, -⟩ := b6
  obtain ⟨b10a, b10b, -⟩ := b10
  obtain ⟨b18a, b18b, -⟩ := b18
  obtain ⟨b32a, b32b, -⟩ := b32
  obtain ⟨T, hT⟩ : ∃ T, tyAll.card = T := ⟨_, rfl⟩
  rw [hT] at hTy
  have z1 : tyAll.card + 900 ≤ Qreg.countP (fun q => decide (IsBlk q)) := by rw [hT]; omega
  have z2 : 4 * (2 * n / 210 + 1) ≤ Qirr.countP (fun q => q.2.1 = q.1 + 210) := by omega
  have z3 : 2 * n ≤ 210 * (2 * n / 210 + 1) := by omega
  have z4 : 12 * 10 * (tyAll.card + 2) ≤ 210 * (2 * n / 210 + 1) := by rw [hT]; omega
  have z5 : 2 ≤ gads.countP (fun g => decide (g.1.typ = typStar)) := by omega
  have z6 : 2 * (2 * n / 210 + 1) + 440 ≤ gads.countP (fun g => decide (g.1.typ = typAB1)) := by
    omega
  have z7 : (2 * n / 210 + 1) + 230 ≤ gads.countP (fun g => decide (g.1.typ = typAB2)) := by omega
  have z8 : (2 * n / 210 + 1) + 230 ≤ gads.countP (fun g => decide (g.1.typ = typAB3)) := by omega
  have z9 : Qirr.length + (shapeSet A).card + tyAll.card + 1000 ≤
      gads.countP (fun g => decide (g.1.typ = typAB1)) +
      gads.countP (fun g => decide (g.1.typ = typAB2)) +
      gads.countP (fun g => decide (g.1.typ = typAB3)) := by rw [hT]; omega
  obtain ⟨gs, hgsok, hgsbal, hgsperm⟩ :=
    lemmaZ (2 * n) (2 * n / 210 + 1) 10 gads Qreg Qirr tyAll (shapeSet A) hg hq hQsh hlen
      z1 z2 z3 z4 z5 z6 z7 z8 z9
  refine solution_of_QGs n _ _ hcore gs hgsok hgsbal ?_
  refine (List.Perm.append_left _ (hgsperm.trans (List.Perm.append_left _ hQperm))).trans ?_
  rw [hEdef, ← List.append_assoc]
  exact hperm

/-- `10⁹ (L + 1)⁴ ≤ 2^L` for `L ≥ 56`. -/
theorem polylog_explicit_aux {L : ℕ} (hL : 56 ≤ L) : 10 ^ 9 * (L + 1) ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h : (L + 1 + 1) ^ 4 ≤ 2 * (L + 1) ^ 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 56 := ⟨L - 56, by omega⟩
      ring_nf
      nlinarith [sq_nonneg m, mul_nonneg (Nat.zero_le m) (sq_nonneg m)]
    calc 10 ^ 9 * (L + 1 + 1) ^ 4 ≤ 10 ^ 9 * (2 * (L + 1) ^ 4) := Nat.mul_le_mul_left _ h
      _ = 2 * (10 ^ 9 * (L + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (L + 1) := by ring

/-- `10⁹ (log₂ A + 1)⁴ ≤ A` for `A ≥ 2⁵⁶`. -/
theorem polylog_explicit {A : ℕ} (hA : 2 ^ 56 ≤ A) : 10 ^ 9 * (Nat.log 2 A + 1) ^ 4 ≤ A := by
  have hA0 : A ≠ 0 := by positivity
  have hL : 56 ≤ Nat.log 2 A := Nat.le_log_of_pow_le (by norm_num) hA
  exact (polylog_explicit_aux hL).trans (Nat.pow_log_le_self 2 hA0)

/-- **Power Products for every n ≥ 2⁵⁶ + 42000** (Lean-certified, construction M1). -/
theorem power_products_ge (n : ℕ) (hn : 2 ^ 56 + 42000 ≤ n) : Nonempty (Solution n) :=
  power_products_of_polylog (2 ^ 56) (fun _ hA => polylog_explicit hA) n hn

/-- **Power Products for all sufficiently large n.** -/
theorem power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n) :=
  ⟨2 ^ 56 + 42000, power_products_ge⟩

end PowerProducts
