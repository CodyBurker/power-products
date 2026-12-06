import PowerProducts.LayoutLow
import PowerProducts.ExpPartition

/-!
# L0 with the swap structure (audit item R1) and node E

`layout_low` describes `Del` and `Add` only by membership facts. Here:
* `layout_m3s`: `layout_m3` (same hypotheses, same proof) plus the `SW` block below.
* `layout_m3x` (n ≥ 8462): the conclusion of `layout_low` plus the `SW` block:
  `A` is a non-core top cell; either no swap (`Del = Add = []`, `Atop = A`), or a swap with
  `τ' ∈ {tauA, tauB}`, `Del = gadNums τ' (swapK τ' A)` (also as explicit cells
  `[k', 2k', 3k', 6k']` / `[4k', 5k', 8k', 10k']`), `Add = gadNums (tileOf (sv A)) (rough A)`,
  `A ∈ Add` (R2), `Atop = m k'` (`m = 6, 10` the top value of `τ'`), `A < Atop ≤ A + 100`,
  `k'` rough, `A / m < k' ≤ A / m + 10`, no rough number in `(A / m, k')`.
* `expList_facts` (node E, Lemmas 1, 2, 3, 3′ of `research/m3_proof.md` §2.1), from the `SW`
  block, the `Add` facts, `500 ≤ A` and `A + 200 < N − j`; with a hole `kh` (`= k'` for a `τA`
  swap, else `0`).
* `sorted_gaps`: Lemma 3 (and its "at most one exceptional gap") for any strictly increasing
  enumeration of `E`.
* `layout_m3e` (n ≥ 8462): `layout_m3x` and `expList_facts` in one existential.
-/

namespace PowerProducts

theorem gadNums_tauA (k : ℕ) : gadNums tauA k = [k, 2 * k, 3 * k, 6 * k] := by
  simp [gadNums, tauA, Tile.cells, V4.val]

theorem gadNums_tauB (k : ℕ) : gadNums tauB k = [4 * k, 5 * k, 8 * k, 10 * k] := by
  simp [gadNums, tauB, Tile.cells, V4.val]

theorem tauA_val : V4.val tauA.t4 = 6 := by decide +kernel
theorem tauB_val : V4.val tauB.t4 = 10 := by decide +kernel

/-- The swap multiplier: the least rough number above `A / m`. -/
theorem swapK_bounds {τ : Tile} (hτ : τ = tauA ∨ τ = tauB) {A : ℕ} (hA : 10 ≤ A) :
    A / V4.val τ.t4 < swapK τ A ∧ swapK τ A ≤ A / V4.val τ.t4 + 10 ∧
    A < V4.val τ.t4 * swapK τ A ∧ V4.val τ.t4 * swapK τ A ≤ A + 100 ∧
    (∀ y, A / V4.val τ.t4 < y → y < swapK τ A → ¬ Nat.Coprime y 210) := by
  have hm : V4.val τ.t4 = 6 ∨ V4.val τ.t4 = 10 := by
    rcases hτ with rfl | rfl
    · exact Or.inl tauA_val
    · exact Or.inr tauB_val
  set m := V4.val τ.t4 with hmdef
  set k := swapK τ A with hkdef
  have hk1 : 1 ≤ A / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  obtain ⟨hk2, hk3⟩ : A / m < k ∧ k ≤ A / m + 10 := next_rough hk1
  have hk2' : A < m * k := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < m by omega)).1 hk2
    rw [mul_comm]; exact this
  have hk3' : m * k ≤ A + 100 := by
    have h1 : m * k ≤ m * (A / m + 10) := Nat.mul_le_mul_left _ hk3
    have h2 : m * (A / m) ≤ A := Nat.mul_div_le A m
    rcases hm with h | h <;> rw [h] at h1 h2 ⊢ <;> omega
  refine ⟨hk2, hk3, hk2', hk3', ?_⟩
  intro y hy1 hy2 hyc
  have hkc : Nat.Coprime k 210 := rho_coprime _
  have hrk : roughCount k = roughCount (A / m) + 1 := roughCount_rho _
  have h4 : roughCount y < roughCount k := by
    by_contra hc
    have := (rough_le_iff hkc).2 (by omega : roughCount k ≤ roughCount y)
    omega
  have := (rough_le_iff hyc).2 (by omega : roughCount y ≤ roughCount (A / m))
  omega

open Classical in
/-- `layout_m3` with the swap structure (`SW` block, R1/R2). -/
theorem layout_m3s (n : ℕ)
    (h20 : 20 < selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4))
    (hroom : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) + 200 <
      2 * n - coreJ (n % 4)) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop : ℕ),
      ((1 ≤ A ∧ topCell A ∧ ¬ coreCell r A) ∧
        ((Del = [] ∧ Add = [] ∧ Atop = A) ∨
          ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
            Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
            Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
            Nat.Coprime (swapK τ' A) 210 ∧
            A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
            (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
            ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
              (τ' = tauB ∧
                Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A])))) ∧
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
      4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16 := by
  set r := n % 4 with hr
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hcl, hcm, hc13⟩ := core_length hr4
  have hcore := coreSmall_facts r
  set c := (coreL r).length + (coreR r).length with hc
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  set A := selA r G with hAdef
  have hgc : gcount r A = G := gcount_selA r G
  have h4G : 4 * G ≤ A := hgc ▸ baseSet_card_le r A
  have hG1 : 1 ≤ G := by
    by_contra h0
    have hG0 : G = 0 := by omega
    have : selA r 0 = 0 := (Nat.find_eq_zero (gcount_unbounded r 0)).2 (Nat.zero_le _)
    rw [← hG0] at this
    omega
  obtain ⟨hA1, hAtop, hAcore⟩ := selA_top (r := r) hG1
  have hj := coreJ_le r
  have hAN : A + 200 < 2 * n - coreJ r := hroom
  have hNA : 2 * n ≤ 2 * A + 26 := by omega
  have hA20 : 20 < A := h20
  -- parity of the unswapped exponent set
  let E1 := (smoothList A).flatMap (classRun A)
  let E3 := List.range' (A + 1) (2 * n - coreJ r - A)
  let odd : ℕ → Bool := fun x => decide (x % 2 = 1)
  by_cases hpar : (E1.countP odd + E3.countP odd) % 2 = 0
  · -- no swap
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A false [] [] [] (by omega) hA20 hAN (by omega) (by simp)
        List.nodup_nil (by simp) rfl rfl (by simp) rfl
    refine ⟨r, A, ((topList r A).filter (fun t => !false || t != A)).map gadOf ++ [], [], [], A,
      ⟨⟨hA1, hAtop, hAcore⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) [] [] List.nodup_nil (by simp) (by omega) odd
    simp only [List.countP_nil, add_zero] at hpi
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, by simp, ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
    show (E.countP odd) % 2 = 0
    rw [hpi]; exact hpar
  · -- parity swap
    set Add := gadNums (tileOf (sv A)) (rough A) with hAdd
    set τ' := if Add.countP odd % 2 = 0 then tauB else tauA with hτ'
    have hτ : τ' = tauA ∨ τ' = tauB := by
      rw [hτ']; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨hkc, hk1, hfix, hgood, hDn, hDel'⟩ := swap_facts (r := r) hτ (A := A) (by omega)
    set k' := swapK τ' A
    have hodd : (Add.countP odd + (gadNums τ' k').countP odd) % 2 = 1 := by
      have hk2 := coprime_odd hkc
      rw [hτ']
      split_ifs with h
      · rw [odd_count_tauB hk2]; omega
      · rw [odd_count_tauA hk2]; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
      layout_gen n r A true (gadNums τ' k') Add [(τ', k')] (by omega) hA20 hAN (by omega)
        (fun _ => ⟨hA1, hAtop, hAcore⟩) hDn hDel' (by simp) rfl
        (by
          intro g hg
          rw [List.mem_singleton] at hg
          subst hg
          exact ⟨Or.inl hfix, hgood, by omega, hkc⟩) (by simp [hAdd])
    refine ⟨r, A, ((topList r A).filter (fun t => !true || t != A)).map gadOf ++ [(τ', k')],
      gadNums τ' k', Add, V4.val τ'.t4 * k', ⟨⟨hA1, hAtop, hAcore⟩, Or.inr ?_⟩, ?_⟩
    · obtain ⟨b1, b2, b3, b4, b5⟩ := swapK_bounds hτ (A := A) (by omega)
      refine ⟨τ', hτ, rfl, rfl, (mem_gadget_top (by omega) hAtop).2
        ⟨by omega, (topCell_iff (by omega)).1 hAtop⟩, rfl, b3, b4, hkc, b1, b2, b5, ?_⟩
      rcases hτ with h | h
      · refine Or.inl ⟨h, ?_⟩
        show gadNums τ' (swapK τ' A) = _
        rw [h]; exact gadNums_tauA _
      · refine Or.inr ⟨h, ?_⟩
        show gadNums τ' (swapK τ' A) = _
        rw [h]; exact gadNums_tauB _
    intro N cl cr E
    have hpi := parity_id A N (coreJ r) (gadNums τ' k') Add hDn
      (fun y hy => by obtain ⟨a, -, b, c, -⟩ := hDel' y hy; exact ⟨a, b, c⟩) (by omega) odd
    refine ⟨rfl, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hDel', ?_, g12, g13,
      by omega, hAN, hNA, by omega⟩
    show (E.countP odd) % 2 = 0
    have h2 : E.countP odd + (gadNums τ' k').countP odd =
        E1.countP odd + E3.countP odd + Add.countP odd := hpi
    omega


open Classical in
/-- **L0 for M3 (R1).** `layout_low` plus the swap structure. The conclusion of `layout` (without `103 A ≤ 100 (N − j)`)
together with the layout facts M3 needs, for the same `A`:
`A ≥ 16122` (F7), the exact identity `hi + 4 t = 8 gadgetCount A` (hi = N − j, t = coreT r),
the room `D̄(hi − ⌈A/6⌉) + A + 100 ≤ hi` (F4, G-R), and `hi ≤ 1.07346 A + 342` (F5). -/
theorem layout_m3x (n : ℕ) (hn : 8462 ≤ n) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop : ℕ),
      (16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
        RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000) ∧
      ((1 ≤ A ∧ topCell A ∧ ¬ coreCell r A) ∧
        ((Del = [] ∧ Add = [] ∧ Atop = A) ∨
          ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
            Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
            Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
            Nat.Coprime (swapK τ' A) 210 ∧
            A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
            (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
            ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
              (τ' = tauB ∧
                Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A])))) ∧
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
      4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16 := by
  -- the facts for any `A` whose count matches `n`
  have key : ∀ r A, r = n % 4 → (coreL r).length + (coreR r).length + 4 * gcount r A = n →
      16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
        RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000 := by
    intro r A hr hc
    have hA := A_ge_of_count hr hn hc
    have hh := hi_eq hr hc
    have e := gcount_add_coreT r A (by omega)
    refine ⟨hA, by omega, ?_, ?_⟩
    · rw [hh]; exact room_all r A hA
    · rw [hh]; exact hi_upper r A
  set r := n % 4 with hr
  set c := (coreL r).length + (coreR r).length with hcdef
  have hr4 : r < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨-, -, hc13⟩ := core_length hr4
  have hcm := (core_length hr4).2.1
  set G := (n - c) / 4 with hG
  have hnG : c + 4 * G = n := by
    have : n % 4 = r := rfl
    omega
  have hgc : gcount r (selA r G) = G := gcount_selA r G
  obtain ⟨hA0, -, hroom0, -⟩ := key r (selA r G) rfl (by rw [hgc]; exact hnG)
  have hD : 476 ≤ Dbar (2 * n - coreJ r - (selA r G + 5) / 6) := by unfold Dbar; omega
  unfold RoomOK at hroom0
  have e1 : selA (n % 4) ((n - ((coreL (n % 4)).length + (coreR (n % 4)).length)) / 4) =
      selA r G := rfl
  have e2 : coreJ (n % 4) = coreJ r := rfl
  obtain ⟨r', A, gads, Del, Add, Atop, hsw, h⟩ := layout_m3s n (by rw [e1]; omega) (by rw [e1, e2]; omega)
  refine ⟨r', A, gads, Del, Add, Atop, ?_, hsw, h⟩
  have h' := h
  dsimp only at h'
  obtain ⟨hr', -, -, -, hlen, -, -, -, -, -, -, -, -, -, hg, -⟩ := h'
  exact key r' A hr' (by rw [← hg]; exact hlen)


/-! ## Node E: Lemmas 1, 2, 3, 3′ of `research/m3_proof.md` §2.1 -/

theorem cellMax_rough {x : ℕ} (hx : Nat.Coprime x 210) : cellMax x = 6 * x := by
  obtain ⟨e1, e2⟩ := sv_rough_of_eq (x := x) (v := ((0, 0, 0, 0) : V4)) hx (by simp [V4.val])
  have h6 : V4.val (tileOf ((0, 0, 0, 0) : V4)).t4 = 6 := by decide +kernel
  rw [cellMax, e1, e2, h6]

theorem coprime_pos {x : ℕ} (hx : Nat.Coprime x 210) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · rw [h] at hx; norm_num at hx
  · exact h

theorem not_coprime_of_dvd {x p : ℕ} (hp : p ∣ 210) (hp1 : 1 < p) (hx : p ∣ x) :
    ¬ Nat.Coprime x 210 := by
  intro hc
  have := (Nat.Coprime.coprime_dvd_left hx hc).eq_one_of_dvd hp
  omega

theorem mem_expList {A N j : ℕ} {Del Add : List ℕ} {x : ℕ} :
    x ∈ expList A N j Del Add ↔
      ((1 ≤ x ∧ x ≤ A ∧ A < cellMax x) ∧ x ∉ Del) ∨ x ∈ Add ∨
        ((A < x ∧ x ≤ N - j) ∧ x ∉ Del) := by
  simp only [expList, List.mem_append, List.mem_filter, mem_flatMap_classRun, List.mem_range',
    decide_eq_true_eq]
  constructor
  · rintro ((h | h) | ⟨⟨i, hi, rfl⟩, hd⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hd⟩)
  · rintro (h | h | ⟨⟨h1, h2⟩, hd⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨⟨x - (A + 1), by omega, by omega⟩, hd⟩

/-- **Node E** (Lemmas 1, 2, 3, 3′). `kh` is the only possibly missing rough number of
`(A/6, A]` (`kh = k'` for a swap with `τA`, else `kh = 0`). Consecutive elements `a < b` of `E`
have no rough number strictly between them other than `kh`, and `b − a ≤ 10`, or
`b − a ≤ 20` with `a < kh < b`. -/
theorem expList_facts {A N j Atop : ℕ} {Del Add : List ℕ} (hA : 500 ≤ A) (hN : A + 200 < N - j)
    (hAdd : ∀ x ∈ Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ A)
    (hsw : (Del = [] ∧ Add = [] ∧ Atop = A) ∨
          ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
            Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
            Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
            Nat.Coprime (swapK τ' A) 210 ∧
            A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
            (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
            ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
              (τ' = tauB ∧
                Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A]))) :
    ∃ kh : ℕ,
      (kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
        Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
      A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
      (∀ x ∈ expList A N j Del Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ N - j) ∧
      (∀ x, A < x → x ≤ N - j → x ≠ Atop → x ∈ expList A N j Del Add) ∧
      (∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ expList A N j Del Add) ∧
      (Del ≠ [] → A ∈ expList A N j Del Add) ∧
      (∀ a ∈ expList A N j Del Add, ∀ b ∈ expList A N j Del Add, a < b →
        (∀ y, a < y → y < b → y ∉ expList A N j Del Add) →
        (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
        (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20))) := by
  -- the data of the swap
  obtain ⟨kh, hkh, hAtop1, hAtop2, hAtopR, hDelAbove, hDelRough, hAE⟩ :
      ∃ kh : ℕ,
        (kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
          Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
        A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
        (∀ x ∈ Del, A < x → x = Atop) ∧ (∀ x ∈ Del, Nat.Coprime x 210 → x = kh) ∧
        (Del ≠ [] → A ∈ Add) := by
    rcases hsw with ⟨h1, h2, h3⟩ | ⟨τ', -, -, -, hAA, h1, h2, h3, hkc, -, -, -, hc⟩
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by simp [h1], by simp [h1],
        fun h => absurd h1 h⟩
    · set k := swapK τ' A
      have hk0 : 0 < k := coprime_pos hkc
      rcases hc with ⟨hτ, hD⟩ | ⟨hτ, hD⟩
      · have hm : Atop = 6 * k := by rw [h1, hτ, tauA_val]
        refine ⟨k, Or.inr ⟨hkc, by omega, by omega, by rw [hD]; simp, hm, hD⟩, by omega, h3, ?_,
          ?_, ?_, fun _ => hAA⟩
        · intro _; rw [hm]; exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨3 * k, by ring⟩
        · intro x hx hxA
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        · intro x hx hxc
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hxc (not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨k, rfl⟩)
          · exact absurd hxc (not_coprime_of_dvd (p := 3) (by norm_num) (by norm_num) ⟨k, rfl⟩)
          · exact absurd hxc (not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨3 * k, by ring⟩)
      · have hm : Atop = 10 * k := by rw [h1, hτ, tauB_val]
        refine ⟨0, Or.inl rfl, by omega, h3, ?_, ?_, ?_, fun _ => hAA⟩
        · intro _; rw [hm]; exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨5 * k, by ring⟩
        · intro x hx hxA
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        · intro x hx hxc
          rw [hD] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          exfalso
          rcases hx with rfl | rfl | rfl | rfl
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨2 * k, by ring⟩ hxc
          · exact not_coprime_of_dvd (p := 5) (by norm_num) (by norm_num) ⟨k, rfl⟩ hxc
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨4 * k, by ring⟩ hxc
          · exact not_coprime_of_dvd (p := 2) (by norm_num) (by norm_num) ⟨5 * k, by ring⟩ hxc
  -- Lemma 1
  have L1 : ∀ x ∈ expList A N j Del Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ N - j := by
    intro x hx
    rcases mem_expList.1 hx with ⟨⟨h1, h2, h3⟩, -⟩ | h | ⟨⟨h1, h2⟩, -⟩
    · exact ⟨h1, (nonbase_gt h1 h3).le, by omega⟩
    · obtain ⟨a, b, c⟩ := hAdd x h; exact ⟨a, b, by omega⟩
    · exact ⟨by omega, by omega, h2⟩
  -- Lemma 2 (a)
  have L2a : ∀ x, A < x → x ≤ N - j → x ≠ Atop → x ∈ expList A N j Del Add := by
    intro x h1 h2 h3
    exact mem_expList.2 (Or.inr (Or.inr ⟨⟨h1, h2⟩, fun hd => h3 (hDelAbove x hd h1)⟩))
  -- Lemma 2 (b)
  have L2b : ∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ expList A N j Del Add := by
    intro x hc h1 h2 h3
    refine mem_expList.2 (Or.inl ⟨⟨coprime_pos hc, h2, by rw [cellMax_rough hc]; exact h1⟩, ?_⟩)
    exact fun hd => h3 (hDelRough x hd hc)
  have LA : Del ≠ [] → A ∈ expList A N j Del Add := fun h =>
    mem_expList.2 (Or.inr (Or.inl (hAE h)))
  refine ⟨kh, hkh, hAtop1, hAtop2, hAtopR, L1, L2a, L2b, LA, ?_⟩
  -- Lemmas 3, 3′
  intro a ha b hb hab hcons
  have G1 : ∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh := by
    intro y h1 h2 hc
    by_contra hne
    have hy := hcons y h1 h2
    obtain ⟨-, ha6, -⟩ := L1 a ha
    obtain ⟨-, -, hbhi⟩ := L1 b hb
    by_cases hyA : y ≤ A
    · exact hy (L2b y hc (by omega) hyA hne)
    · by_cases hyt : y = Atop
      · exact hAtopR (by omega) (hyt ▸ hc)
      · exact hy (L2a y (by omega) (by omega) hyt)
  refine ⟨G1, ?_⟩
  have ha1 : 1 ≤ a := (L1 a ha).1
  obtain ⟨r1, r2⟩ := next_rough ha1
  set ρ1 := rho (roughCount a)
  by_cases hb1 : b ≤ ρ1
  · left; omega
  · have e1 := G1 ρ1 r1 (by omega) (rho_coprime _)
    obtain ⟨s1, s2⟩ := next_rough (show 1 ≤ ρ1 by omega)
    set ρ2 := rho (roughCount ρ1)
    by_cases hb2 : b ≤ ρ2
    · right; exact ⟨by omega, by omega, by omega⟩
    · have e2 := G1 ρ2 (by omega) (by omega) (rho_coprime _)
      omega

/-- Adjacent entries of a strictly increasing list have no entry strictly between them. -/
theorem adjacent_no_between {L : List ℕ} (hL : L.Pairwise (· < ·)) (i : ℕ)
    (h : i + 1 < L.length) : ∀ y ∈ L, ¬ (L[i] < y ∧ y < L[i + 1]) := by
  intro y hy ⟨h1, h2⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
  have P := List.pairwise_iff_getElem.1 hL
  rcases lt_trichotomy k i with hki | rfl | hki
  · exact absurd (P k i hk (by omega) hki) (by omega)
  · omega
  · rcases lt_trichotomy k (i + 1) with hk2 | rfl | hk2
    · omega
    · omega
    · exact absurd (P (i + 1) k h hk hk2) (by omega)

/-- **Lemma 3 for a sorted enumeration** `L` of `E`: every gap is `≤ 10`, except gaps around
`kh`, which are `≤ 20`; there is at most one such gap; no rough number other than `kh` lies
strictly inside a gap (Lemma 3′). -/
theorem sorted_gaps {E L : List ℕ} {kh : ℕ} (hL : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L ↔ x ∈ E)
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → (∀ y, a < y → y < b → y ∉ E) →
      (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
      (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20))) :
    (∀ i (h : i + 1 < L.length),
      (∀ y, L[i] < y → y < L[i + 1] → Nat.Coprime y 210 → y = kh) ∧
      (L[i + 1] ≤ L[i] + 10 ∨ (L[i] < kh ∧ kh < L[i + 1] ∧ L[i + 1] ≤ L[i] + 20))) ∧
    (∀ i i' (h : i + 1 < L.length) (h' : i' + 1 < L.length),
      L[i] + 10 < L[i + 1] → L[i'] + 10 < L[i' + 1] → i = i') := by
  have P := List.pairwise_iff_getElem.1 hL
  have G : ∀ i (h : i + 1 < L.length),
      (∀ y, L[i] < y → y < L[i + 1] → Nat.Coprime y 210 → y = kh) ∧
      (L[i + 1] ≤ L[i] + 10 ∨ (L[i] < kh ∧ kh < L[i + 1] ∧ L[i + 1] ≤ L[i] + 20)) := by
    intro i h
    refine hgap _ ((hmem _).1 (List.getElem_mem _)) _ ((hmem _).1 (List.getElem_mem _))
      (P i (i + 1) (by omega) h (by omega)) ?_
    intro y h1 h2 hy
    exact adjacent_no_between hL i h y ((hmem y).2 hy) ⟨h1, h2⟩
  refine ⟨G, ?_⟩
  intro i i' h h' g1 g2
  have k1 := (G i h).2
  have k2 := (G i' h').2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : L[i + 1] ≤ L[i'] := by
      rcases Nat.lt_or_ge (i + 1) i' with h3 | h3
      · exact (P _ _ h (by omega) h3).le
      · have : i + 1 = i' := by omega
        subst this; exact le_refl _
    omega
  · have : L[i' + 1] ≤ L[i] := by
      rcases Nat.lt_or_ge (i' + 1) i with h3 | h3
      · exact (P _ _ h' (by omega) h3).le
      · have : i' + 1 = i := by omega
        subst this; exact le_refl _
    omega

open Classical in
/-- **L0 + E in one object**: `layout_m3x` together with the conclusion of `expList_facts`
(Lemmas 1, 2, 3, 3′) for `E = expList A (2n) (coreJ r) Del Add` (= the `E` of the `let`). -/
theorem layout_m3e (n : ℕ) (hn : 8462 ≤ n) :
    ∃ (r A : ℕ) (gads : List (Tile × ℕ)) (Del Add : List ℕ) (Atop kh : ℕ),
      (16122 ≤ A ∧ 2 * n - coreJ r + 4 * coreT r = 8 * gadgetCount A ∧
        RoomOK A (2 * n - coreJ r) ∧ 100000 * (2 * n - coreJ r) ≤ 107346 * A + 34200000) ∧
      ((1 ≤ A ∧ topCell A ∧ ¬ coreCell r A) ∧
        ((Del = [] ∧ Add = [] ∧ Atop = A) ∨
          ∃ τ', (τ' = tauA ∨ τ' = tauB) ∧ Del = gadNums τ' (swapK τ' A) ∧
            Add = gadNums (tileOf (sv A)) (rough A) ∧ A ∈ Add ∧
            Atop = V4.val τ'.t4 * swapK τ' A ∧ A < Atop ∧ Atop ≤ A + 100 ∧
            Nat.Coprime (swapK τ' A) 210 ∧
            A / V4.val τ'.t4 < swapK τ' A ∧ swapK τ' A ≤ A / V4.val τ'.t4 + 10 ∧
            (∀ y, A / V4.val τ'.t4 < y → y < swapK τ' A → ¬ Nat.Coprime y 210) ∧
            ((τ' = tauA ∧ Del = [swapK τ' A, 2 * swapK τ' A, 3 * swapK τ' A, 6 * swapK τ' A]) ∨
              (τ' = tauB ∧
                Del = [4 * swapK τ' A, 5 * swapK τ' A, 8 * swapK τ' A, 10 * swapK τ' A])))) ∧
      ((kh = 0 ∨ (Nat.Coprime kh 210 ∧ A < 6 * kh ∧ kh ≤ A ∧ kh ∈ Del ∧ Atop = 6 * kh ∧
          Del = [kh, 2 * kh, 3 * kh, 6 * kh])) ∧
        A ≤ Atop ∧ Atop ≤ A + 100 ∧ (A < Atop → ¬ Nat.Coprime Atop 210) ∧
        (∀ x ∈ expList A (2 * n) (coreJ r) Del Add, 0 < x ∧ A ≤ 6 * x ∧ x ≤ 2 * n - coreJ r) ∧
        (∀ x, A < x → x ≤ 2 * n - coreJ r → x ≠ Atop → x ∈ expList A (2 * n) (coreJ r) Del Add) ∧
        (∀ x, Nat.Coprime x 210 → A < 6 * x → x ≤ A → x ≠ kh → x ∈ expList A (2 * n) (coreJ r) Del Add) ∧
        (Del ≠ [] → A ∈ expList A (2 * n) (coreJ r) Del Add) ∧
        (∀ a ∈ expList A (2 * n) (coreJ r) Del Add, ∀ b ∈ expList A (2 * n) (coreJ r) Del Add, a < b →
          (∀ y, a < y → y < b → y ∉ expList A (2 * n) (coreJ r) Del Add) →
          (∀ y, a < y → y < b → Nat.Coprime y 210 → y = kh) ∧
          (b ≤ a + 10 ∨ (a < kh ∧ kh < b ∧ b ≤ a + 20)))) ∧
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
      4 * gads.length ≤ A ∧ A + 200 < N - coreJ r ∧ N ≤ 2 * A + 26 ∧ n ≤ A + 16 := by
  obtain ⟨r, A, gads, Del, Add, Atop, hlow, hsw, h⟩ := layout_m3x n hn
  have h' := h
  dsimp only at h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hAddm, -, -, -, -, -, -, hAN, -, -⟩ := h'
  obtain ⟨kh, hE⟩ := expList_facts (A := A) (N := 2 * n) (j := coreJ r) (Del := Del)
    (by have := hlow.1; omega) hAN (fun x hx => ⟨(hAddm x hx).1, (hAddm x hx).2.2.2.1, (hAddm x hx).2.2.2.2⟩) hsw.2
  exact ⟨r, A, gads, Del, Add, Atop, kh, hlow, hsw, hE, h⟩

#print axioms layout_m3x
#print axioms layout_m3e
#print axioms sorted_gaps
#print axioms expList_facts

end PowerProducts
