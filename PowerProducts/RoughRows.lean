import PowerProducts.Rows
import PowerProducts.ClassDecomp

/-!
# The rough class as 48 rows (construction M1, `research/asymptotic_proof.md` §3.3)

The run `rho i`, `lo ≤ i < hi`, of 7-rough numbers splits into at most 48 rows (arithmetic
progressions of step 210), one per residue `i mod 48`, i.e. one per rough residue mod 210.
Row `j` (`j < min 48 (hi − lo)`) starts at `rho (lo + j)` and has `⌈(hi − lo − j)/48⌉` cells
`rho (lo + j + 48 t) = rho (lo + j) + 210 t`. The rows lie in distinct residue classes mod 210,
so `rows_squares_disjoint` applies (`rough_run_rows`).
-/

namespace PowerProducts

theorem rho_add_mul_48 (i t : ℕ) : rho (i + 48 * t) = rho i + 210 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i + 48 * (t + 1) = i + 48 * t + 48 by ring, rho_add_48, ih]
    ring

theorem rho_mod_210 (i : ℕ) : rho i % 210 = RES.getD (i % 48) 0 := by
  have h := (RES_spec (i % 48) (Nat.mod_lt _ (by norm_num))).2.2
  simp only [rho]
  omega

theorem rho_mod_210_inj {a b : ℕ} (h : rho a % 210 = rho b % 210) : a % 48 = b % 48 := by
  rw [rho_mod_210, rho_mod_210] at h
  have ha := (RES_spec (a % 48) (Nat.mod_lt _ (by norm_num))).2.1
  have hb := (RES_spec (b % 48) (Nat.mod_lt _ (by norm_num))).2.1
  rw [h] at ha
  omega

/-- The index list of the rows: row `j` holds the indices `lo + j + 48 t`, `t < ⌈(n − j)/48⌉`. -/
def rowIdx (lo n : ℕ) : List ℕ :=
  (List.range (min 48 n)).flatMap
    (fun j => (List.range ((n - j + 47) / 48)).map (fun t => lo + j + 48 * t))

theorem mem_rowIdx {lo n x : ℕ} : x ∈ rowIdx lo n ↔ lo ≤ x ∧ x < lo + n := by
  simp only [rowIdx, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, t, ht, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x - lo) % 48, by omega, (x - lo) / 48, by omega, by omega⟩

theorem rowIdx_nodup (lo n : ℕ) : (rowIdx lo n).Nodup := by
  rw [rowIdx, List.nodup_flatMap]
  refine ⟨fun j _ => List.nodup_range.map (fun a b h => by omega), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne ?_
  intro j hj j' hj' hne
  simp only [List.mem_range] at hj hj'
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  simp only [List.mem_map, List.mem_range] at hx hx'
  obtain ⟨t, -, rfl⟩ := hx
  obtain ⟨t', -, h⟩ := hx'
  omega

theorem range'_perm_rowIdx (lo n : ℕ) : (List.range' lo n).Perm (rowIdx lo n) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_range' ..) (rowIdx_nodup lo n)]
  intro x
  rw [mem_rowIdx, List.mem_range'_1]

/-- The rows of the run `[lo, hi)`. -/
def roughRows (lo hi : ℕ) : List (ℕ × ℕ) :=
  (List.range (min 48 (hi - lo))).map (fun j => (rho (lo + j), (hi - lo - j + 47) / 48))

theorem roughRows_flatMap (lo hi : ℕ) :
    (roughRows lo hi).flatMap (fun r => rowCells r.1 r.2 ∅) = (rowIdx lo (hi - lo)).map rho := by
  rw [roughRows, rowIdx, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr (fun j _ => ?_)
  simp only [rowCells, Finset.notMem_empty, not_false_eq_true, decide_true,
    List.filter_true, List.map_map]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, rho_add_mul_48]

/-- **The rough class run as rows.** The run `rho i`, `i ∈ [lo, hi)`, is (up to order) the union
of at most 48 rows of step 210 in distinct residue classes mod 210; each row starts at some
`rho i` with `lo ≤ i < lo + 48`, and its top cell lies within 210 below the top cell `rho (hi−1)`
of the run. -/
theorem rough_run_rows (lo hi : ℕ) :
    ∃ rows : List (ℕ × ℕ), rows.length ≤ 48 ∧ (rows.map (fun r => r.1 % 210)).Nodup ∧
      (∀ r ∈ rows, ∃ i, lo ≤ i ∧ i < lo + 48 ∧ r.1 = rho i) ∧
      (∀ r ∈ rows, r.1 + 210 * (r.2 - 1) ≤ rho (hi - 1) ∧ rho (hi - 1) < r.1 + 210 * r.2 ∨
        r.2 = 0) ∧
      ((List.range' lo (hi - lo)).map rho).Perm (rows.flatMap (fun r => rowCells r.1 r.2 ∅)) := by
  refine ⟨roughRows lo hi, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [roughRows, List.length_map, List.length_range]
    omega
  · rw [roughRows, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb h
    simp only [List.mem_range, Function.comp] at ha hb h
    have := rho_mod_210_inj h
    omega
  · intro r hr
    simp only [roughRows, List.mem_map, List.mem_range] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    exact ⟨lo + j, by omega, by omega, rfl⟩
  · intro r hr
    simp only [roughRows, List.mem_map, List.mem_range] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    left
    simp only
    set L := (hi - lo - j + 47) / 48 with hL
    have hL1 : 0 < L := by omega
    constructor
    · have e := rho_add_mul_48 (lo + j) (L - 1)
      rw [← e]
      exact rho_strictMono.monotone (by omega)
    · have e := rho_add_mul_48 (lo + j) L
      rw [← e]
      exact rho_strictMono (by omega)
  · rw [roughRows_flatMap]
    exact (range'_perm_rowIdx lo (hi - lo)).map rho

/-- The rough class (`s = 1`) run is `rho i`, `i ∈ [classLo A 1, classHi A 1)`. -/
theorem classRun_one_perm (A : ℕ) :
    (classRun A 1).Perm ((List.range' (classLo A 1) (classHi A 1 - classLo A 1)).map rho) := by
  apply List.Perm.of_eq
  simp only [classRun, one_mul]

end PowerProducts
