import BinaryDesign.Cover
import BinaryDesign.Demand

/-! # Part 9: Design L, end to end (conditional on the fields still open)

`binary_of_designLOpen` proves `BinaryTheorem` (every `n ≥ 4096` has a solution) from the
`PartitionOK` fields of `designL n` that are not yet proven, collected in `DesignLOpen`.
Everything else (O1, zero, len for columns `k ≥ 3`, ghost, bank1/2/4, lvDistinct, bankLv, len1, maxBound,
parity) is discharged here by theorems above. -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- `DPartition` (local copy in `DesignL.lean`) as the interface's `Partition` -/
def toPart (P : DPartition) : Partition := ⟨P.groups, P.demand, P.junk, P.j, P.e⟩

/-- the coin levels of Design L: eights, sixteens, then the `c - 1` C-triples of size `4c` -/
def levelsL (n : ℕ) : List (ℕ × ℕ) :=
  [((dSizes n (designL n)).count 8, 8), ((dSizes n (designL n)).count 16, 16),
    (cD n - 1, 4 * cD n)]

end PowerProducts.DesignL

/-! ## Part 9a: `maxBound` from `cover` and `len1` (LEAN) -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

theorem two_natAbs_defectAt_le (M : ℕ) : ∀ (s : ℕ) (g : SignedGroup), (∀ t ∈ g, t.1 ≤ M) →
    2 * (defectAt s g).natAbs ≤ g.length * (2 * s + g.length - 1) * M
  | _, [], _ => by simp [defectAt]
  | s, (e, b) :: g, h => by
      have he : e ≤ M := h (e, b) (by simp)
      have ih := two_natAbs_defectAt_le M (s + 1) g (fun t ht => h t (by simp [ht]))
      have h1 : (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)).natAbs = s * e := by
        split_ifs <;> simp [Int.natAbs_mul]
      have h2 := Int.natAbs_add_le (if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ))
        (defectAt (s + 1) g)
      rw [h1] at h2
      have h3 : s * e ≤ s * M := Nat.mul_le_mul_left _ he
      have h4 : g.length * (2 * (s + 1) + g.length - 1) * M + 2 * (s * M)
          = (g.length + 1) * (2 * s + (g.length + 1) - 1) * M := by
        rcases Nat.eq_zero_or_pos g.length with hg | hg
        · rw [hg]; simp only [zero_mul, zero_add, one_mul, Nat.add_sub_cancel]; ring
        · obtain ⟨l, hl⟩ : ∃ l, g.length = l + 1 := ⟨g.length - 1, by omega⟩
          rw [hl]
          have e1 : 2 * (s + 1) + (l + 1) - 1 = 2 * s + l + 2 := by omega
          have e2 : 2 * s + (l + 1 + 1) - 1 = 2 * s + l + 1 := by omega
          rw [e1, e2]; ring
      show 2 * ((if b then -((s * e : ℕ) : ℤ) else ((s * e : ℕ) : ℤ)) + defectAt (s + 1) g).natAbs
        ≤ (g.length + 1) * (2 * s + (g.length + 1) - 1) * M
      rw [← h4]
      omega

theorem junkSizes_le (M : ℕ) : ∀ (s : ℕ) (l : List ℕ), (∀ e ∈ l, e ≤ M) →
    ∀ d ∈ junkSizes s l, d ≤ (s + l.length) * M
  | _, [], _, d, hd => by simp [junkSizes] at hd
  | s, e :: l, h, d, hd => by
      simp only [junkSizes, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := h e (by simp)
        simp only [List.length_cons]
        nlinarith
      · have := junkSizes_le M (s + 1) l (fun x hx => h x (by simp [hx])) d hd
        simp only [List.length_cons]
        have e1 : s + 1 + l.length = s + (l.length + 1) := by omega
        rw [e1] at this; exact this

theorem demandOf_le6 (L : ℕ) : ∀ x ∈ demandOf L, x ≤ 6 := by
  intro x hx
  unfold demandOf at hx
  split_ifs at hx <;> simp only [List.mem_cons, List.mem_replicate] at hx <;> omega

theorem pow_ge_lin (t : ℕ) (ht : 13 ≤ t) : 512 * (t + 1) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

theorem colLen_one_le (n : ℕ) (hn : 4096 ≤ n) : 512 * colLen n 1 ≤ 2 * n := by
  unfold colLen
  rw [Nat.div_one]
  have hp := Nat.pow_log_le_self 2 (show 2 * n ≠ 0 by omega)
  rcases Nat.lt_or_ge (Nat.log 2 (2 * n)) 13 with h | h
  · omega
  · have := pow_ge_lin _ h; omega

theorem mem_le_of_cover {n : ℕ} {P : Partition} (hc : (partExps n P).Perm (expList n P.j))
    {x : ℕ} (hx : x ∈ partExps n P) : x ≤ 2 * n := by
  have := hc.subset hx
  simp only [expList, List.mem_filter, List.mem_range'] at this
  omega

/-- **maxBound** for Design L, from `cover`, `len1` and `sizesMatch` -/
theorem designL_maxBound (n : ℕ) (hn : 4096 ≤ n)
    (hlen1 : start1 n + (designL n).junk.length = colLen n 1)
    (hsz : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand))
    (hcov : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)) :
    ∀ d ∈ dSizes n (designL n), d ≤ 4 * 1 + 4 + levelTotal (levelsL n) := by
  have hc := cD_ge n hn
  obtain ⟨c', hc'⟩ : ∃ c', cD n = c' + 1 := ⟨cD n - 1, by omega⟩
  have hcN : 2 * n < 32 * (c' + 2) := by unfold cD at hc'; omega
  have hc255 : 255 ≤ c' := by omega
  have hLT : (cD n - 1) * (4 * cD n) ≤ levelTotal (levelsL n) := by
    unfold levelTotal levelsL; simp; omega
  rw [hc', Nat.add_sub_cancel] at hLT
  have hL := colLen_one_le n hn
  intro d hd
  simp only [dSizes, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨g, hg, rfl⟩ | hd
  · -- a group: length ≤ 6, entries ≤ 2n
    have hlen : g.length ≤ 6 := by
      have : g.length ∈ (colKeys n).flatMap (designL n).demand :=
        hsz.subset (List.mem_map_of_mem hg)
      simp only [List.mem_flatMap] at this
      obtain ⟨k, -, hk⟩ := this
      exact demandOf_le6 _ _ hk
    have hent : ∀ t ∈ g, t.1 ≤ 2 * n := fun t ht => mem_le_of_cover hcov (by
      simp only [partExps, toPart, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inl (Or.inl ⟨t, ⟨g, hg, ht⟩, rfl⟩))
    have hb := two_natAbs_defectAt_le (2 * n) 0 g hent
    have h30 : g.length * (2 * 0 + g.length - 1) ≤ 30 := by
      interval_cases h : g.length <;> omega
    have hb2 : 2 * (gDefect g).natAbs ≤ 30 * (2 * n) :=
      hb.trans (Nat.mul_le_mul_right _ h30)
    have : 15 * (2 * n) ≤ c' * (4 * (c' + 1)) := by nlinarith
    omega
  · -- a junk cell: position < colLen n 1, entry ≤ 2n
    have hent : ∀ e ∈ (designL n).junk, e ≤ 2 * n := fun e he => mem_le_of_cover hcov (by
      simp only [partExps, toPart, List.mem_append]
      exact Or.inl (Or.inr he))
    have hb := junkSizes_le (2 * n) _ _ hent d hd
    rw [hlen1] at hb
    have h1 : 512 * (colLen n 1 * (2 * n)) ≤ (2 * n) * (2 * n) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hL
    have h2 : (2 * n) * (2 * n) ≤ (32 * (c' + 2)) * (32 * (c' + 2)) :=
      Nat.mul_le_mul hcN.le hcN.le
    have h3 : (32 * (c' + 2)) * (32 * (c' + 2)) ≤ 512 * (c' * (4 * (c' + 1))) := by nlinarith
    omega

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_maxBound

/-! ## Part 9b: `len1` from `cover` and `sizesMatch` (LEAN): a counting argument -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- **len (column 1)** for Design L: the exponent count `n` (from `cover`, O1 and the base
count) minus the cells of the columns `k ≥ 3` (from `sizesMatch` and `len` for `k ≥ 3`). -/
theorem designL_len1 (n : ℕ) (hn : 4096 ≤ n)
    (hsz : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand))
    (hcov : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)) :
    start1 n + (designL n).junk.length = colLen n 1 := by
  have hghost := designL_ghost n hn
  have hj : n % 4 = 1 → ((designL n).j * (designL n).j) % 2 = 1 ∧
      n < 2 * ((designL n).j * (designL n).j) ∧ (designL n).j * (designL n).j ≤ 2 * n := by
    intro _
    have hjeq : (designL n).j = pD n := rfl
    rw [hjeq]
    obtain ⟨hmem, h2, h3⟩ := hghost
    have hodd := (mem_colKeys hmem).1
    refine ⟨?_, by omega, h3⟩
    rw [Nat.mul_mod, hodd]
  have hlenE := Cover.length_expList (show 2 ≤ n by omega) hj
  have hP := hcov.length_eq
  have hg : (((toPart (designL n)).groups.flatMap id).map Prod.fst).length =
      ((colKeys n).map (fun k => ((designL n).demand k).sum)).sum := by
    rw [List.length_map, List.length_flatMap, ← Cover.sum_flatMap_eq, ← hsz.sum_eq]
    rfl
  have hlen : (partExps n (toPart (designL n))).length =
      (((toPart (designL n)).groups.flatMap id).map Prod.fst).length +
      (designL n).junk.length + (if n % 4 = 1 then 2 else 0) := by
    unfold partExps
    rw [List.length_append, List.length_append]
    congr 1
    split_ifs <;> rfl
  have hcols : ∀ k ∈ colKeys n, (if n % 4 = 1 ∧ k = (designL n).j then 1 else 0) +
      ((designL n).demand k).sum = colLen n k := by
    intro k hk
    have := designL_len_cols n hn k hk
    convert this using 2 <;> rfl
  have h1 : start1 n ≤ colLen n 1 := by unfold start1 colLen; split_ifs <;> omega
  have hcount := Cover.column_demand_count (j := (designL n).j) (show 2 ≤ n by omega)
    (fun k => ((designL n).demand k).sum) (colLen n 1 - start1 n) hcols (by omega)
    (fun _ => hghost.1)
  omega

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_len1

/-! # Part 10: `sizesMatch` for Design L, reduced to `qNeed n ≤ (allq n).length` (LEAN)

Uses `BinaryDemand.designL_ineqs_D` and `BinaryDemand.designL_demand_perm` (Demand.lean of
`exp/binary-residues` 62be555, pasted above; its definitions are verbatim copies of
`DesignL.lean`'s, so they agree with ours by `rfl`). -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

theorem map_length_replicate (l : List SignedGroup) (k : ℕ) (h : ∀ g ∈ l, g.length = k) :
    l.map List.length = List.replicate l.length k := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨g, hg, rfl⟩ := hb
  exact h g hg

theorem allq_len4 (n : ℕ) : ∀ g ∈ allq n, g.length = 4 := by
  intro g hg
  simp only [allq, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · simp only [coins, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  · simp only [looses, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨A, B, rfl⟩ := pairUp_fst _ _ g hg; rfl
    · obtain ⟨A, B, rfl⟩ := pairUp_fst _ _ g hg; rfl
  · simp only [quads, List.mem_flatMap] at hg
    obtain ⟨r, -, hg⟩ := hg
    simp only [runQuads, List.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    rfl

theorem groups_lengths (n : ℕ) (hq : qNeed n ≤ (allq n).length) :
    (designL n).groups.map List.length =
      List.replicate (FD n) 5 ++ List.replicate (HD n) 6 ++ List.replicate (cD n) 3 ++
        List.replicate (aD n - FD n) 3 ++ List.replicate (qNeed n) 4 := by
  have hC : ∀ sw : Bool, (if sw then ctrsSw n else ctrs n).map List.length =
      List.replicate (cD n) 3 := by
    intro sw
    rw [map_length_replicate _ 3]
    · cases sw <;> simp [ctrs, ctrsSw]
    · intro g hg
      cases sw
      · simp only [Bool.false_eq_true, ite_false, ctrs, List.mem_map] at hg
        obtain ⟨j, -, rfl⟩ := hg; rfl
      · simp only [ite_true, ctrsSw, List.mem_map] at hg
        obtain ⟨j, -, rfl⟩ := hg
        split_ifs <;> rfl
  have hF : (fives n).map List.length = List.replicate (FD n) 5 := by
    rw [map_length_replicate _ 5]
    · simp [fives]
    · intro g hg; simp only [fives, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
  have hH : (sixes n).map List.length = List.replicate (HD n) 6 := by
    rw [map_length_replicate _ 6]
    · simp [sixes]
    · intro g hg; simp only [sixes, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
  have hT : (triples n).map List.length = List.replicate (aD n - FD n) 3 := by
    rw [map_length_replicate _ 3]
    · simp [triples]
    · intro g hg; simp only [triples, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
  have hQ : ((allq n).take (qNeed n)).map List.length = List.replicate (qNeed n) 4 := by
    rw [map_length_replicate _ 4]
    · simp [List.length_take]; omega
    · intro g hg; exact allq_len4 n g (List.mem_of_mem_take hg)
  simp only [designL, designL0, atoms, List.map_append, hF, hH, hC, hT, hQ, List.append_assoc]

/-- **sizesMatch** for Design L, given that the runs supply enough 4-groups -/
theorem designL_sizesMatch (n : ℕ) (hn : 4096 ≤ n) (hq : qNeed n ≤ (allq n).length) :
    ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand) := by
  have hI := BinaryDemand.designL_ineqs_D hn
  have hcm : cD n ≤ mD n := hI.1
  have hfa : FD n ≤ aD n := hI.2.1
  have hD : ((colKeys n).flatMap (designL n).demand).Perm
      (List.replicate (FD n) 5 ++ List.replicate (HD n) 6 ++
        List.replicate (mD n - FD n) 3 ++ List.replicate (qNeed n) 4) :=
    BinaryDemand.designL_demand_perm n
  rw [groups_lengths n hq]
  refine List.Perm.trans (List.Perm.of_eq ?_) hD.symm
  have h3 : cD n + (aD n - FD n) = mD n - FD n := by unfold aD at *; omega
  rw [List.append_assoc (List.replicate (FD n) 5 ++ List.replicate (HD n) 6)
    (List.replicate (cD n) 3), ← List.replicate_add, h3]

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_sizesMatch

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-! ## 11. chain from the quad slack (LEAN)

The step-2 block quads (defect 8) number `K₈`; at most `|allq| - qNeed` quads are not taken into the
groups, so if `4·(|allq| - qNeed) ≤ L₁` then `BinaryDemand.designL_K'` gives the chain. -/

theorem count8_runQuads : ∀ rs : List (ℕ × ℕ × ℕ),
    ((rs.filter (fun r => r.2.2 == 2)).map (fun r => runCount r / 4)).sum ≤
      ((rs.flatMap runQuads).map (fun g => (gDefect g).natAbs)).count 8
  | [] => by simp
  | r :: rs => by
      have ih := count8_runQuads rs
      rw [List.flatMap_cons, List.map_append, List.count_append]
      by_cases h2 : r.2.2 = 2
      · have hall : ((runQuads r).map (fun g => (gDefect g).natAbs)).count 8 = runCount r / 4 := by
          rw [List.count_eq_length.mpr]
          · simp [runQuads]
          · intro b hb
            simp only [runQuads, List.map_map, List.mem_map, List.mem_range, Function.comp] at hb
            obtain ⟨t, -, rfl⟩ := hb
            rw [quad_defect, h2]; simp
        rw [List.filter_cons_of_pos (by simpa using h2), List.map_cons, List.sum_cons, hall]
        omega
      · rw [List.filter_cons_of_neg (by simpa using h2)]
        omega

theorem count_take_ge (l : List ℕ) (k a : ℕ) : l.count a ≤ (l.take k).count a + (l.length - k) := by
  have h := List.take_append_drop k l
  have h2 : l.count a = (l.take k).count a + (l.drop k).count a := by
    rw [← List.count_append, h]
  have h3 := List.count_le_length (a := a) (l := l.drop k)
  rw [List.length_drop] at h3
  omega

theorem K8_le_count (n : ℕ) :
    BinaryDemand.K8 n ≤ (((allq n).map (fun g => (gDefect g).natAbs))).count 8 := by
  have h := count8_runQuads (runs n)
  have hK : BinaryDemand.K8 n = (((runs n).filter (fun r => r.2.2 == 2)).map (fun r => runCount r / 4)).sum := rfl
  rw [hK]
  refine h.trans ?_
  unfold allq quads
  simp only [List.map_append, List.count_append]
  omega

theorem designL_chain_of_slack (n : ℕ) (hn : 4096 ≤ n)
    (hs : 4 * ((allq n).length - qNeed n) ≤ colLen n 1) : LevelChain (4 * 1 + 4) (levelsL n) := by
  set s := (allq n).length - qNeed n
  have hK := BinaryDemand.designL_K' hn hs
  have h8 : BinaryDemand.K8 n - s ≤ (dSizes n (designL n)).count 8 := by
    have h1 := K8_le_count n
    have h2 := count_take_ge ((allq n).map (fun g => (gDefect g).natAbs)) (qNeed n) 8
    rw [List.length_map] at h2
    have h3 : (((allq n).map (fun g => (gDefect g).natAbs)).take (qNeed n)).count 8 ≤
        (dSizes n (designL n)).count 8 := by
      rw [← List.map_take]
      unfold dSizes designL designL0
      simp only [List.map_append, List.count_append]
      omega
    omega
  have hc : 256 ≤ cD n := by unfold cD; omega
  have hcc : BinaryDemand.cD n = cD n := rfl
  rw [hcc] at hK
  simp only [levelsL, LevelChain]
  refine ⟨by norm_num, le_refl _, by norm_num, by omega, by omega, by omega, trivial⟩

/-- **The obligations still open for Design L** (OPEN: quadSupply, slack, cover; paper proofs in B's PROOF.md on
`exp/binary-design`; TESTED at 3226 values of `n`, see `exp/binary-referee`). -/
structure DesignLOpen (n : ℕ) : Prop where
  /-- the runs supply enough 4-groups (PROOF.md Lemma 3; implies sizesMatch, `designL_sizesMatch`) -/
  quadSupply : qNeed n ≤ (allq n).length
  /-- the leftover 4-groups fit in column 1 (implies the chain, `designL_chain_of_slack`) -/
  slack : 4 * ((allq n).length - qNeed n) ≤ colLen n 1
  /-- exact cover (PROOF.md Lemma 2; `Cover.cover_of_surj_partition` reduces it to surjectivity) -/
  cover : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)

theorem designL_partitionOK (n : ℕ) (hn : 4096 ≤ n) (h : DesignLOpen n) :
    PartitionOK n (toPart (designL n)) 1 (levelsL n) where
  len := ⟨fun k hk => by
      have := designL_len_cols n hn k hk
      convert this using 2 <;> rfl, designL_len1 n hn (designL_sizesMatch n hn h.quadSupply) h.cover⟩
  sizesMatch := (designL_sizesMatch n hn h.quadSupply)
  ghost := fun _ => designL_ghost n hn
  zero := designL_zero n hn
  cover := h.cover
  bank1 := (designL_bank n hn).1
  bank2 := Or.inl (designL_bank n hn).2.1
  bank4 := (designL_bank n hn).2.2
  lvDistinct := designL_lvDistinct n _ _ _ hn
  bankLv := designL_bankLv n hn
  chain := designL_chain_of_slack n hn h.slack
  maxBound := designL_maxBound n hn (designL_len1 n hn (designL_sizesMatch n hn h.quadSupply) h.cover) (designL_sizesMatch n hn h.quadSupply) h.cover
  parity := designL_parity n hn

/-- **Design L, end to end**: if the three open obligations hold for every `n ≥ 4096`, then every
`n ≥ 4096` has a solution. O1 is discharged by `Cover.O1_baseEnum_proof`; len1 and maxBound follow from
sizesMatch and cover (`designL_len1`, `designL_maxBound`). -/
theorem binary_of_designLOpen (h : ∀ n, 4096 ≤ n → DesignLOpen n) : BinaryTheorem :=
  binary_of_partition Cover.O1_baseEnum_proof fun n hn =>
    ⟨toPart (designL n), 1, levelsL n, designL_partitionOK n hn (h n hn)⟩

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_partitionOK
#print axioms PowerProducts.DesignL.binary_of_designLOpen
#print axioms PowerProducts.DesignL.designL_chain_of_slack

-- TESTED: slack values (|allq| - qNeed, colLen 1) on sample n
#eval [4096, 4097, 4098, 4099, 5000, 6001, 7002, 8003].map fun n =>
  (n, (PowerProducts.DesignL.allq n).length, PowerProducts.DesignL.qNeed n, PowerProducts.BinaryObligations.colLen n 1)
