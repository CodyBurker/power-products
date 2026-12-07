
/-! # Part 9: Design L, end to end (conditional on the fields still open)

`binary_of_designLOpen` proves `BinaryTheorem` (every `n ≥ 4096` has a solution) from the
`PartitionOK` fields of `designL n` that are not yet proven, collected in `DesignLOpen`.
Everything else (O1, zero, len for columns `k ≥ 3`, ghost, bank1/2/4, lvDistinct, bankLv,
parity) is discharged here by theorems above. -/

namespace PowerProducts.DesignL

open PowerProducts PowerProducts.BinaryObligations

/-- `DPartition` (local copy in `DesignL.lean`) as the interface's `Partition` -/
def toPart (P : DPartition) : Partition := ⟨P.groups, P.demand, P.junk, P.j, P.e⟩

/-- the coin levels of Design L: eights, sixteens, then the `c - 1` C-triples of size `4c` -/
def levelsL (n : ℕ) : List (ℕ × ℕ) :=
  [((dSizes n (designL n)).count 8, 8), ((dSizes n (designL n)).count 16, 16),
    (cD n - 1, 4 * cD n)]

/-- **The obligations still open for Design L** (OPEN; paper proofs in B's PROOF.md on
`exp/binary-design`; TESTED at 3226 values of `n`, see `exp/binary-referee`). -/
structure DesignLOpen (n : ℕ) : Prop where
  /-- column 1 is filled exactly by the junk (PROOF.md Lemma 3 / §6) -/
  len1 : start1 n + (designL n).junk.length = colLen n 1
  /-- group lengths = column demands (PROOF.md §4; needs `qNeed n ≤ (allq n).length`) -/
  sizesMatch : ((designL n).groups.map List.length).Perm ((colKeys n).flatMap (designL n).demand)
  /-- exact cover (PROOF.md Lemma 2; `Cover.cover_of_surj_partition` reduces it to surjectivity) -/
  cover : (partExps n (toPart (designL n))).Perm (expList n (designL n).j)
  /-- the level chain (PROOF.md (K′): `4c ≤ 8 + 8·count 8 + 16·count 16`) -/
  chain : LevelChain (4 * 1 + 4) (levelsL n)
  /-- the crude size bound (PROOF.md (T)) -/
  maxBound : ∀ d ∈ dSizes n (designL n), d ≤ 4 * 1 + 4 + levelTotal (levelsL n)

theorem designL_partitionOK (n : ℕ) (hn : 4096 ≤ n) (h : DesignLOpen n) :
    PartitionOK n (toPart (designL n)) 1 (levelsL n) where
  len := ⟨fun k hk => by
      have := designL_len_cols n hn k hk
      convert this using 2 <;> rfl, h.len1⟩
  sizesMatch := h.sizesMatch
  ghost := fun _ => designL_ghost n hn
  zero := designL_zero n hn
  cover := h.cover
  bank1 := (designL_bank n hn).1
  bank2 := Or.inl (designL_bank n hn).2.1
  bank4 := (designL_bank n hn).2.2
  lvDistinct := designL_lvDistinct n _ _ _ hn
  bankLv := designL_bankLv n hn
  chain := h.chain
  maxBound := h.maxBound
  parity := designL_parity n hn

/-- **Design L, end to end**: if the five open fields hold for every `n ≥ 4096`, then every
`n ≥ 4096` has a solution. O1 is discharged by `Cover.O1_baseEnum_proof`. -/
theorem binary_of_designLOpen (h : ∀ n, 4096 ≤ n → DesignLOpen n) : BinaryTheorem :=
  binary_of_partition Cover.O1_baseEnum_proof fun n hn =>
    ⟨toPart (designL n), 1, levelsL n, designL_partitionOK n hn (h n hn)⟩

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.designL_partitionOK
#print axioms PowerProducts.DesignL.binary_of_designLOpen
