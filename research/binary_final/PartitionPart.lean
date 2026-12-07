
/-! # Part 8: the construction-independent top-level obligation (multiset form)

A *partition* is a list of signed groups (no column assignment) plus, for each column, the list
of group sizes it needs (`demand`). If the multiset of group lengths equals the multiset of
demanded sizes, groups can be assigned to columns (`assign_groups`), so `PartitionOK` implies a
`LayoutOK` layout. All absorber conditions are permutation-invariant. -/

namespace PowerProducts.BinaryObligations

open PowerProducts PowerProducts.Absorber1D

/-- A zero-sum partition of the exponents, with the column demands. -/
structure Partition where
  /-- the signed groups (each to be zero-sum) -/
  groups : List SignedGroup
  /-- the group sizes column `k` needs, in position order -/
  demand : ℕ → List ℕ
  /-- column-1 exponents in position order from `start1 n` -/
  junk : List ℕ
  /-- square gadget data (used only when `n % 4 = 1`), as in `Layout` -/
  j : ℕ
  e : ℕ

/-- the ghost/junk part of a partition as a layout with no column groups -/
def Partition.frame (P : Partition) : Layout := ⟨fun _ => [], P.junk, P.j, P.e⟩

def partExps (n : ℕ) (P : Partition) : List ℕ :=
  (P.groups.flatMap id).map Prod.fst ++ P.junk ++
    (if n % 4 = 1 then [P.e, 2 * P.e] else [])

def partSizes (n : ℕ) (P : Partition) : List ℕ :=
  P.groups.map (fun g => (gDefect g).natAbs) ++ junkSizes (start1 n) P.junk

/-- **Top-level obligation** (construction-independent): a signed zero-sum partition of the
exponent set whose size multiset matches the column lengths, with the absorber's numeric
conditions on the defects. -/
structure PartitionOK (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)) : Prop where
  /-- (counting) the demands fill each column; the junk fills column 1 -/
  len : (∀ k ∈ colKeys n, colStart n P.frame k + (P.demand k).sum = colLen n k) ∧
    start1 n + P.junk.length = colLen n 1
  /-- (counting) group sizes = demanded sizes, as multisets -/
  sizesMatch : (P.groups.map List.length).Perm ((colKeys n).flatMap P.demand)
  /-- (arithmetic) square gadget conditions, as in `LayoutOK.ghost` -/
  ghost : n % 4 = 1 → P.j ∈ colKeys n ∧ 2 * n < 4 * (P.j * P.j) ∧ P.j * P.j ≤ 2 * n
  /-- (identities) every group is zero-sum -/
  zero : ∀ g ∈ P.groups, ZeroSum g
  /-- (exact cover) the exponents used are exactly `expList n P.j` -/
  cover : (partExps n P).Perm (expList n P.j)
  bank1 : 1 ∈ partSizes n P
  bank2 : 2 ∈ partSizes n P ∨ 3 ≤ (partSizes n P).count 1
  bank4 : m ≤ (partSizes n P).count 4
  lvDistinct : (levels.map Prod.snd).Nodup
  bankLv : ∀ q ∈ levels, q.1 ≤ (partSizes n P).count q.2
  chain : LevelChain (4 * m + 4) levels
  maxBound : ∀ d ∈ partSizes n P, d ≤ 4 * m + 4 + levelTotal levels
  parity : Even (partSizes n P).sum

/-- Extract groups of prescribed lengths `d` from `G`. -/
theorem extract : ∀ (d rest : List ℕ) (G : List SignedGroup),
    (G.map List.length).Perm (d ++ rest) →
    ∃ G1 G2 : List SignedGroup, G.Perm (G1 ++ G2) ∧ G1.map List.length = d ∧
      (G2.map List.length).Perm rest
  | [], rest, G, h => ⟨[], G, by simp, rfl, by simpa using h⟩
  | a :: d, rest, G, h => by
      have ha : a ∈ G.map List.length := h.symm.subset (by simp)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
      have hp : G.Perm (g :: G.erase g) := List.perm_cons_erase hg
      have h' : ((G.erase g).map List.length).Perm (d ++ rest) := by
        have := (hp.map List.length).symm.trans h
        simpa using this
      obtain ⟨G1, G2, hG, h1, h2⟩ := extract d rest (G.erase g) h'
      exact ⟨g :: G1, G2, hp.trans (hG.cons g), by simp [h1], h2⟩

/-- Assign groups to columns so that column `k` receives groups of lengths `dem k`. -/
theorem assign_groups : ∀ (K : List ℕ) (dem : ℕ → List ℕ) (G : List SignedGroup), K.Nodup →
    (G.map List.length).Perm (K.flatMap dem) →
    ∃ A : ℕ → List SignedGroup, (∀ k ∈ K, (A k).map List.length = dem k) ∧
      (K.flatMap A).Perm G
  | [], dem, G, _, h => ⟨fun _ => [], by simp, by
      simp at h; simp [h]⟩
  | k :: K, dem, G, hK, h => by
      rw [List.flatMap_cons] at h
      obtain ⟨G1, G2, hG, h1, h2⟩ := extract (dem k) (K.flatMap dem) G h
      obtain ⟨A, hA, hAp⟩ := assign_groups K dem G2 (List.nodup_cons.1 hK).2 h2
      have hk : k ∉ K := (List.nodup_cons.1 hK).1
      refine ⟨fun x => if x = k then G1 else A x, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [h1]
        · have : x ≠ k := fun h => hk (h ▸ hx)
          simp [this, hA x hx]
      · rw [List.flatMap_cons]
        simp only [ite_true]
        have : K.flatMap (fun x => if x = k then G1 else A x) = K.flatMap A :=
          flatMap_congr_mem K _ _ (fun x hx => by
            have : x ≠ k := fun h => hk (h ▸ hx)
            simp [this])
        rw [this]
        exact (hAp.append_left G1).trans hG.symm

theorem flatMap_map_eq {α β γ : Type*} (K : List α) (A : α → List β) (f : β → γ) :
    K.flatMap (fun k => (A k).map f) = (K.flatMap A).map f := by
  induction K with
  | nil => simp
  | cons k K ih => simp [ih]

/-- **PartitionOK ⇒ LayoutOK.** -/
theorem layout_of_partition (n : ℕ) (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ))
    (h : PartitionOK n P m levels) : ∃ L : Layout, LayoutOK n L m levels := by
  obtain ⟨A, hA, hAp⟩ := assign_groups (colKeys n) P.demand P.groups (colKeys_nodup n)
    h.sizesMatch.symm.symm
  let L : Layout := ⟨A, P.junk, P.j, P.e⟩
  have hstart : ∀ k, colStart n L k = colStart n P.frame k := fun k => rfl
  have hsz : (layoutSizes n L).Perm (partSizes n P) := by
    unfold layoutSizes partSizes
    refine List.Perm.append_right _ ?_
    rw [flatMap_map_eq]
    exact hAp.map _
  have hex : (layoutExps n L).Perm (partExps n P) := by
    unfold layoutExps partExps
    refine List.Perm.append_right _ (List.Perm.append_right _ ?_)
    have : (colKeys n).flatMap (fun k => (L.groups k).flatMap id) =
        ((colKeys n).flatMap A).flatMap id := by rw [List.flatMap_assoc]
    rw [flatMap_map_eq (colKeys n) (fun k => (L.groups k).flatMap id) Prod.fst, this]
    exact (hAp.flatMap_right id).map _
  have hmem : ∀ k ∈ colKeys n, ∀ g ∈ A k, g ∈ P.groups := fun k hk g hg =>
    hAp.subset (List.mem_flatMap.2 ⟨k, hk, hg⟩)
  refine ⟨L, ⟨?_, h.len.2⟩, h.ghost, ?_, hex.trans h.cover, hsz.symm.subset h.bank1,
    h.bank2.imp (fun h' => hsz.symm.subset h') (fun h' => by rw [hsz.count_eq]; exact h'), ?_, h.lvDistinct, ?_, h.chain, ?_, ?_⟩
  · intro k hk
    rw [hstart, ← h.len.1 k hk, ← hA k hk]; try rfl
  · exact fun k hk g hg => h.zero g (hmem k hk g hg)
  · rw [hsz.count_eq]; exact h.bank4
  · intro q hq; rw [hsz.count_eq]; exact h.bankLv q hq
  · exact fun d hd => h.maxBound d (hsz.subset hd)
  · rw [hsz.sum_eq]; exact h.parity

/-- **Final conditional theorem (multiset form).** -/
theorem binary_of_partition (h1 : O1_baseEnum)
    (hP : ∀ n, n0 ≤ n → ∃ (P : Partition) (m : ℕ) (levels : List (ℕ × ℕ)),
      PartitionOK n P m levels) :
    BinaryTheorem := by
  apply binaryTheorem_of composition h1
  intro n hn
  obtain ⟨P, m, levels, h⟩ := hP n hn
  obtain ⟨L, hL⟩ := layout_of_partition n P m levels h
  exact ⟨L, m, levels, hL⟩

end PowerProducts.BinaryObligations

#print axioms PowerProducts.BinaryObligations.binary_of_partition
