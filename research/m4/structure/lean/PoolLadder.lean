import PowerProducts.M3Interfaces
import FloatLadder

/-!
# Pool-form ladder lemma (W0/W1 helper H3, `research/m4/w0/absorber/notes.md` §6)

Input: a pool `P` of pair starts (pair `a` = cells `a, a + 1`), pairwise `a + 2 ≤ b`, even count,
cells in `[lo, hi]`; a hole-free seed stretch `p0, p0 + 2, …, p0 + 42` in `P` above `c`; upper
starts `U ⊆ P` in `[c + 2, c + H]`; lower starts of `P` dense below `c` (every `(X − δ, X]`,
`Xlo ≤ X ≤ c`).  Output: `Lad` and `R1`, all squares `(y, y + 1, u, u + 1)` (so `p = 1`), cutting
exactly the cells of `P`; `R1` hulls ordered and disjoint; `|Lad| = 11 + |U| + npad`;
`1 :: Q(Lad)` complete; `ΣQ + 1 ≥ flg δ Tcap |U| 167 ≥ hi − lo`.
-/

namespace PowerProducts
namespace PL
open M3I FL

/-- The square of two pair starts `y < u`. -/
def mkSq (yu : ℕ × ℕ) : Quad := (yu.1, yu.1 + 1, yu.2, yu.2 + 1)

/-- Cells of a list of pair starts. -/
def cells (l : List ℕ) : List ℕ := l.flatMap (fun a => [a, a + 1])

/-- Pair starts used by a list of squares (as start pairs). -/
def ends (l : List (ℕ × ℕ)) : List ℕ := l.flatMap (fun p => [p.1, p.2])

theorem ends_append (l m : List (ℕ × ℕ)) : ends (l ++ m) = ends l ++ ends m := by
  simp [ends, List.flatMap_append]

theorem flatMap_mkSq : ∀ l : List (ℕ × ℕ), (l.map mkSq).flatMap sqList = cells (ends l)
  | [] => rfl
  | p :: l => by
    have ih := flatMap_mkSq l
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [mkSq, sqList, cells, ends, List.flatMap_cons]

theorem mkSq_good {yu : ℕ × ℕ} (h : yu.1 + 2 ≤ yu.2) :
    SqN (mkSq yu) ∧ (mkSq yu).2.1 = (mkSq yu).1 + 1 ∧ sqQ (mkSq yu) = yu.2 - yu.1 := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩ <;> simp [mkSq, IsSq] <;> omega

/-- Consecutive re-matching. -/
def chunk2 : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: chunk2 l
  | _ => []

theorem ends_chunk2 : ∀ l : List ℕ, l.length % 2 = 0 → ends (chunk2 l) = l
  | [], _ => rfl
  | [a], h => by simp at h
  | a :: b :: l, h => by
    have ih := ends_chunk2 l (by simp at h; omega)
    simp only [chunk2, ends, List.flatMap_cons] at ih ⊢
    rw [ih]; rfl

theorem length_chunk2 : ∀ l : List ℕ, (chunk2 l).length = l.length / 2
  | [] => rfl
  | [a] => by simp [chunk2]
  | a :: b :: l => by
    simp only [chunk2, List.length_cons, length_chunk2 l]; omega

theorem mem_chunk2 : ∀ (l : List ℕ) (p : ℕ × ℕ), p ∈ chunk2 l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [chunk2] at h
  | [a], _, h => by simp [chunk2] at h
  | a :: b :: l, p, h => by
    simp only [chunk2, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_chunk2 l p h; simp [this]

theorem chunk2_sorted : ∀ l : List ℕ, l.Pairwise (fun a b => a + 2 ≤ b) →
    (∀ p ∈ chunk2 l, p.1 + 2 ≤ p.2) ∧ (chunk2 l).Pairwise (fun p q => p.2 + 2 ≤ q.1)
  | [], _ => by simp [chunk2]
  | [a], _ => by simp [chunk2]
  | a :: b :: l, h => by
    simp only [List.pairwise_cons, List.mem_cons] at h
    obtain ⟨ha, hb, hl⟩ := h
    have ih := chunk2_sorted l hl
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [chunk2, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ha b (Or.inl rfl)
      · exact ih.1 p hp
    · simp only [chunk2, List.pairwise_cons]
      exact ⟨fun q hq => hb _ (mem_chunk2 l q hq).1, ih.2⟩

/-- Prepending elements `≤ K` to a complete list of sum `≥ K − 1` keeps it complete. -/
theorem complete_prepend (K : ℕ) : ∀ (xs l : List ℕ), (∀ x ∈ xs, x ≤ K) → K ≤ l.sum + 1 →
    Complete l → Complete (xs ++ l)
  | [], l, _, _, hl => hl
  | x :: xs, l, hx, hK, hl => by
    have ih := complete_prepend K xs l (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hK hl
    refine ⟨?_, ih⟩
    have := hx x List.mem_cons_self
    show x ≤ (xs ++ l).sum + 1
    rw [List.sum_append]
    omega

theorem zip_sub : ∀ (ys U : List ℕ),
    (List.zip ys U).map (fun p => p.2 - p.1) = List.zipWith (fun u y => u - y) U ys
  | [], U => by simp
  | y :: ys, [] => by simp
  | y :: ys, u :: U => by simp [zip_sub ys U]

theorem ends_zip : ∀ (ys U : List ℕ), ys.length = U.length → (ends (List.zip ys U)).Perm (ys ++ U)
  | [], [], _ => by simp [ends]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, u :: U, h => by
    have ih := ends_zip ys U (by simpa using h)
    simp only [List.zip_cons_cons, ends, List.flatMap_cons] at ih ⊢
    simp only [List.cons_append, List.nil_append]
    exact List.Perm.cons y ((ih.cons u).trans List.perm_middle.symm)

/-! ## Nest seed (m = 9): 22 consecutive starts `p0 + 2i`, 11 squares, `Q` sum 166 -/

/-- Index pairs: blocks `(0,1)`, `(2,3)`; nested rungs `(12 − r, 13 + r)`, `r < 9`. -/
def seedIdx : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (12, 13), (11, 14), (10, 15), (9, 16), (8, 17), (7, 18), (6, 19), (5, 20),
    (4, 21)]

def seedPairs (p0 : ℕ) : List (ℕ × ℕ) := seedIdx.map (fun ij => (p0 + 2 * ij.1, p0 + 2 * ij.2))

def seedStarts (p0 : ℕ) : List ℕ := (List.range 22).map (fun i => p0 + 2 * i)

/-- ZSpec's `1` followed by the seed coefficients, largest first. -/
def seedAcc : List ℕ := [34, 30, 26, 22, 18, 14, 10, 6, 2, 2, 2, 1]

theorem seedAcc_complete : Complete seedAcc := by simp [seedAcc, Complete]

theorem seedAcc_sum : seedAcc.sum = 167 := by simp [seedAcc]

theorem seedIdx_lt : ∀ ij ∈ seedIdx, ij.1 + 1 ≤ ij.2 := by decide

theorem seed_ends (p0 : ℕ) : (ends (seedPairs p0)).Perm (seedStarts p0) := by
  have h : ends (seedPairs p0) = (ends seedIdx).map (fun i => p0 + 2 * i) := by
    simp [ends, seedPairs, seedIdx]
  rw [h, seedStarts]
  exact List.Perm.map _ (by decide +kernel)

theorem seed_Q (p0 : ℕ) : (seedPairs p0).map (fun p => p.2 - p.1) =
    [2, 2, 2, 6, 10, 14, 18, 22, 26, 30, 34] := by
  simp [seedPairs, seedIdx, Nat.add_sub_add_left]

theorem seed_pairs_ok (p0 : ℕ) : ∀ p ∈ seedPairs p0, p.1 + 2 ≤ p.2 := by
  intro p hp
  simp only [seedPairs, List.mem_map] at hp
  obtain ⟨ij, hij, rfl⟩ := hp
  have := seedIdx_lt ij hij
  simp only
  omega

/-! ## The pool lemma -/

theorem length_ends : ∀ l : List (ℕ × ℕ), (ends l).length = 2 * l.length
  | [] => rfl
  | p :: l => by
    have := length_ends l
    simp only [ends, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

/-- **Pool lemma, abstract seed.** `SP`: seed squares (as start pairs) with complete coefficient
list `acc ~ 1 :: Q(SP)`; then one floating-ladder stage on `U` and the dense lower starts, then
`npad` re-matched padding squares; `R1` = consecutive re-matching of the rest. -/
theorem pool_ladder_gen (P U : List ℕ) (SP : List (ℕ × ℕ)) (acc : List ℕ)
    (lo hi c δ Xlo Tcap H npad : ℕ)
    (hP : P.Pairwise (fun a b => a + 2 ≤ b)) (hPev : P.length % 2 = 0)
    (hPc : ∀ a ∈ P, lo ≤ a ∧ a + 1 ≤ hi)
    (hSPok : ∀ p ∈ SP, p.1 + 2 ≤ p.2) (hSPnd : (ends SP).Nodup)
    (hSPP : ∀ a ∈ ends SP, a ∈ P ∧ c < a)
    (hacc : acc.Perm (1 :: SP.map (fun p => p.2 - p.1))) (hacC : Complete acc)
    (hUP : ∀ u ∈ U, u ∈ P) (hUd : U.Pairwise (· > ·))
    (hUr : ∀ u ∈ U, c + 2 ≤ u ∧ u ≤ c + H) (hUs : ∀ u ∈ U, u ∉ ends SP)
    (hD : ∀ X, Xlo ≤ X → X ≤ c → ∃ y, y ∈ P ∧ y ≤ X ∧ X < y + δ)
    (hδ : 1 ≤ δ) (hT : 2 ≤ Tcap) (hH2 : 2 ≤ H) (hH : H + δ ≤ acc.sum + 2)
    (hroom : Xlo + U.length * (δ + 1) + Tcap ≤ c + δ + 3)
    (hnum : hi ≤ flg δ Tcap U.length acc.sum + lo)
    (hcnt : 2 * SP.length + 2 * U.length + 2 * npad ≤ P.length) :
    ∃ Lad R1 : List Quad,
      ((Lad ++ R1).flatMap sqList).Perm (cells P) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      Lad.length = SP.length + U.length + npad ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      flg δ Tcap U.length acc.sum ≤ (Lad.map sqQ).sum + 1 := by
  have hroom' : Xlo + U.length * (δ + 1) + 1 ≤ c + 2 + δ := by
    generalize U.length * (δ + 1) = M at hroom ⊢; omega
  obtain ⟨ys, hyl, hyP, hyd, hyprev, hC, hS⟩ :=
    fl_stage (fun y => y ∈ P) δ Xlo c Tcap hδ hT hD U acc (c + 2) (c + H) hUd
      (fun u hu => hUr u hu) hacC (by omega) (by omega) le_rfl hroom hroom'
  have hPnd : P.Nodup := hP.imp (by intro a b h; omega)
  have hUnd : U.Nodup := hUd.imp (by intro a b h; omega)
  have hynd : ys.Nodup := hyd.imp (by intro a b h; omega)
  set Ul := ends SP ++ U ++ ys with hUl
  have hUlnd : Ul.Nodup := by
    rw [hUl, List.nodup_append, List.nodup_append]
    refine ⟨⟨hSPnd, hUnd, ?_⟩, hynd, ?_⟩
    · intro a ha b hb hab
      exact hUs b hb (hab ▸ ha)
    · intro a ha b hb hab
      have hy := (hyP b hb).2.2
      rcases List.mem_append.1 ha with ha | ha
      · have := (hSPP a ha).2; omega
      · have := (hUr a ha).1; omega
  have hsub : ∀ a ∈ Ul, a ∈ P := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact (hSPP a ha).1
      · exact hUP a ha
    · exact (hyP a ha).1
  set Rm := P.filter (fun a => !decide (a ∈ Ul)) with hRm
  have hperm : (Ul ++ Rm).Perm P := by
    have hF : (P.filter (fun a => decide (a ∈ Ul))).Perm Ul := by
      rw [List.perm_ext_iff_of_nodup (hPnd.filter _) hUlnd]
      intro a
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
    exact (hF.symm.append_right Rm).trans (List.filter_append_perm _ P)
  have hRs : Rm.Pairwise (fun a b => a + 2 ≤ b) := hP.sublist List.filter_sublist
  have hRP : ∀ a ∈ Rm, a ∈ P := fun a ha => List.mem_of_mem_filter ha
  have hRl : Rm.length + 2 * SP.length + 2 * U.length = P.length := by
    have := hperm.length_eq
    simp only [List.length_append, hUl, length_ends, hyl] at this
    omega
  set pad := Rm.take (2 * npad) with hpad
  set rest := Rm.drop (2 * npad) with hrest
  have hpadl : pad.length = 2 * npad := by rw [hpad, List.length_take]; omega
  have hrestl : rest.length % 2 = 0 := by rw [hrest, List.length_drop]; omega
  have hpads := chunk2_sorted pad (hRs.sublist (List.take_sublist _ _))
  have hrests := chunk2_sorted rest (hRs.sublist (List.drop_sublist _ _))
  set rp := List.zip ys U with hrp
  have hrpok : ∀ p ∈ rp, p.1 + 2 ≤ p.2 := by
    intro p hp
    have h1 := (hyP _ (List.of_mem_zip hp).1).2.2
    have h2 := (hUr _ (List.of_mem_zip hp).2).1
    omega
  refine ⟨(SP ++ rp ++ chunk2 pad).map mkSq, (chunk2 rest).map mkSq, ?_, ?_, ?_, ?_, ?_⟩
  · -- cells
    rw [← List.map_append, flatMap_mkSq]
    unfold cells
    apply List.Perm.flatMap_right
    rw [ends_append, ends_append, ends_append, ends_chunk2 pad (by omega),
      ends_chunk2 rest hrestl, List.append_assoc (ends _ ++ ends _), List.take_append_drop]
    refine List.Perm.trans ?_ hperm
    rw [hUl]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc]
    exact ((ends_zip ys U hyl).trans List.perm_append_comm).append_right Rm
  · intro q hq
    simp only [← List.map_append, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have : p.1 + 2 ≤ p.2 := by
      simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact hSPok p hp
      · exact hrpok p hp
      · exact hpads.1 p hp
      · exact hrests.1 p hp
    exact ⟨(mkSq_good this).1, (mkSq_good this).2.1⟩
  · rw [List.pairwise_map]
    exact hrests.2.imp (by intro p q h; simp only [mkSq]; omega)
  · simp [hrp, hyl, length_chunk2, hpadl]; omega
  · -- coefficients
    have hQ : ((SP ++ rp ++ chunk2 pad).map mkSq).map sqQ =
        SP.map (fun p => p.2 - p.1) ++ rp.map (fun p => p.2 - p.1) ++
          (chunk2 pad).map (fun p => p.2 - p.1) := by
      rw [List.map_map, List.map_append, List.map_append]
      rfl
    have hRQ : (rungQ U ys).Perm (rp.map (fun p => p.2 - p.1)) := by
      rw [hrp, zip_sub, rungQ]; exact List.reverse_perm _
    have hpadQ : ∀ x ∈ (chunk2 pad).map (fun p => p.2 - p.1), x ≤ hi - 1 - lo := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hm := mem_chunk2 pad p hp
      have h1 := hPc _ (hRP _ (List.mem_of_mem_take hm.1))
      have h2 := hPc _ (hRP _ (List.mem_of_mem_take hm.2))
      omega
    have hC' := complete_prepend (hi - 1 - lo) _ _ hpadQ (by omega) hC
    have hperm2 : ((chunk2 pad).map (fun p => p.2 - p.1) ++ (rungQ U ys ++ acc)).Perm
        (1 :: ((SP ++ rp ++ chunk2 pad).map mkSq).map sqQ) := by
      rw [hQ]
      refine ((hRQ.append hacc).append_left _).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    refine ⟨⟨_, hperm2, hC'⟩, ?_⟩
    have hs := hperm2.sum_eq
    simp only [List.sum_append, List.sum_cons] at hs
    rw [List.sum_append] at hS
    omega

/-- **Pool lemma with the m = 9 nest seed** (22 starts `p0 + 2i`, 11 squares, `acc` sum 167). -/
theorem pool_ladder (P U : List ℕ) (lo hi c δ Xlo Tcap H p0 npad : ℕ)
    (hP : P.Pairwise (fun a b => a + 2 ≤ b)) (hPev : P.length % 2 = 0)
    (hPc : ∀ a ∈ P, lo ≤ a ∧ a + 1 ≤ hi)
    (hseed : ∀ i < 22, p0 + 2 * i ∈ P) (hcp : c < p0)
    (hUP : ∀ u ∈ U, u ∈ P) (hUd : U.Pairwise (· > ·))
    (hUr : ∀ u ∈ U, c + 2 ≤ u ∧ u ≤ c + H) (hUs : ∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i)
    (hD : ∀ X, Xlo ≤ X → X ≤ c → ∃ y, y ∈ P ∧ y ≤ X ∧ X < y + δ)
    (hδ : 1 ≤ δ) (hT : 2 ≤ Tcap) (hH2 : 2 ≤ H) (hH : H + δ ≤ 169)
    (hroom : Xlo + U.length * (δ + 1) + Tcap ≤ c + δ + 3)
    (hnum : hi ≤ flg δ Tcap U.length 167 + lo)
    (hcnt : 22 + 2 * U.length + 2 * npad ≤ P.length) :
    ∃ Lad R1 : List Quad,
      ((Lad ++ R1).flatMap sqList).Perm (cells P) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      Lad.length = 11 + U.length + npad ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      flg δ Tcap U.length 167 ≤ (Lad.map sqQ).sum + 1 := by
  have hmS : ∀ x, x ∈ seedStarts p0 ↔ ∃ i < 22, p0 + 2 * i = x := by
    intro x; simp [seedStarts]
  have hsnd : (seedStarts p0).Nodup :=
    List.Nodup.map (fun a b h => by simp at h; omega) List.nodup_range
  have hE := seed_ends p0
  have hlen : (seedPairs p0).length = 11 := by simp [seedPairs, seedIdx]
  have hacc : seedAcc.Perm (1 :: (seedPairs p0).map (fun p => p.2 - p.1)) := by
    rw [seed_Q]; decide
  have h := pool_ladder_gen P U (seedPairs p0) seedAcc lo hi c δ Xlo Tcap H npad hP hPev hPc
    (seed_pairs_ok p0) (hE.nodup_iff.2 hsnd)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := (hmS a).1 (hE.mem_iff.1 ha)
      exact ⟨hseed i hi, by omega⟩)
    hacc seedAcc_complete hUP hUd hUr
    (fun u hu hm => by
      obtain ⟨i, hi, he⟩ := (hmS u).1 (hE.mem_iff.1 hm)
      exact hUs u hu i hi he.symm)
    hD hδ hT hH2 (by rw [seedAcc_sum]; omega) hroom (by rw [seedAcc_sum]; exact hnum)
    (by rw [hlen]; omega)
  rw [hlen, seedAcc_sum] at h
  exact h

/-! ## General nest seed: `2m + 4` consecutive starts, `m + 2` squares, `acc` sum `2m² + 5` -/

/-- Index pairs: blocks `(0,1)`, `(2,3)`; nested rungs `(m + 3 − r, m + 4 + r)`, `r < m`. -/
def nestIdx (m : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (2, 3)] ++ (List.range m).map (fun r => (m + 3 - r, m + 4 + r))

/-- Rung coefficients `4r + 2` (largest first), then the two blocks and ZSpec's `1`. -/
def nestAcc (m : ℕ) : List ℕ := (List.range m).reverse.map (fun r => 4 * r + 2) ++ [2, 2, 1]

theorem nestAcc_succ (m : ℕ) : nestAcc (m + 1) = (4 * m + 2) :: nestAcc m := by
  simp [nestAcc, List.range_succ]

theorem nestAcc_sum : ∀ m, (nestAcc m).sum = 2 * m ^ 2 + 5
  | 0 => rfl
  | m + 1 => by rw [nestAcc_succ, List.sum_cons, nestAcc_sum m]; ring

theorem nestAcc_complete : ∀ m, Complete (nestAcc m)
  | 0 => by simp [nestAcc, Complete]
  | m + 1 => by
    rw [nestAcc_succ]
    refine ⟨?_, nestAcc_complete m⟩
    rw [nestAcc_sum]
    nlinarith

theorem nestIdx_lt (m : ℕ) : ∀ ij ∈ nestIdx m, ij.1 + 1 ≤ ij.2 := by
  intro ij h
  simp only [nestIdx, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl) | ⟨r, hr, rfl⟩ <;> simp <;> omega

def nestPairs (p0 m : ℕ) : List (ℕ × ℕ) :=
  (nestIdx m).map (fun ij => (p0 + 2 * ij.1, p0 + 2 * ij.2))

theorem ends_map2 (g : ℕ → ℕ) : ∀ l : List (ℕ × ℕ),
    ends (l.map (fun ij => (g ij.1, g ij.2))) = (ends l).map g
  | [] => rfl
  | p :: l => by
    have := ends_map2 g l
    simp only [ends, List.map_cons, List.flatMap_cons] at this ⊢
    rw [this]; rfl

/-- **Pool lemma with the nest seed of size `m`** (`2m + 4` starts `p0 + 2i`, `m + 2` squares,
`acc` sum `2m² + 5`); the two finite facts `hE`, `hA` are closed by `decide` for each `m`. -/
theorem pool_ladder_nest (m : ℕ)
    (hE : (ends (nestIdx m)).Perm (List.range (2 * m + 4)))
    (hA : (nestAcc m).Perm (1 :: (nestIdx m).map (fun ij => 2 * ij.2 - 2 * ij.1)))
    (P U : List ℕ) (lo hi c δ Xlo Tcap H p0 npad : ℕ)
    (hP : P.Pairwise (fun a b => a + 2 ≤ b)) (hPev : P.length % 2 = 0)
    (hPc : ∀ a ∈ P, lo ≤ a ∧ a + 1 ≤ hi)
    (hseed : ∀ i < 2 * m + 4, p0 + 2 * i ∈ P) (hcp : c < p0)
    (hUP : ∀ u ∈ U, u ∈ P) (hUd : U.Pairwise (· > ·))
    (hUr : ∀ u ∈ U, c + 2 ≤ u ∧ u ≤ c + H) (hUs : ∀ u ∈ U, ∀ i < 2 * m + 4, u ≠ p0 + 2 * i)
    (hD : ∀ X, Xlo ≤ X → X ≤ c → ∃ y, y ∈ P ∧ y ≤ X ∧ X < y + δ)
    (hδ : 1 ≤ δ) (hT : 2 ≤ Tcap) (hH2 : 2 ≤ H) (hH : H + δ ≤ 2 * m ^ 2 + 7)
    (hroom : Xlo + U.length * (δ + 1) + Tcap ≤ c + δ + 3)
    (hnum : hi ≤ flg δ Tcap U.length (2 * m ^ 2 + 5) + lo)
    (hcnt : 2 * (m + 2) + 2 * U.length + 2 * npad ≤ P.length) :
    ∃ Lad R1 : List Quad,
      ((Lad ++ R1).flatMap sqList).Perm (cells P) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      Lad.length = (m + 2) + U.length + npad ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      flg δ Tcap U.length (2 * m ^ 2 + 5) ≤ (Lad.map sqQ).sum + 1 := by
  have hE' : (ends (nestPairs p0 m)).Perm ((List.range (2 * m + 4)).map (fun i => p0 + 2 * i)) := by
    rw [nestPairs, ends_map2 (fun i => p0 + 2 * i)]; exact hE.map _
  have hmS : ∀ x, x ∈ (List.range (2 * m + 4)).map (fun i => p0 + 2 * i) ↔
      ∃ i < 2 * m + 4, p0 + 2 * i = x := by
    intro x; simp
  have hsnd : ((List.range (2 * m + 4)).map (fun i => p0 + 2 * i)).Nodup :=
    List.Nodup.map (fun a b h => by simp at h; omega) List.nodup_range
  have hlen : (nestPairs p0 m).length = m + 2 := by simp [nestPairs, nestIdx]
  have hQ : (nestPairs p0 m).map (fun p => p.2 - p.1) =
      (nestIdx m).map (fun ij => 2 * ij.2 - 2 * ij.1) := by
    simp only [nestPairs, List.map_map]
    apply List.map_congr_left
    intro ij _
    simp only [Function.comp]
    omega
  have hok : ∀ p ∈ nestPairs p0 m, p.1 + 2 ≤ p.2 := by
    intro p hp
    simp only [nestPairs, List.mem_map] at hp
    obtain ⟨ij, hij, rfl⟩ := hp
    have := nestIdx_lt m ij hij
    simp only
    omega
  have h := pool_ladder_gen P U (nestPairs p0 m) (nestAcc m) lo hi c δ Xlo Tcap H npad hP hPev hPc
    hok (hE'.nodup_iff.2 hsnd)
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := (hmS a).1 (hE'.mem_iff.1 ha)
      exact ⟨hseed i hi, by omega⟩)
    (by rw [hQ]; exact hA) (nestAcc_complete m) hUP hUd hUr
    (fun u hu hm => by
      obtain ⟨i, hi, he⟩ := (hmS u).1 (hE'.mem_iff.1 hm)
      exact hUs u hu i hi he.symm)
    hD hδ hT hH2 (by rw [nestAcc_sum]; omega) hroom (by rw [nestAcc_sum]; exact hnum)
    (by rw [hlen]; omega)
  rw [hlen, nestAcc_sum] at h
  exact h

/-- The `m = 11` nest (26 starts, 13 squares, `acc` sum 247): rungs up to 61 fit (`H ≤ 122`). -/
theorem nest11_E : (ends (nestIdx 11)).Perm (List.range (2 * 11 + 4)) := by decide +kernel

theorem nest11_A : (nestAcc 11).Perm (1 :: (nestIdx 11).map (fun ij => 2 * ij.2 - 2 * ij.1)) := by
  decide +kernel

theorem nest9_E : (ends (nestIdx 9)).Perm (List.range (2 * 9 + 4)) := by decide +kernel

theorem nest9_A : (nestAcc 9).Perm (1 :: (nestIdx 9).map (fun ij => 2 * ij.2 - 2 * ij.1)) := by
  decide +kernel

/-! ## Numeric part: growth of `flg` -/

theorem flg_add (δ T : ℕ) : ∀ n m S, flg δ T (m + n) S = flg δ T m (flg δ T n S)
  | 0, m, S => rfl
  | n + 1, m, S => by
    show flg δ T (m + n + 1) S = flg δ T m (flg δ T n (S + min (S + 2 - δ) T))
    rw [← flg_add δ T n m]; rfl

theorem flg_lin (δ T : ℕ) : ∀ k S, δ + T ≤ S + 2 → S + k * T ≤ flg δ T k S
  | 0, S, _ => by simp [flg]
  | k + 1, S, h => by
    have ih := flg_lin δ T k (S + min (S + 2 - δ) T) (by omega)
    show S + (k + 1) * T ≤ flg δ T k (S + min (S + 2 - δ) T)
    rw [min_eq_right (show T ≤ S + 2 - δ by omega)] at ih ⊢
    rw [Nat.add_mul]
    omega

theorem flg_dbl (δ T : ℕ) : ∀ m S, δ ≤ S + 2 → δ + min (2 ^ m * (S + 2 - δ)) T ≤ flg δ T m S + 2
  | 0, S, h => by simp [flg]; omega
  | m + 1, S, h => by
    have ih := flg_dbl δ T m (S + min (S + 2 - δ) T) (by omega)
    show δ + min (2 ^ (m + 1) * (S + 2 - δ)) T ≤ flg δ T m (S + min (S + 2 - δ) T) + 2
    have key : min (2 ^ (m + 1) * (S + 2 - δ)) T ≤
        min (2 ^ m * (S + min (S + 2 - δ) T + 2 - δ)) T := by
      rcases le_total (S + 2 - δ) T with hg | hg
      · have e : S + min (S + 2 - δ) T + 2 - δ = 2 * (S + 2 - δ) := by
          rw [min_eq_left hg]; omega
        rw [e, pow_succ]; apply le_of_eq; congr 1; ring
      · have e : T ≤ S + min (S + 2 - δ) T + 2 - δ := by rw [min_eq_right hg]; omega
        have : T ≤ 2 ^ m * (S + min (S + 2 - δ) T + 2 - δ) :=
          le_trans e (Nat.le_mul_of_pos_left _ (by positivity))
        rw [min_eq_right this]; exact min_le_right _ _
    omega

/-- With the 167-seed and `δ = 127`: `m` doubling rungs then 5 capped rungs. -/
theorem flg_big (T m : ℕ) (hT : T ≤ 42 * 2 ^ m) : 125 + 6 * T ≤ flg 127 T (5 + m) 167 := by
  rw [flg_add]
  have h1 := flg_dbl 127 T m 167 (by norm_num)
  have hT' : T ≤ 2 ^ m * (167 + 2 - 127) := by rw [Nat.mul_comm]; exact hT
  rw [min_eq_right hT'] at h1
  have h2 := flg_lin 127 T 5 (flg 127 T m 167) (by omega)
  omega

/-- **Numbers for `δ = 127`, `c = A`, `Xlo = ⌊(A+1)/2⌋ + 254`, `|U| = 5 + m`** (the 412 route,
`hi ≤ 2A + 26`, cells `≥ ⌈A/6⌉`). -/
theorem ladder_numbers (A m hi : ℕ) (hm : A ≤ 84 * 2 ^ m) (hR : 768 * m + 4600 ≤ A)
    (hhi : hi ≤ 2 * A + 26) :
    2 ≤ A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128 ∧
    (A + 1) / 2 + 254 + (5 + m) * (127 + 1) + (A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128)
      ≤ A + 127 + 3 ∧
    hi ≤ flg 127 (A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128) (5 + m) 167 + (A + 5) / 6 ∧
    311 ≤ flg 127 (A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128) (5 + m) 167 := by
  have h := flg_big (A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128) m (by omega)
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem flg_big' (S0 T m : ℕ) (h0 : 127 ≤ S0 + 2) (hT : T ≤ 2 ^ m * (S0 + 2 - 127)) :
    125 + 6 * T ≤ flg 127 T (5 + m) S0 := by
  rw [flg_add]
  have h1 := flg_dbl 127 T m S0 h0
  rw [min_eq_right hT] at h1
  have h2 := flg_lin 127 T 5 (flg 127 T m S0) (by omega)
  omega

/-- **The ladder for one `A` (412/210 routes: `c = A`, `δ = 127`, `hi ≤ 2A + 26`, cells
`≥ ⌈A/6⌉`), with the `m = 11` nest seed.**  `5 + m` uppers in `[A + 2, A + 122]`;
`|Lad| = 18 + m + npad`. -/
theorem pool_ladder_A (A m hi : ℕ) (P U : List ℕ) (p0 npad : ℕ)
    (hm : A ≤ 244 * 2 ^ m) (hR : 768 * m + 4600 ≤ A) (hhi : hi ≤ 2 * A + 26)
    (hP : P.Pairwise (fun a b => a + 2 ≤ b)) (hPev : P.length % 2 = 0)
    (hPc : ∀ a ∈ P, (A + 5) / 6 ≤ a ∧ a + 1 ≤ hi)
    (hseed : ∀ i < 26, p0 + 2 * i ∈ P) (hcp : A < p0)
    (hUl : U.length = 5 + m) (hUP : ∀ u ∈ U, u ∈ P) (hUd : U.Pairwise (· > ·))
    (hUr : ∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 122) (hUs : ∀ u ∈ U, ∀ i < 26, u ≠ p0 + 2 * i)
    (hD : ∀ X, (A + 1) / 2 + 254 ≤ X → X ≤ A → ∃ y, y ∈ P ∧ y ≤ X ∧ X < y + 127)
    (hcnt : 36 + 2 * m + 2 * npad ≤ P.length) :
    ∃ Lad R1 : List Quad,
      ((Lad ++ R1).flatMap sqList).Perm (cells P) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      Lad.length = 18 + m + npad ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧ hi ≤ (Lad.map sqQ).sum + 1 + (A + 5) / 6 := by
  set T := A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128 with hTdef
  have hfl := flg_big' 247 T m (by norm_num) (by omega)
  have h := pool_ladder_nest 11 nest11_E nest11_A P U ((A + 5) / 6) hi A 127 ((A + 1) / 2 + 254)
    T 122 p0 npad hP hPev hPc hseed hcp hUP hUd hUr hUs hD (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by rw [hUl]; omega)
    (by rw [hUl]; norm_num; omega) (by rw [hUl]; omega)
  rw [hUl] at h
  obtain ⟨Lad, R1, h1, h2, h3, h4, h5, h6⟩ := h
  norm_num at hfl h6
  exact ⟨Lad, R1, h1, h2, h3, by rw [h4]; ring, h5, by omega, by omega⟩

/-- **The ladder with the smaller `m = 9` nest seed** (22 starts = 44 cells; uppers in
`[A + 2, A + 42]`, so `5 + m ≤ 20` rungs: `A ≤ 84·2^15`).  Fits a 100-wide top run with one hole. -/
theorem pool_ladder_A9 (A m hi : ℕ) (P U : List ℕ) (p0 npad : ℕ)
    (hm : A ≤ 84 * 2 ^ m) (hR : 768 * m + 4600 ≤ A) (hhi : hi ≤ 2 * A + 26)
    (hP : P.Pairwise (fun a b => a + 2 ≤ b)) (hPev : P.length % 2 = 0)
    (hPc : ∀ a ∈ P, (A + 5) / 6 ≤ a ∧ a + 1 ≤ hi)
    (hseed : ∀ i < 22, p0 + 2 * i ∈ P) (hcp : A < p0)
    (hUl : U.length = 5 + m) (hUP : ∀ u ∈ U, u ∈ P) (hUd : U.Pairwise (· > ·))
    (hUr : ∀ u ∈ U, A + 2 ≤ u ∧ u ≤ A + 42) (hUs : ∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2 * i)
    (hD : ∀ X, (A + 1) / 2 + 254 ≤ X → X ≤ A → ∃ y, y ∈ P ∧ y ≤ X ∧ X < y + 127)
    (hcnt : 32 + 2 * m + 2 * npad ≤ P.length) :
    ∃ Lad R1 : List Quad,
      ((Lad ++ R1).flatMap sqList).Perm (cells P) ∧
      (∀ q ∈ Lad ++ R1, SqN q ∧ q.2.1 = q.1 + 1) ∧
      R1.Pairwise (fun s t => s.2.2.2 < t.1) ∧
      Lad.length = 16 + m + npad ∧
      (∃ C : List ℕ, C.Perm (1 :: Lad.map sqQ) ∧ Complete C) ∧
      310 ≤ (Lad.map sqQ).sum ∧ hi ≤ (Lad.map sqQ).sum + 1 + (A + 5) / 6 := by
  set T := A + 130 - ((A + 1) / 2 + 254) - (5 + m) * 128 with hTdef
  have hfl := flg_big' 167 T m (by norm_num) (by omega)
  have h := pool_ladder_nest 9 nest9_E nest9_A P U ((A + 5) / 6) hi A 127 ((A + 1) / 2 + 254)
    T 42 p0 npad hP hPev hPc hseed hcp hUP hUd hUr hUs hD (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by rw [hUl]; omega)
    (by rw [hUl]; norm_num; omega) (by rw [hUl]; omega)
  rw [hUl] at h
  obtain ⟨Lad, R1, h1, h2, h3, h4, h5, h6⟩ := h
  norm_num at hfl h6
  exact ⟨Lad, R1, h1, h2, h3, by rw [h4]; ring, h5, by omega, by omega⟩

theorem le_two_pow_aux : ∀ L, 14 ≤ L → 768 * L ≤ 2 ^ L
  | 0, h => by omega
  | L + 1, h => by
    rcases Nat.lt_or_ge L 14 with h' | h'
    · obtain rfl : L = 13 := by omega
      norm_num
    · have := le_two_pow_aux L h'
      rw [pow_succ]; omega

/-- A valid `m` exists for every `A ≥ 10010`, with `m + 6 ≤ log₂ A` (so `|Lad| ≤ 12 + log₂ A`
before padding). -/
theorem exists_m (A : ℕ) (hA : 10010 ≤ A) :
    ∃ m, A ≤ 244 * 2 ^ m ∧ 768 * m + 4600 ≤ A ∧ m + 6 ≤ Nat.log 2 A := by
  set L := Nat.log 2 A with hL
  have h1 : 2 ^ L ≤ A := Nat.pow_log_le_self 2 (by omega)
  have h2 : A < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
  have h13 : 13 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  refine ⟨L - 6, ?_, ?_, by omega⟩
  · have : L + 1 = (L - 6) + 7 := by omega
    rw [this, pow_add] at h2
    omega
  · rcases Nat.lt_or_ge L 14 with h' | h'
    · have : L = 13 := by omega
      rw [this]; omega
    · have := le_two_pow_aux L h'
      omega

end PL
end PowerProducts

#print axioms PowerProducts.PL.pool_ladder
#print axioms PowerProducts.PL.ladder_numbers
#print axioms PowerProducts.PL.pool_ladder_nest
#print axioms PowerProducts.PL.nest11_A
#print axioms PowerProducts.PL.pool_ladder_A
#print axioms PowerProducts.PL.exists_m
#print axioms PowerProducts.PL.pool_ladder_A9
