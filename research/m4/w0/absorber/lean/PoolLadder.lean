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

end PL
end PowerProducts
