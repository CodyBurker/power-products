import PowerProducts.M4.Interfaces
import PowerProducts.Ladder

/-!
# M4 node N: the ladder with regime 0 (`M4I.LadderSpec4`)

Reuses `PowerProducts/Ladder.lean`: the core (`coreLad_at`: D = 364, S = 419), nesting
(`nest_state`), `least_rung`, and `ladder_state_exists` (regime 1). New: regime 0 with at least
20 rungs (`8058 ≤ NEED ≤ 12178`: the least rung `j` around the core has `j ≥ 20` since
`419 + 19 · 402 = 8057`), the single value `NEED = 12179` (state `(476, 12179)`, `S = NEED`), and
the adapter to the Quad form with `NEED ≤ ΣQ + 1` and `33 ≤ |Lad|` (`D ≥ 444`).
-/

namespace PowerProducts
namespace M4L

open M4I

/-- A ladder state with `S ≥ NEED`, `D ≤ D̄(NEED)` and at least 33 squares (`D ≥ 444`). -/
theorem state4 (NEED : ℕ) (h : 8058 ≤ NEED) :
    ∃ D S, StateOK D S ∧ NEED ≤ S ∧ D ≤ Dbar NEED ∧ 444 ≤ D := by
  have hcore : StateOK 364 419 := fun b => ⟨_, coreLad_at b⟩
  by_cases h1 : NEED + 1 ≤ 12179
  · obtain ⟨j, hj1, hjj, -, hreach⟩ :=
      least_rung 364 419 28 (NEED + 1) (by omega) (by norm_num; omega)
    have hj20 : 20 ≤ j := by
      by_contra hc
      have : j * (364 + 2 * j) ≤ 19 * (364 + 2 * 19) := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨364 + 4 * j, 419 + j * (364 + 2 * j), nest_state hcore (by omega) (by omega),
      by omega, by unfold Dbar; omega, by omega⟩
  by_cases h2 : NEED = 12179
  · subst h2
    exact ⟨476, 12179, nest_state (j := 28) hcore (by norm_num) (by norm_num), le_rfl,
      by unfold Dbar; norm_num, by norm_num⟩
  · obtain ⟨D, S, hst, hS, hD, h480⟩ := ladder_state_exists NEED h2
    exact ⟨D, S, hst, by omega, hD, by have := h480 (by omega); omega⟩

/-- The Quad form of a ladder (as `ladderAt_of_LadAt`, M4 clauses). -/
theorem ladderAt4_of_LadAt {NEED B D S : ℕ} {L : Lad} (hL : LadAt (B + 1) D S L)
    (hS : NEED ≤ S) (hD : D ≤ Dbar NEED) (h444 : 444 ≤ D) :
    LadderAt4 NEED D B (blkQuad L.r0) (L.sq.map rungQuad) (L.fill.map blkQuad) L.patch := by
  obtain ⟨hp, hf, hC, hsum, hDe, h2⟩ := hL
  have hQ : (L.sq.map rungQuad).map M3I.sqQ = L.sq.map Prod.snd := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro s _
    simp [M3I.sqQ, rungQuad]
  have hDb := Dbar_eq_nsqBar NEED
  refine ⟨?_, ?_, ?_, ?_, by simpa using hf, ?_, ?_, ?_, ?_⟩
  · convert hp using 1
    simp [Lad.cells, List.flatMap_map, List.flatMap_append, sqList_blkQuad, sqList_rungQuad]
  · simp [IsBlk, blkQuad, IsSq]; omega
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
    have := h2 s hs
    simp [M3I.SqN, rungQuad, IsSq]; omega
  · intro q hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
    simp [IsBlk, blkQuad, IsSq]; omega
  · simp only [List.length_map, M3I.nsqBarI]; unfold nsqBar at hDb; omega
  · simp only [List.length_map]; omega
  · rw [hQ]; unfold Lad.coeffs at hsum; rw [List.sum_append] at hsum; simp at hsum; omega
  · refine ⟨L.coeffs, ?_, hC⟩
    rw [hQ, Lad.coeffs]
    exact List.perm_append_comm

/-- **Node N of M4: `M4I.LadderSpec4` holds.** -/
theorem ladderSpec4 : LadderSpec4 := by
  intro NEED h
  obtain ⟨D, S, hst, hS, hD, h444⟩ := state4 NEED h
  obtain ⟨L0, hL0⟩ := hst 0
  refine ⟨D, by have := hL0.2.2.2.2.1; omega, hD, fun B => ?_⟩
  obtain ⟨L, hL⟩ := hst (B + 1)
  exact ⟨_, _, _, _, ladderAt4_of_LadAt hL hS hD h444⟩

end M4L
end PowerProducts

#print axioms PowerProducts.M4L.ladderSpec4
