import FC.Crumbs
import LN.Greedy

/-!
# FC — the frame theorem for the crumbs with the blocks in any order (agent LF)

`solution_of_crumbs_unsorted`: `solution_of_crumbs` with the greedy hypothesis `hg` replaced by
`hM` (`|D| ≤ M`) and `hsmall` (the items `≤ 10K` add up to at least `M − 10K`), exactly as LN's
`solution_of_inventory_unsorted` does for `solution_of_inventory`: the theorem sorts `F` by `|D|`.
Generic (independent of the generator).
-/

namespace PowerProducts.FC

open PowerProducts PowerProducts.TileFrame

theorem solution_of_crumbs_unsorted (n : ℕ) (hn : 2 ≤ n) (p e : ℕ) (cr : List ℕ)
    (hroom : Room n cr.length p) (T3 T5 T6 Q : List Block)
    (l3 : ∀ b ∈ T3, b.length = 3) (l5 : ∀ b ∈ T5, b.length = 5) (l6 : ∀ b ∈ T6, b.length = 6)
    (l4 : ∀ b ∈ Q, b.length = 4)
    (c3 : T3.length = classCount (use3 n p) (cols3 (2 * n)) 3)
    (c5 : T5.length = classCount (use3 n p) (cols3 (2 * n)) 1)
    (c6 : T6.length = classCount (use3 n p) (cols3 (2 * n)) 2)
    (hexps : ((T3 ++ T5 ++ T6 ++ Q).flatMap (List.map Prod.fst) ++ cr ++
        (if dn n = 1 then [p ^ 2, e, 2 * e] else [])).Perm
      ((if up n = 1 then [2 ^ Nat.log 2 (2 * n)] else []) ++ frameExps (2 * n)))
    (F Qa : List Block) (xs : List ℕ) (hsplit : (F ++ Qa).Perm (T3 ++ T5 ++ T6 ++ Q))
    (hF : ∀ b ∈ F, ssum b = 0) (hQ : List.Forall₂ IsAPQuad xs Qa) (hK : 2 ≤ xs.length)
    (M : ℤ) (hM : ∀ b ∈ F, |wsum 0 b| ≤ M)
    (hsmall : M ≤ 10 * xs.length +
      ((F.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum)
    (hE : (torque cr : ℤ) ≤ 10 * xs.length + (F.map fun b => |wsum 0 b|).sum)
    (hpar : Even ((F.map (wsum 0)).sum + (torque cr : ℤ))) :
    Nonempty (Solution n) := by
  obtain ⟨hp, hs⟩ := sortByD_spec F
  set Fs := sortByD F
  refine solution_of_crumbs n hn p e cr hroom T3 T5 T6 Q l3 l5 l6 l4 c3 c5 c6 hexps Fs Qa xs
    ((hp.append_right _).trans hsplit) (fun b hb => hF b (hp.subset hb)) hQ hK ?_ ?_ ?_
  · intro i h
    have hg := greedy_of_sorted (Fs.map fun b => |wsum 0 b|) hs (10 * xs.length) M
      (by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact ⟨abs_nonneg _, hM b (hp.subset hb)⟩)
      (by
        have e : ((Fs.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum =
            ((F.map fun b => |wsum 0 b|).filter (· ≤ 10 * (xs.length : ℤ))).sum :=
          ((hp.map _).filter _).sum_eq
        rw [e]; exact hsmall)
      i (by simpa using h)
    simpa [List.map_drop] using hg
  · have e : (Fs.map fun b => |wsum 0 b|).sum = (F.map fun b => |wsum 0 b|).sum :=
      (hp.map _).sum_eq
    rw [e]; exact hE
  · have e : (Fs.map (wsum 0)).sum = (F.map (wsum 0)).sum := (hp.map _).sum_eq
    rw [e]; exact hpar

end PowerProducts.FC
