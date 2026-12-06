# W0 helper H2: Lean proofs of two small W0 lemmas — notes

_Branch `w0/lean-small` (from `m4/structure`), 2026-12-06. Files in `research/m4/w0/lean/` are
scratch Lean (not in the Lake library); check with
`cd <main checkout> && lake env lean <abs path>/research/m4/w0/lean/File.lean`._

## 1. Greedy X-sign lemma — `GreedySigns.lean` — PROVEN (Lean, no sorry; axioms propext,
Classical.choice, Quot.sound; whole file ≈ 9 s)

Python cross-check: `greedy_check.py <repo root>` (parses `fixedTiles` from `Tiling.lean`, uses the
Lean `nonABTypes`, `sDef`, `basisCoord`). Output:

```
E1 (sum max |e1|) = 310        (coord sums 310, 221, 105, 93 = M3 tgtT)
B3 = 1860, isqrt = 43          (e2, d5, d7)
B2 = 629,  isqrt = 25          (d5, d7)
random greedy runs: max coord seen 3d 15, 2d 8
```

**Deviation from report §2:** the report's 44 / 26 were computed on the Python hybrid tiling
`hybrid_S1000.json`; on the Lean `fixedTiles` (45 non-AB types incl. the star, plus 2 extra star
singles — the exact set of M3's `TargetSpec`) the true constants are **43** (3-d) and **25** (2-d).
The e1 bound stays 310 for any signs (it is a sum of absolute values).

Statements (namespace `PowerProducts.W0`):

* `greedy_signs (c : Finset (Fin k)) : ∀ w : List (Fin k → ℤ), ∃ e : List Bool,
  e.length = w.length ∧ nsq c (sgnSumV e w) ≤ (w.map (nsq c)).sum`
  with `nsq c v = ∑ j ∈ c, v j ^ 2`, `sgnSumV e w = (List.zipWith (fun s v => sgnZ s • v) e w).sum`.
* `greedy_coord`: plus `∀ j ∈ c, |sgnSumV e w j| ≤ m` when `(w.map (nsq c)).sum < (m+1)^2`.
* `target_bound_greedy3 (Y : List (Ty × Bool)) (s1 s2 : Bool) (hl : ∀ y ∈ Y, y.1 ∈ nonABTypes)
  (hnd : (Y.map Prod.fst).Nodup) : ∃ e, e.length = Y.length + 2 ∧
  (∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ ![310, 43, 43, 43] b) ∧ t₁² + t₂² + t₃² ≤ 1860`
* `target_bound_greedy2`: same with `![310, 221, 25, 25]` and `t₂² + t₃² ≤ 629`.
  Here `xItems Y s1 s2 = Y ++ [(typStar, s1), (typStar, s2)]`,
  `sgnDefX e Z = sgnSumV e (Z.map (fun y => M3I.defX y.1 y.2))`.
* `TargetSpecG T` (drop-in shape of `M3I.TargetSpec`, hypotheses identical, conclusion
  `∃ e, e.length = Y.length + 2 ∧ ∀ b, |basisCoord (-sgnDefX e (xItems Y s1 s2)) b| ≤ T b`);
  `targetSpecG3 : TargetSpecG ![310, 43, 43, 43]`, `targetSpecG2 : TargetSpecG ![310, 221, 25, 25]`.
* `signed_target_le_tgt`-style: `signed_le_tgt` — for ANY signs, `|…| ≤ tgtT b` (M3's table).
* Realisability in the QG model: `signed_gadgets` (generalises `plus_gadgets`): for
  `X : List ((Tile × ℕ) × Quad × Bool × Bool)` (gadget, square, orientation `sw`, sign `s`),
  gadgets `mkQG τ k q sw s s` with `(gs.map QG.defZ).sum = Σ sgnZ s • dX (g, q) sw` and the same
  numbers. (`mkQG … sw false false` negates both terms of the defect, i.e. the whole defect.)
* `signed_dX_blk`: with blocks, `Σ sgnZ e • dX z = sgnDefX e (types)` (gadget → type level).
* `basisCoord_signed_parity (e w) (he : e.length = w.length) b :
  basisCoord (-sgnSumV e w) b ≡ basisCoord (-w.sum) b [ZMOD 2]` — signs do not change the target
  parities, so `parity_fix` (which fixes the star orientation `f4`) can run first and the signs be
  chosen afterwards (the greedy statement allows any orientations `s1, s2`, so `f4` is covered).

How to use in a W0 `absorb`: replace `plus_gadgets` by `signed_gadgets` for the singles, take
signs from `targetSpecG*` after `parity_fix`, and use `basisCoord_signed_parity` to transfer the
parities. Not done here (that is the lead's W0 absorber, which needs its own statement).

## 2. Parity-fix lemma for gap groups — see below (in progress)
