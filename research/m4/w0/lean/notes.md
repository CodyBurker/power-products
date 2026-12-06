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

### ZSpecW with greedy signs (requested by coordinator, interface `W1.ZSpecW`, commit 908e909) — PROVEN

Same file, whole file ≈ 14 s, axioms propext, Classical.choice, Quot.sound.

* `ZSpecW` is a verbatim copy of `W1.ZSpecW` (`research/m4/structure/lean/W1Interfaces.lean`), in
  namespace `PowerProducts.W0` (scratch files cannot import each other; when merging, delete the
  copy and use `W1.ZSpecW` — the statements are identical).
* `zSpecW_greedy3 : ZSpecW twinlessNB 44 43 44` (greedy in (e2, d5, d7)).
* `zSpecW_greedy2 : ZSpecW twinlessNB 221 25 26` (greedy in (d5, d7); e2 keeps M3's 221).
* General: `zSpecW_of_tsig (c₁ c₂ c₃) (hc : 22 ≤ c₁ ∧ 21 ≤ c₂ ∧ 21 ≤ c₃)
  (hts : TSig ![310, c₁, c₂, c₃]) : ZSpecW twinlessNB c₁ c₂ c₃` — a copy of `lemmaZ_m3` whose
  target step uses `TSig` instead of `targetSpec` (the lower bounds 22/21/21 are what the
  list splits of `lemmaZ_m3` need: 11 ladder ones + 9 more per family, flip/rung-0 gadgets).
* `TSig T`: for X types `Y` (distinct non-AB, orientation `false` as in `lemmaZ_m3`) there are
  signs `e` (one per item of `Y ++ [star s2]`) such that for BOTH orientations `f4` of the star
  `xs`, `|basisCoord (−sgnDefX (e ++ [true]) (xItems Y false f4)) b| ≤ T b`. Needed because
  `absorb_m3` picks `f4` by `parity_fix` after X is fixed. Proof: greedy with `f4 = false`,
  global sign flip so that `xs` has `+`, then `f4 = true` moves `basisCoord` by
  `(−1, 1, 0, −1)` (`star_diff`). Hence 43 → 44 on e2 and d7 (3-d), 25 → 26 on d7 (2-d).
  `tsig3 : TSig ![310, 44, 43, 44]`, `tsig2 : TSig ![310, 221, 25, 26]`, generic `tsig_of`.
* Signs realised without touching `absorb_m3`: a single with sign `−` is a single with sign `+`
  on the reversed tile `tileRev τ = (t4, t3, t2, t1)` (same cells, `tileRev_rel`,
  `tileRev_typ : typ = (−u, −v)`, `gadNums_rev`). `sgf s g`, `dX_sgf`, `sum_dX_sgf`, `pmS_sgf`.
  So `absorb_m3` is used as a black box with X := `(zipWith sgf e (Gl ++ [s2])).zip FX`.
  (`signed_gadgets` remains available as the alternative QG-level construction.)
* For the quad version (Stage-1 agent, `m4/lean`): the target step is isolated in `TSig`; a ZSpec
  variant with quads can take `hts : TSig T` the same way (copy the `hTX` block and the
  `List.zipWith sgf e …` X list of `zSpecW_of_tsig`).

## 2. Window-free parity fix (I2b): `RunPatch.lean` — PROVEN

`RunPatch.lean` compiles with `lake env lean` in about 30 s. It contains no sorry and no
native_decide. `runSpec` uses only propext, Classical.choice and Quot.sound; the table checks
`smallW_ok` and `bigW_ok` use no axioms (`decide +kernel`).

```lean
def RunSpec : Prop :=
  ∀ (LP : List (ℕ × ℕ)) (P1 P2 : ℕ),
    (LP.map Prod.snd).Nodup → (∀ p ∈ LP, 1 ≤ p.2 ∧ p.2 ≤ 20 ∧ p.1 + p.2 < P1) → P1 + 20 ≤ P2 →
    (LP.filter (fun p => 10 < p.2)).length ≤ 1 →
    (LP.filter (fun p => p.2 % 2 = 1)).length % 2 = 0 →
    (LP.filter (fun p => p.2 % 2 = 0)).length % 2 = 0 →
    ∃ SQ : List Quad,
      (SQ.flatMap sqList).Perm (LP.flatMap pcells ++ List.range' P1 20 ++ List.range' P2 24) ∧
      (∀ q ∈ SQ, SqN q ∧ 1 ≤ sqP q ∧ sqP q ≤ 20) ∧
      (SQ.filter (fun q => 10 < sqP q)).length ≤ 1 ∧
      ((SQ.filter nonBlk).map ish).toFinset.card ≤ LP.length + 3
theorem runSpec : RunSpec
```

- This replaces M3's `WindowSpec`. It has the same hypotheses on the leftover pairs, but needs two
  cell runs of 20 and 24 cells instead of a 108-cell window. The runs can be separate
  (P1 + 20 ≤ P2); with P2 = P1 + 20 they form one run of 44 cells.
- It allows at most |LP| + 3 non-block shapes, against |LP| + 5 for `WindowSpec`.
- Construction:
  - Each leftover pair (a, a+g) becomes the square (a, a+g, x, x+g), with partner pair (x, x+g)
    inside a run.
  - The small gaps 1..10 use a table `smallW` of 1024 entries: run 20, partners, compensator
    pairs of gap 1 or 2, and fillers.
  - At most one big gap b in 11..20 uses a table `bigW` of 10 entries: run 24, partner of gap b,
    and a compensator of gap cB b (1 for odd b, 2 for even b), paired with the compensator in
    run 20.
  - With no big gap, run 24 is filled by `blk6`.
  - Fillers are the blocks (1,2), (1,3) and (2,3).
- The tables were generated by `run_tables.py` and emitted by `gen_run_lean.py`.
- Deviation from the original plan: there is no uniform *local* re-pairing lemma. It is replaced by
  this 44-cell run patch, because the search (`run_units.py`, `run_patch.py`) showed that even
  gaps cannot be fixed alone in a short run.
