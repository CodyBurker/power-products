# DEPENDENCY MAP: slide design → hypotheses of `solution_of_inventory` (agent LN, 2026-12-20)

Paper construction: Agent CL's slide design (`exp/beauty-cl:research/beautiful/cl/CLOSURE.md`,
§3 Theorem 3, §4.1 layout table, §4.2 Theorem 4, §4.4 positions), built on G's Tiling v3
(`exp/beauty-g:research/beautiful/g/TILING3.md` §1–§7). G's complete proof `g/PROOF.md` (n ≥ 5398)
is not yet on the remote. When it lands, its formulas replace the CL §4.1 references below. The
assignment of hypotheses to paper statements does not change.

Target theorem: `solution_of_inventory` (`ln/Inventory.lean`, LEAN). Its hypotheses are restated
in `ln/SUMMARY.md`.

Classes: **(i)** already established in Lean · **(ii)** needs a reusable general-purpose lemma
(named, with a proposed statement) · **(iii)** depends on the final layout (delay) · **(iv)**
genuine mathematical uncertainty · **(v)** mainly formalization work.
Effort: S ≤ ½ day, M ≈ 1–3 days, L > 3 days (agent time, at the current pace).

## The parameters a user supplies

`start k`, `use k`: column 1 uses `start = 1` (`use = t`, or `t − 1` for n ≡ 6 mod 8; t = ⌊log₂N⌋);
column p (ε = 1) uses `start = 1`, `use = height − 1`; every other column uses `start = 0`,
`use = height`. Inventory: `T3` = A-triples (i ∈ [F, a)) + C-triples + the 1-triple (ι);
`T5` = fives; `T6` = sixes (one window [y₀ + 8k, y₀ + 8k + 7] each); `Q` = all closing quads (the
output of `closure_runs`, plus the window quad). Pieces: `Piece.loose z` (z = N − 1, z = top of W,
or 2^t for n ≡ 6) and `Piece.square p e` (ε). `F` = everything except the bank (sorted); `Qa` = the
bank (AP quads from `closure_runs`); `xs` = their starts.

## Hypothesis by hypothesis

| hyp. | discharged by (paper) | class | effort | what to prove in Lean |
|---|---|---|---|---|
| `huse` (3 ≤ use, start + use ≤ height) | TILING3 §7.1 table (heights ≥ 3; L_p − 1 ≥ 3 since p ≤ √N ≤ N/16) | (ii) + (iii) | S | `height_ge_three : 1 ≤ k → 4*k ≤ N → 3 ≤ height N k` (from `lt_height`); `height_one : height N 1 = Nat.log 2 N + 1`; column p: `p*p ≤ N/2 → 16 ≤ N/p`-type bound |
| `l3 l5 l6 l4` (block sizes) | definitions of the families (CL §4.1; G §3–4) and of `pairBlock`/`windowQuad` | (iii) | S | by `simp` on the family constructors; quads: `pairUp_spec`, `closure_runs` (i) |
| `c5`, `c6` (#fives = F, #sixes = H) | definitions: F, H *are* the class counts (TILING3 §2; CL §4.1) | (iii) definitional | S | define `F := classCount use cols 1`, `H := classCount use cols 2`; the family lists have these lengths by `List.length_map`/`range` |
| `c3` (#triples = classCount 3) | (a − F) + c + ι = m − F with m = #odd heights, a = m′ − c, m′ = m − ι (CL §4.1) | (iii) + needs F ≤ a (§4.4) | S | `classCount use cols 1 + classCount use cols 3 = m` (one `countP` lemma); F ≤ a needs Lemma C3 → see (iv) row |
| `hcount` (board count) | cells = exponents (TILING3 §1 table) | (i) + (v) | S | `card_bases_mod4` (LEAN) + `length_uncoveredU` (new, trivial: `(uncoveredU N start use).length = Σ_k (start k + (height − start − use))`); one `omega` per residue class mod 8 |
| `hnum` (exponents exactly once) | E = families ⊔ free runs (CL §4.1 table, "blocks in the listed order" §4.4); free runs close (CL Theorem 3 + Theorem 4) | (iii) + (v), relying on (ii) and (iv) | **L** | see "hnum, in detail" below |
| `hvalid`, `hexc` | (p²)^e = p^(2e), 1^z = 1, weight 0 (TILING3 §7.1 C1) | (i) | — | `Piece.loose_valid`, `Piece.square_valid`, `loose_excess`, `square_excess` |
| `hsplit` (F ++ Qa ~ inventory) | bookkeeping | (v) | S | `List.mergeSort_perm` + `closure_runs`'s split into `Q` and the bank `xs` |
| `hF` (zero sums) | identities I1, I2, I3 (TILING3 §3); pair/window quads (CL §1, §3) | (ii) | S | `tripleBlock_ssum (s v) : ssum [(s,true),(v,true),(s+v,false)] = 0`; `fiveBlock_ssum`; `sixBlock_ssum y` for both forms of I3 (y ≡ 1, 3 mod 4); `pairBlock_ssum`, `windowQuad_ssum`, `windowQuad'_ssum` (LEAN) |
| `hQ` (bank = AP quads) | two consecutive O-dominoes = {x, x+6 ‖ x+2, x+4} (TILING3 §7.1 C3; CL §4.4 last ¶) | (i) | — | `apBlocks_spec`, `closure_runs` (LEAN) |
| `hK` (K ≥ 2) | K ≈ (free O)/4 ≈ N/25 (TILING3 §7.1 C3), positions §4.4 | (iv) via Lemma C3 + (iii) | M | lower bound on Σ ⌊k_r/2⌋ over the free O-runs minus re-cuts; needs C3 |
| `hg` (greedy order) | TILING3 §7: every tile has an order with \|D\| ≤ 3N; items ≤ 10K trivial; larger items come after the c C-triples, Σ = 4c² ≥ 3N; 4c ≤ 10K | (ii) + (iii) + (iv) (C3 for 4c ≤ 10K) | M | `greedy_of_sorted` (below); per-family bounds `\|D(tile)\| ≤ 3N` (iii, S each) |
| `hpar` (Σ D(F) even) | parity switch: an A-triple (s, b, v) has D = v − s (odd), (b, v, s) has D = 2s + v (even) (TILING3 §7) | (ii) | S | `triple_parity_switch : s % 2 = 1 → Odd (D order1 − D order2)`; then flip one triple's order if needed (affects `T3` only by `Rel`, so it fits `solution_of_columns_choice`, or choose before building F) |

### hnum, in detail (the bulk)

The exponents E = O ⊔ V (two chains). The layout cuts each chain into consecutive blocks in a
fixed order (CL §4.1 table, 14 blocks). The proof should be:

1. **Chains as runs** (ii, S): `frameExps_perm_chains : (frameExps N).Perm (run σ 2 |O| ++ run v₀ 4 |V|)`
   with σ = least odd > N/4, v₀ = least ≡ 2 mod 4 > N/2, |O| = (N − 1 − σ)/2 + 1 (odd N − 1 is the
   top), |V| = |S|. From `mem_frameExps` and `run`'s membership; nodup on both sides.
2. **Cutting a chain into the listed blocks** (i): `run_split` repeatedly, with the block lengths
   of the table. Only requirement: lengths ≥ 0 and summing to the chain length, i.e. the position
   inequalities of CL §4.4 (iv → C3) and the exact length identities (iii, `omega` after unfolding
   σ, τ, a, c, h, t, ε, ι, θ).
3. **Families as runs** (ii, S–M): `aRun_exps`: the A-triples' exponents are three runs (s: step 2,
   v: step 4 decreasing, b: step 2 decreasing). Likewise `cRun_exps` and the sixes' windows
   (`sixes_exps`: 4H O-elements + 2H V-elements in two runs). The fives take b_i + 4, so they
   shift the top F slots (G §4: the only gap is the domino).
4. **Free runs close** (i + iii): `closure_runs` (LEAN). Inputs: the free runs R1–R4, W and the
   domino as (start, number of dominoes); the hole pair {p² − 2, p² + 2} as `H`; the window quad
   via `orun_window` / `orun_window'` (LEAN) applied to R3 at W₀. Hypotheses to discharge:
   "O-domino count even" (after the window), `f ≤ …`, parity. These are **CL's Theorem 4** (every
   free run is even, parities as functions of n mod 8; iii + v, M: a finite case table mod 8, plus
   the definitions of h, t, θ), and the position bounds (iv via C3).
5. **Fives consume the pairs**: the five i is {s_i, v_i, x + 4 ‖ b_i + 4, x} for the i-th pair
   (x, x + 4) of `Fp` (iii, S).

Then `hnum` is a `List.Perm` chain: pieces ++ (families ++ closing quads) ++ pieces ~ uncovered ++
(chain O ++ chain V). Each step is either a run equality or a `closure_runs` perm.

### Genuine mathematical uncertainty (iv)

* **Lemma C3** (TILING3 §2): PAPER, not yet LEAN. All position inequalities of CL §4.4 and the
  hypotheses `hK` and `F ≤ a` depend on it. LEAN so far: `card_height`, `card_height_approx`,
  `classCount_eq_sum`. The summation step is still missing (`Counting.lean`).
* **Positions for N ≥ 2000 (CL §4.4)** and the paper threshold of G's PROOF.md (n ≥ 5398):
  the inequalities are PAPER. The square-in-R1 bound (p² > N/2 − 4√(N/2) − 4) needs a √ estimate
  in Lean (`Nat.sqrt` lemmas; M).
* **The range below the paper threshold.** Either (a) the existing certificates / the master
  proof (`power_products_proven`) for n < threshold, or (b) `decide`-checked instances of this
  construction. (a) is the only practical option; its glue is (v), S.
* CL §6 (TESTED) is still a placeholder (`RESULTS_PLACEHOLDER`), so the slide design is not yet
  tested end to end on the remote file.

## Should the interface change?

Minimal answer: **no structural change**. Every special feature of the slide design fits:

| feature | where it goes |
|---|---|
| hole pair {p² − 2, p² + 2} | an extra difference-4 pair `H` of `closure_runs` (LEAN) |
| window quad {w, w+4 ‖ w±1, w+3 / w+5} | an ordinary quad in `Q`: `windowQuad`, `windowQuad'` + `orun_window(')` (LEAN) |
| z = N − 1 or top of W | `Piece.loose z` |
| 1-triple {1, N − 2 ‖ N − 1} | an ordinary triple in `T3`; the cell 1 is uncovered (column 1 starts at level 1) |
| square (p²)^e = p^(2e), e ∈ S, 2e ∈ V | `Piece.square p e`; column p starts at level 1 |
| n ≡ 6: 1^(2^t) | `Piece.loose (2^t)`, column 1 `use = t − 1` |

One **recommended convenience** (cheap; saves the user an explicit sort). The greedy hypothesis
`hg` asks for F in greedy order. Replace it by an order-free version that sorts internally:

```lean
theorem greedy_of_sorted (l : List ℤ) (hs : l.Pairwise (· ≥ ·)) (B M : ℤ) (h0 : ∀ x ∈ l, 0 ≤ x ∧ x ≤ M)
    (hsmall : M ≤ B + (l.filter (· ≤ B)).sum) :
    ∀ i (h : i < l.length), l[i] ≤ B + (l.drop (i + 1)).sum
-- and the wrapper
theorem solution_of_inventory_unsorted … (F unordered)
    (hM : ∀ b ∈ F, |wsum 0 b| ≤ M) (hsmall : M ≤ 10 * xs.length + Σ_{b ∈ F, |D b| ≤ 10·xs.length} |D b|) …
```
(TILING3 §7: M = 3N, and the small items include the c C-triples, Σ = 4c² ≥ 3N.)

## Summary of new reusable lemmas (round 4 status: Lean names)

| lemma | statement (sketch) | status / Lean name (file) |
|---|---|---|
| `height_ge_three` | `1 ≤ k → 4*k ≤ N → 3 ≤ height N k` | **LEAN** `height_ge_three`, `height_ge_three_of_mem`, `height_one` (`LN/Board.lean`) |
| `length_uncoveredU` | `(uncoveredU N start use).length = Σ_k (start k + (height − start − use))` | **LEAN** `length_uncoveredU`, `length_uncoveredU_of`, `length_uncoveredU_single` (`LN/Board.lean`) |
| `hcount` per class | `#bases + P = u + n`; n%4 ∈ {0,3}: P = u; n%4 = 1: P = u + 1; n%4 = 2: P + 1 = u | **LEAN** `hcount_iff`, `hcount_of_class`, `hcount_loose03`, `hcount_square1`, `hcount_nil2`, `hcount_loose2` (`LN/Board.lean`) |
| `frameExps_perm_chains` | `(frameExps N).Perm (run (sigma N) 2 (nO N) ++ run (vzero N) 4 (nV N))`, closed forms `sigma = 2((N/4+1)/2)+1`, `nO = (N+1)/2 − (N/4+1)/2`, `vzero = 4((N/2+2)/4)+2`, `nV = (N+2)/4 − (N/2+2)/4`, `tau = 2((N/2+1)/2) − 1` | **LEAN** `frameExps_perm_chains`, `sigma_spec`, `vzero_spec`, `tau_spec`, `oChain_top`, `vChain_top`, `mem_run2/4/8`, `nodup_run`, `run_succ_left/right` (`LN/Chains.lean`) |
| `aRun_exps`, `cRun_exps`, `sixes_exps` | the exponents of a family are 2–3 runs (perm) | **LEAN** `aTriples_exps`, `aFives_exps`, `cTriples_exps`, `sixes1_exps`, `sixes3_exps` (`LN/Families.lean`); LA's orders: `sixes1LA_exps`, `sixes3LA_exps`, `fiveLA_perm`, `aPairs_eq_map` (`LN/LayoutBlocks.lean`) |
| `tripleBlock_ssum`, `fiveBlock_ssum`, `sixBlock_ssum` | the identities I1, I2, I3 as `ssum = 0` | **LEAN** (`LN/Families.lean`); LA's orders `fiveLA_ssum`, `six1LA_ssum`, `six3LA_ssum`, `winLA0/1_ssum` (`LN/LayoutBlocks.lean`) |
| `triple_parity_switch` | the two orders of a triple: `D` differ by `3s`, opposite parity for odd `s` | **LEAN** `triple_parity_switch`, `tripleBlock_perm` (`LN/DBounds.lean`) |
| `\|D\| ≤ 3N` per tile | triples, fives, sixes, pair / hole-pair quads, AP quads, window quads, 1-triple | **LEAN** `*_D` (exact) and `*_absD` (`LN/DBounds.lean`, `LN/LayoutBlocks.lean`) |
| `greedy_of_sorted` + unsorted wrapper | above | **LEAN** (`LN/Greedy.lean`, round 3) |
| Lemma C3 | `\|classCount − N/12\| ≤ ½log₂N + 3` etc. | agent LC: `Slide/Count.lean` (LEAN per LC's commit b216ca4) |
| CL Theorem 4 (parity table) | for each n mod 8: the run lengths' parities | M (finite case analysis + definitions) |

Already LEAN for this map: `closure_pairs`, `closure_runs`, `pairUp_spec`, `orun_perm`,
`run_split`, `run_dominoes`, `orun_window`, `orun_window'`, `windowQuad(')_ssum`, `apBlocks_spec`,
`typeLaw`, `quad_odd_even`, `card_bases_mod4`, `card_frameExps`, `card_height(_approx)`,
`classCount_eq_sum`, and the whole frame (`solution_of_inventory` and below).
