# LEAN_MAP: the binary-design proof of the Power Products conjecture, statement by statement

Reference for the paper and for auditors (branch `exp/binary-final`). Top-down from the
specification to the leaves. Every Lean name below was read in the file named; statuses:

* **LEAN**: kernel-checked, no `sorry`/axioms beyond `propext`, `Classical.choice`, `Quot.sound`
  (verified by `scripts/check_binary.sh`, section (d), which prints the axioms of every theorem of
  the tracked `BinaryDesign/**` files);
* **LEAN (conditional on H)**: a kernel-checked implication whose hypothesis H is not yet proven;
* **OPEN**: not yet proven in Lean.

Namespaces: `PO` = `PowerProducts.BinaryObligations`, `A1` = `PowerProducts.Absorber1D`,
`BF` = `PowerProducts.BinaryFinal`, `DL` = `PowerProducts.DesignL`, `CV` = `PowerProducts.Cover`,
`BD` = `PowerProducts.BinaryDemand`. Files are relative to the repository root.

Notation: `N = 2n`; `v₂` = 2-adic valuation; a *column* is `{k, 2k, 4k, …} ∩ [1, N]` for odd `k`.

Status snapshot: 2026-12-20 01:05 UTC — **everything in this map is LEAN**: `scripts/check_binary.sh --full` passed
(13 files, 375 theorems, axioms within {propext, Classical.choice, Quot.sound}; `PowerProductsBinary.lean`
compiled against the certificate library ≤ 4099). Rows below that still say OPEN/pending were written
before that run and are superseded by this line and by §8.

---

## 0. The top

| Paper statement | Lean name | File | Status |
|---|---|---|---|
| **Main theorem.** For every `n ≥ 3`, `1..2n` can be paired into `(base, exponent)` pairs and split into two sides with equal products `∏ a^b`. | `PowerProducts.power_products_binary : PowerProductConjecture` | `PowerProductsBinary.lean` | LEAN (2026-12-20; `= power_products_of_binary DesignL.binaryTheorem`) |
| Reduction: the binary theorem for `n ≥ 4096` plus the certificates for `3 ≤ n ≤ 4095` give the main theorem. | `PowerProducts.power_products_of_binary (h : PO.BinaryTheorem) : PowerProductConjecture` | `PowerProductsBinary.lean` | LEAN (compiled 2026-12-20) |
| Finite range `3 ≤ n ≤ 4099`: one explicit solution per `n`, checked by the kernel. | `PowerProducts.BinaryCerts.solution_of_le_4099 (n) (3 ≤ n) (n ≤ 4099) : Nonempty (Solution n)` (a verbatim copy of the chain in `Certs/UpTo.lean`, stopped at 4099) built on `PowerProducts.solution_of_le_1000` (`PowerProducts/Certificates/Range.lean`) and `PowerProducts.solution_of_range_A_B` (`Certs/RangeA_B.lean`, `B ≤ 4099`) | `PowerProductsBinary.lean`, `PowerProducts/Certificates/`, `Certs/` | LEAN (certificates of the existing proof, unchanged; no certificate with `n ≥ 4100` is imported) |
| **Binary theorem.** For every `n ≥ 4096` a solution exists, by the binary design. | `PO.BinaryTheorem := ∀ n, n0 ≤ n → Nonempty (Solution n)`, `PO.n0 := 4096`; the proof will be `DL.binaryTheorem` | def: `BinaryDesign/Compose.lean`; proof: `BinaryDesign/Main.lean` (to be written) | LEAN (`DL.binaryTheorem`, `BinaryDesign/Main.lean`) |
| The binary theorem from the two remaining counting/coverage statements. | `DL.binary_of_specs (hC : ∀ n, 4096 ≤ n → CountSpec n) (hI : ∀ n, 4096 ≤ n → IntervalsSpec n) : BinaryTheorem` | `BinaryDesign/Glue.lean` | LEAN (conditional on CountSpec, IntervalsSpec) |
| The binary theorem from the open fields of Design L. | `DL.binary_of_designLOpen (h : ∀ n, 4096 ≤ n → DesignLOpen n) : BinaryTheorem` | `BinaryDesign/Final.lean` | LEAN (conditional on `DesignLOpen`) |

The existing (first) proof `PowerProducts.power_products_proven` (`PowerProductsFinal.lean`) is not
used by the binary proof and is untouched (`check_binary.sh` (a)).

## 1. The specification (immutable, `PowerProducts.lean`, checksum in `SHA256SUMS`)

| Statement | Lean | Notes |
|---|---|---|
| `prodPow ps = ∏_{(a,b) ∈ ps} a^b` | `PowerProducts.prodPow` (a `foldl`) | |
| `flattenPairs [(a₁,b₁),…] = [a₁,b₁,…]` | `PowerProducts.flattenPairs` | |
| `xs` is a permutation of `1..m` | `PowerProducts.isPermOfRange xs m : Bool` (length `m` and contains every `k ∈ 1..m`) | `isPermOfRange_iff` (`PowerProducts/Basic.lean`) turns it into `List.Perm` |
| A solution for `n`: lists `lhs`, `rhs` of pairs using `1..2n` exactly once with `prodPow lhs = prodPow rhs` | `structure PowerProducts.Solution (n)` (fields `lhs`, `rhs`, `valid`, `eqProd`) | built by `Solution.ofPerm` (`PowerProducts/Basic.lean`) |
| The conjecture | `def PowerProductConjecture := ∀ n, n ≥ 3 → Nonempty (Solution n)` | |

## 2. The 1-D absorber (signs from a complete coin bank) — `BinaryDesign/Compose.lean`, Part 1–2, namespace `A1`

| Paper statement | Lean name | Status |
|---|---|---|
| Complete sequence: each term ≤ 1 + sum of the earlier (older) ones. | `A1.Complete : List ℕ → Prop` (newest first) | def |
| Signed sums `Σ ±cᵢ`. | `A1.Reach : List ℕ → ℤ → Prop` (inductive) | def |
| A complete list reaches every `t` with `|t| ≤ Σ` and `t ≡ Σ (mod 2)`. | `A1.complete_reach` | LEAN |
| **Absorber:** complete coins `C` plus terms `D`, each `≤ ΣC + 1`, reach every `t` with `|t| ≤ ΣC + ΣD` of the right parity; target 0 needs only even total. | `A1.absorber`, `A1.absorber_zero` | LEAN |
| Coins `1, 2, 4, 4, …` are complete. | `A1.complete_coins_124`, `A1.sum_coins_124` | LEAN |
| 2-adic item `(lhs, rhs, dl, dr)`: `prodPow lhs · 2^dl = prodPow rhs · 2^dr`; flipping exchanges the sides; size `|dl − dr|`. | `A1.Item2`, `Item2.Valid`, `Item2.flip`, `Item2.size` | def |
| Items with equal total defects on both sides balance. | `A1.balanced_of_items2` | LEAN |
| An orientation (flip or keep each item) realises any reachable signed sum of the sizes. | `A1.orient_of_reach`, `A1.flip_perm`, `A1.flip_valid` | LEAN |
| **Absorber ⇒ solution:** valid items using `1..2n` exactly once, sizes = complete coins + bounded terms, even total ⇒ a solution. | `A1.solution_of_items2` | LEAN |
| A multi-direction version (vector defects). | `A1.absorber_dirs` | LEAN (not used by Design L) |

## 3. The binary reduction (columns `k·2^i`, zero-sum groups, 2-adic defect) — `Compose.lean`, Part 3 (`A1`) and Part 5 (`BF`)

| Paper statement | Lean name | Status |
|---|---|---|
| A column group: odd part `k`, entries `(i, e, side)` = base `k·2^i` with exponent `e`. | `A1.Col := ℕ × List (ℕ × ℕ × Bool)`, `A1.colSide`, `A1.eSum`, `A1.iSumCol` | def |
| Rule (Z): the exponent sums of the two sides agree (column 1 exempt). | `A1.colOK` | def |
| `∏ (k·2^i)^e = k^{Σe} · 2^{Σ i·e}`. | `A1.prodPow_colSide` | LEAN |
| **Key identity:** a (Z) group is a valid 2-adic item whose defect is `Σ_right i·e − Σ_left i·e` (the odd parts cancel because the exponent sums agree). | `A1.colItem`, `A1.colItem_valid` | LEAN |
| Binary absorber: (Z) groups tiling `1..2n` with a complete coin bank among the defects ⇒ solution. | `A1.binary_absorber`, `A1.binary_absorber_124` | LEAN |
| Group families and their defects: `T1` `{3a | a, 2a}` (defect `a` / `−4a`), `T2` `{s+s' | s, s'}` (`u`), five (`0`, `−8`), quad (`|w − 2d|`), six, single column-1 cell (`i·e`), ghost. | `BF.t1A_ok`, `BF.t1B_ok`, `BF.tri_ok`, `BF.five_ok`, `BF.five8_ok`, `BF.quad_ok`, `BF.six_ok`, `BF.cell1_ok`, `BF.ghost_valid`, `BF.e1_ghost_valid` | LEAN |
| "Every defect ≤ 1 + sum of the strictly smaller ones" ⇒ a complete ordering exists. | `BF.complete_of_smaller` (and `BF.smaller_of_bank`) | LEAN |
| Conditional end-to-end theorem for one design (tiling of the bases, cover of the exponents, (Z), completeness, parity ⇒ solution). | `BF.DesignOK`, `BF.Obligations`, `BF.binary_solution` | LEAN |
| (Paper only, alternative formulation) If every odd part has equal exponent sums and the 2-weights agree, the two sides of a column design have equal products. | `column_design_balanced` | `research/binary_final/Binary.lean` (research file, NOT in the `BinaryDesign` library; the library uses `colItem_valid` + `balanced_of_items2` instead) |

## 4. The obligations interface — `Compose.lean`, namespace `PO`

| Paper statement | Lean name | Status |
|---|---|---|
| Bases: `x ≤ N` with `4·oddPart(x) ≤ N` (without `1` if `n ≡ 2 mod 4`; plus `j²` if `n ≡ 1 mod 4`); exponents: the rest. | `PO.oddPart`, `PO.isBase n j x`, `PO.expList n j` | def |
| Columns: odd `k ≥ 3` with `4k ≤ N`; length `L_k = ⌊log₂(N/k)⌋ + 1`; column 1 starts at `start1 n` (`1` if `n ≡ 2 mod 4`). | `PO.colKeys`, `PO.colLen`, `PO.start1` | def |
| Signed group (exponent, side), (Z) `lhsSum = rhsSum`, defect `Σ_right pos·e − Σ_left pos·e` placed from a position. | `PO.SignedGroup`, `PO.ZeroSum`, `PO.defectAt`, `PO.gDefect`, `PO.junkSizes` | def |
| **O1** (base enumeration): the cells `k·2^i` (`i < L_k`) and `2^i` (`i < L₁`) enumerate exactly the `x ∈ [1, N]` with `4·oddPart x ≤ N`. | `PO.O1_baseEnum` (Prop), proof `CV.O1_baseEnum_proof` | LEAN (`BinaryDesign/Cover.lean`) |
| Layout and its obligations (len, ghost, zero, cover, coin bank, level chain, maxBound, parity). | `PO.Layout`, `PO.LayoutOK`, `PO.LevelChain`, `PO.levelTotal` | def |
| **Composition:** O1 and a layout meeting `LayoutOK` give a solution. | `PO.composition : PO.Composition` | LEAN |
| Coin levels give the completeness condition. | `PO.smaller_of_levels` | LEAN |
| Partition form (no column assignment; groups matched to columns by size multiset). | `PO.Partition`, `PO.partExps`, `PO.partSizes`, `PO.PartitionOK` (fields `len`, `sizesMatch`, `ghost`, `zero`, `cover`, `bank1`, `bank2`, `bank4`, `lvDistinct`, `bankLv`, `chain`, `maxBound`, `parity`) | def |
| Groups of the demanded sizes can be assigned to the columns. | `PO.assign_groups`, `PO.layout_of_partition` | LEAN |
| **Binary theorem from partitions:** O1 and a `PartitionOK` partition for each `n ≥ 4096` ⇒ `BinaryTheorem`. | `PO.binary_of_partition` | LEAN |
| (older form) from layouts. | `PO.binaryTheorem_of` | LEAN |

Exact-cover engine (`BinaryDesign/Cover.lean`, `CV`):

| Paper statement | Lean name | Status |
|---|---|---|
| Counting criterion: a list no longer than a nodup target that contains it is a permutation of it. | `CV.perm_of_cover`, `CV.perm_of_nodup_mem` | LEAN |
| `#expList n j = n` (with the gadget hypotheses for `n ≡ 1 mod 4`). | `CV.length_expList` | LEAN |
| Column counting: column demands + column 1 + gadget account for exactly `n` exponents. | `CV.column_demand_count` | LEAN |
| **Cover from surjectivity:** with `len`, `sizesMatch`, `ghost`, every exponent lying in the partition implies the exact cover. | `CV.cover_of_surj_partition` | LEAN |

## 5. Design L (the construction) — `BinaryDesign/DesignL.lean`, namespace `DL`

Paper: `research/binary_final/ref/PROOF.md` (Design L v4); reference implementation
`research/binary_final/ref/verify.py`.

### 5.1 Group shapes (definitions + identities, all LEAN)

| Shape | Lean def | (Z) | defect |
|---|---|---|---|
| A-triple `{s, v | s+v}` | `DL.tri` | `tri_zero` | `tri_defect`: `v − s` |
| five `{s, v, x+2 | s+v+2, x}` | `DL.five` | `five_zero` | `five_defect`: `v − s − x − 6` |
| C-triple `{s, b | v}`, `s + b = v` | `DL.ctr` / switched `DL.ctrSw` | `ctr_zero`, `ctrSw_zero` | `ctr_defect`: `2b − v`; `ctrSw_defect`: `b + 2s` |
| six `{y+1, y+2, y+6 | y, y+4, y+5}` | `DL.six` | `six_zero` | `six_defect`: `−(y + 11)` |
| block quad `{x, x+3d | x+d, x+2d}` | `DL.quad` | `quad_zero` | `quad_defect`: `4d` |
| loose quad (two dominoes) `{A, B+d | A+d, B}` | `DL.loose` | `loose_zero` | `loose_defect`: `A − B + 2d` |

### 5.2 Parameters (definitions)

`DL.sig` (σ, least odd `> N/4`), `DL.tau` (τ, greatest odd `≤ N/2`), `DL.pD` (gadget root `p`,
from `⌊√(87N/128)⌋`), `DL.gad` (`[n ≡ 1 mod 4]`), `DL.leff` (effective column length),
`DL.mD` (`m`, number of odd effective lengths), `DL.FD`, `DL.HD` (lengths `≡ 1`, `≡ 2 mod 4`),
`DL.cD` (`c = ⌊N/32⌋`), `DL.aD` (`a = m − c`), `DL.x0`, `DL.xi`, `DL.x1`, `DL.hole`, `DL.eD`.

### 5.3 Pieces (definitions)

`DL.triples` (A-run), `DL.fives`, `DL.ctrs` / `DL.ctrsSw` (C-run, parity switch at `j = 0`),
`DL.sixes`, `DL.coins` (coins of defect 1, 2, 4), `DL.runs` (free runs `(lo, hi, step)`),
`DL.runQuads`, `DL.runJunk`, `DL.runSpare`, `DL.pairUp`, `DL.looses`, `DL.quads`, `DL.allq`
(all 4-groups), `DL.junkRaw` (column-1 singletons), `DL.demandOf` (column demand by effective
length), `DL.qNeed` (4-groups needed by columns `k ≥ 3`), `DL.atoms`, `DL.junk1`,
`DL.DPartition`, `DL.designL0`, `DL.needSw`, **`DL.designL n`** (the partition), `DL.dSizes`.
`DL.toPart` (`Final.lean`) converts to `PO.Partition`; `DL.levelsL` (`Final.lean`): coin levels
8, 16 and `c − 1` C-triples of size `4c`.

### 5.4 The `PartitionOK` fields for `designL n` (`n ≥ 4096`)

| Field | Mathematical content | Lean | File | Status |
|---|---|---|---|---|
| zero | every group is zero-sum | `DL.designL_zero` | DesignL.lean | LEAN |
| len (columns `k ≥ 3`) | demands fill each column, gadget cell counted | `DL.designL_len_cols` | DesignL.lean | LEAN |
| ghost | `p ∈ colKeys`, `N < 4p²`, `p² ≤ N` | `DL.designL_ghost` | DesignL.lean | LEAN |
| bank1/2/4 | defects 1, 2 and at least one 4 occur | `DL.designL_bank` | DesignL.lean | LEAN |
| lvDistinct | level values 8, 16, `4c` distinct | `DL.designL_lvDistinct` | DesignL.lean | LEAN |
| bankLv | enough coins at each level | `DL.designL_bankLv` | DesignL.lean | LEAN |
| parity | total defect even (after the switch) | `DL.designL_parity` | DesignL.lean | LEAN |
| sizesMatch | group sizes = demanded sizes, as multisets | `DL.designL_sizesMatch` (uses `BD.designL_demand_perm`, `BD.designL_ineqs_D`) | Final.lean, Demand.lean | LEAN (conditional on `quadSupply`) |
| len (column 1) | junk fills column 1 | `DL.designL_len1` (from cover + sizesMatch); `DL.junk1_length` (direct count, used by Glue) | Final.lean, Glue.lean | LEAN (conditional on cover, sizesMatch) / LEAN |
| chain | the coin levels form a chain from `4m + 4` | `DL.designL_chain_of_slack` (uses `BD.designL_K'`) | Final.lean, Demand.lean | LEAN (conditional on `slack`) |
| maxBound | every defect ≤ total coin value | `DL.designL_maxBound` | Final.lean | LEAN (conditional on len1, sizesMatch, cover) |
| cover | the exponents used are exactly `expList` | via `CV.cover_of_surj_partition` and `DL.designL_surj` | Cover.lean, Glue.lean | LEAN (conditional on IntervalsSpec, RunCutSpec, CountSpec) |
| all fields | `PartitionOK n (toPart (designL n)) 1 (levelsL n)` | `DL.designL_partitionOK (h : DesignLOpen n)` | Final.lean | LEAN (conditional on `DesignLOpen n`) |

`DL.DesignLOpen n` (Final.lean) has three fields: `quadSupply : qNeed n ≤ (allq n).length`,
`slack : 4 · ((allq n).length − qNeed n) ≤ colLen n 1`, `cover`.

Counting background (`BinaryDesign/Demand.lean`, `BD`, all LEAN): census of column lengths
(`BD.designL_counts`, `BD.designL_counts_D`), the inequalities `BD.designL_ineqs_D`
(`c ≤ m`, `F ≤ a`, and five more linear bounds in `N`), the demand multiset
`BD.designL_demand_perm`, the 8-coin count `BD.K8` and `BD.designL_K'`.

## 6. The three specifications and the glue — `BinaryDesign/Spec.lean`, `Count.lean`, `Intervals.lean`, `RunCut.lean`, `Glue.lean`

| Paper statement | Spec (def, `Spec.lean`) | Proof | File | Status |
|---|---|---|---|---|
| **Count** (PROOF.md Lemma 3): the runs supply enough 4-groups, and the unused ones plus the raw junk fill column 1 exactly: `qNeed ≤ #allq` and `start1 + #junkRaw + 4(#allq − qNeed) = L₁`. | `DL.CountSpec n` | `DL.designL_count : ∀ n, 4096 ≤ n → CountSpec n` (expected name) | `BinaryDesign/Count.lean` | LEAN (`BinaryDesign/Count.lean`) |
| **Intervals** (PROOF.md Lemma 2): every exponent (`IsExp n x`: `x ≤ N` odd with `n < 2x`, or `x ≡ 2 mod 4` with `n < x`, or the junk `1`; not `p²`) lies in an atom, a coin, a free run, or is the hole, the junk `1` or a gadget exponent `e`, `2e`. | `DL.IntervalsSpec n` (with `DL.IsExp`, `DL.gExps`, `DL.InRun`) | `DL.designL_intervals (n) (hn : 4096 ≤ n) : IntervalsSpec n` | `BinaryDesign/Intervals.lean` (lemmas on runs/chain lines in `IntervalsA.lean`) | LEAN (commit 7913423) |
| **RunCut**: every element of a free run is in a block quad, a loose quad or the raw junk. | `DL.RunCutSpec n` | `DL.designL_runCut (n) (_ : 4096 ≤ n) : RunCutSpec n` | `BinaryDesign/RunCut.lean` | LEAN |
| Surjectivity: under Intervals and RunCut every exponent lies in the partition. | — | `DL.designL_surj` | `BinaryDesign/Glue.lean` | LEAN (conditional on IntervalsSpec, RunCutSpec) |
| **Glue:** Count, Intervals, RunCut ⇒ `DesignLOpen n`. | — | `DL.designL_open_of_specs (n) (hn) (hC) (hI) (hR) : DesignLOpen n` | `BinaryDesign/Glue.lean` | LEAN (conditional on the three specs) |
| Count + Intervals for all `n ≥ 4096` ⇒ `BinaryTheorem`. | — | `DL.binary_of_specs` | `BinaryDesign/Glue.lean` | LEAN (conditional on CountSpec, IntervalsSpec) |

## 7. Intended closing file `BinaryDesign/Main.lean` (not yet written)

```lean
import BinaryDesign.Glue
import BinaryDesign.Count
import BinaryDesign.Intervals

namespace PowerProducts.DesignL
open PowerProducts.BinaryObligations

/-- **The binary theorem**: every `n ≥ 4096` has a solution (binary design, Design L). -/
theorem binaryTheorem : BinaryTheorem := binary_of_specs designL_count designL_intervals

end PowerProducts.DesignL

#print axioms PowerProducts.DesignL.binaryTheorem
```

and in `PowerProductsBinary.lean` (adding `import BinaryDesign.Main`):

```lean
theorem power_products_binary : PowerProductConjecture :=
  power_products_of_binary DesignL.binaryTheorem
```

## 8. Open items (2026-12-19)

1. ~~`DL.designL_count`~~ — LEAN.
2. ~~`DL.designL_intervals`~~ — LEAN since 7913423.
3. ~~`BinaryDesign/Main.lean` and `PowerProducts.power_products_binary`~~ — LEAN.
4. ~~Compile check of `PowerProductsBinary.lean`~~ — done 2026-12-20 01:05 UTC (`scripts/check_binary.sh --full`: ALL BINARY CHECKS PASSED).

No open items. Remaining step outside Lean: merge `exp/binary-final` into `master` after `scripts/check.sh`.

## Update log

- 2026-12-19: first version (FINAL agent).
- 2026-12-19 22:45: IntervalsSpec LEAN (`designL_intervals`); only CountSpec open.
- 2026-12-20 01:05 UTC: `power_products_binary` LEAN; full check passed (main session).
