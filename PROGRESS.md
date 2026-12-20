# PROGRESS — current snapshot

**Read this first.** Then `research/plan_review.md` (the plan in force) and the tail of
`RESEARCH_LOG.md`. Keep this file short and current; history belongs in the log.

_Last updated: 2026-12-06 (the conjecture is PROVEN in Lean: `power_products_proven`)._

**2026-12-20 · Beautiful proof.** [Paired fives](research/beautiful/PAIRED_FIVES.md)
is queued for M4 review after the independent simplification pass. OPEN.

## Status of the main conjecture

`PowerProductConjecture` (∀ n ≥ 3, `Nonempty (Solution n)`): **PROVEN in Lean (2026-12-06).**

`PowerProducts.power_products_proven : PowerProductConjecture` (`PowerProductsFinal.lean`, Lake
library `PowerProductsFinal`) combines `solution_of_le_5397` (per-n certificates, `Certs/UpTo.lean`,
from `cert/finite-range`) with `power_products_ge_5398`. Clean build from a fresh clone of the audited
commit `5ba90de`: `lake build PowerProductsFinal` 2 h 11 min on 4 cores; `scripts/check_final.sh`,
`scripts/check.sh` and `scripts/check_certs.sh` all pass; transitive axioms propext,
Classical.choice, Quot.sound only; `PowerProducts.lean` unchanged (SHA256SUMS). See
**`FINAL_PROOF.md`**. Everything below is the history of how the pieces were obtained.

**General threshold now 5398, Lean-certified (2026-12-06): `power_products_ge_5398 : ∀ n ≥ 5398,
Nonempty (Solution n)` is PROVEN in Lean** (`PowerProducts/W1.lean`, modules `PowerProducts/W1/*.lean`;
W1 route for 5398 ≤ n < 6698, M4 stage 1 above; axioms propext, Classical.choice, Quot.sound only;
`scripts/check.sh` passes). With `solution_of_le_1000`, **the only gap left is 1000 < n < 5398**.
Threshold history: 2⁵⁶ + 10⁶ (M1) → 2⁵⁶ + 42000 → 8462 (M3) → 6698 (M4 stage 1) → 5398 (W1).
`power_products_ge_8462` (M3.lean) and `power_products_ge_6698` (M4.lean) stay in the library as
regression baselines.

**Milestone M3 reached 2026-12-06: `power_products_ge_8462 : ∀ n ≥ 8462, Nonempty (Solution n)` is
PROVEN in Lean** (`PowerProducts/M3.lean`; construction M3, `research/m3_proof.md`, audited;
axioms propext, Classical.choice, Quot.sound only; `scripts/check.sh` passes). Together with
`solution_of_le_1000`, **the only gap left for the full conjecture is 1000 < n < 8462**, to be closed
by per-n Lean certificates (branch `cert/finite-range`, `research/local_agent_cert_prompt.md`) and a
final `Main.lean` combining the three ranges.

**Milestone M1 reached 2026-12-05: `power_products_large : ∃ N₀, ∀ n ≥ N₀, Nonempty (Solution n)`
is PROVEN in Lean** (`PowerProducts/Large.lean`; axioms propext, Classical.choice, Quot.sound only;
`scripts/check.sh` passes), with the explicit threshold **`power_products_ge : ∀ n ≥ 2⁵⁶ + 42000`**
(≈ 7.2·10¹⁶). The infinite case is settled formally. Remaining: the finite range 3 ≤ n < 2⁵⁶ + 42000
(Lean-certified today: n ≤ 1000), by lowering the threshold and/or uniform constructions.

Milestone reached 2026-12-05: a **computer-assisted proof** (Python-checked, not Lean) covers every
n ≥ 3. That is Lean certificates for n ≤ 1000, exact sweeps for 1000..77169 and the lemmas of
`research/proof_draft.md` from 77170. An independent end-to-end review found no bug
(`research/scratch/AUDIT_proof.md`). **The owner requires a full Lean proof**; the plan in force
is `research/plan_full_lean.md`.

## Established

| Result | Status | Where |
|---|---|---|
| Specification compiles on Lean 4.36.0; checksum recorded | verified | `PowerProducts.lean`, `SHA256SUMS` |
| `Nonempty (Solution n)` for n = 3, 4, 5, 6 | PROVEN (kernel `decide`, no axioms) | `PowerProducts.lean` |
| `Nonempty (Solution n)` for n = 7..40 | PROVEN (kernel `decide`, no axioms; < 1 s each) | `PowerProducts/Certificates/` |
| **`solution_of_le_1000`: ∀ n, 3 ≤ n ≤ 1000 → `Nonempty (Solution n)`** (n = 86 from the H1 model, found on `exp/n86-diagnosis`; the rest cube construction) | PROVEN (standard axioms; kernel `decide` on stored solutions) | `PowerProducts/Certificates/Range.lean`, `Stored/`, `scripts/stored_lean.py` |
| Lemma H (an interval with holes ≥ 7 apart, inside [lo + 3, hi − 3], size ≡ 0 mod 4 and an even number of odd elements, is a disjoint union of additive squares) | PROVEN (standard axioms) | `PowerProducts/Holes.lean` |
| Lemma C (complete multisets: every target of the right parity with |t| ≤ sum is a signed sum; the 1 / P blocks / s_P ≥ max − 1 criterion) Lemma R (signed-greedy residual) and Lemma Z* (the four basis directions absorb any defect within bounds and of the right parity) of the balance step | PROVEN (standard axioms) | `PowerProducts/Complete.lean` |
| Φ(x) (7-rough count): period 210 (+48), exact error bound |Φ(t) − 8t/35| ≤ 53/35 (`roughCount_bound`, sharp) | PROVEN (standard axioms) | `PowerProducts/Rough.lean` |
| T0-min ratio bounds for t ≥ 10⁵ (each parity: one element in (t, 1.1023t], two in (t, 1.2003t]) — Lemma D input | PROVEN (standard axioms; ×9 / ×4 lift + kernel-checked chain) | `PowerProducts/T0Ratio.lean` |
| Designs: valid items (prodPow lhs · smooth dl = prodPow rhs · smooth dr) with equal total defect and a permutation of 1..2n give `Solution n`; square gadgets are valid items; decidable certificate form `solution_of_sqCert` | PROVEN (standard axioms) | `PowerProducts/Design.lean`, `scripts/square_lean.py` |
| Smooth–rough decomposition x = val(v)·k (k coprime to 210): existence and uniqueness; the hybrid tiling (49 fixed tiles + T0 {s,2s,3s,6s}, s > 1000): every smooth vector lies in exactly one tile (`mem_tileOf`, `tileOf_of_mem`), tiles satisfy t1+t4 = t2+t3, increasing cells, max ≤ 6·min (`tileOf_good`) | PROVEN (standard axioms; fixed part kernel-checked) | `PowerProducts/Tiling.lean` |
| Gadgets: x = val(sv x)·rough x; gadget (tileOf(sv x), rough x); x ≤ cellMax x ≤ 6x; cells of a gadget share it (base set is a union of gadgets); (B2) non-base x ≤ A ⇒ A < 6x; fiber count #{x ≤ A : sv x = v} = Φ(A/val v); capacity lower bound G(A) ≥ Σ_{v∈L} Φ(A/val v) | PROVEN (standard axioms) | `PowerProducts/Gadget.lean` |
| Lemma 0: the four cores (n mod 4) are balanced for every N ≥ 20 (`core_balanced`, symbolic in N); closed-form Φ for kernel use (`roughCountFast_eq`) | PROVEN (standard axioms) | `PowerProducts/Core.lean`, `PowerProducts/Rough.lean` |
| Base selection: core gadgets excluded; `gcount r A` (non-core gadgets with max ≤ A) grows by ≤ 1 per step and is unbounded; `selA r G` (least A with ≥ G) has `gcount = G` exactly; `|baseSet r A| = 4·gcount r A` | PROVEN (standard axioms) | `PowerProducts/Base.lean` |
| 7-rough sequence ρ(i) = 210⌊i/48⌋ + RES[i mod 48]: coprime, Φ(ρ(i)) = i+1, every rough number is some ρ(i), ρ(i+48) = ρ(i)+210, gaps ∈ {2,4,6,8,10} | PROVEN (standard axioms; residues kernel-checked) | `PowerProducts/RoughSeq.lean` |
| (B1) class structure: x ≤ A is a non-base iff its rough index lies in [Φ(A/max τ), Φ(A/s)) (`nonbase_iff_index`); for rough k: k ≤ y ↔ Φ(k) ≤ Φ(y) | PROVEN (standard axioms) | `PowerProducts/Classes.lean` |
| **`power_products_ge`: ∀ n ≥ 2⁵⁶ + 42000, `Nonempty (Solution n)`; `power_products_large`** (construction M1) | PROVEN (standard axioms) | `PowerProducts/Large.lean`, `research/asymptotic_proof.md` |
| M3 pieces: `gap_pairing`, `gap_pairing_bound` (sorted even list → equal-gap squares + ≤ 1 leftover pair per gap, ordered hulls); `twinless_count_bound`, `hull_packing`, `two_mul_sqrt_le`, `complete_append_of_le`, `exists_signs_append_of_le` | PROVEN (standard axioms) | `PowerProducts/GapPairing.lean`, `PowerProducts/Twinless.lean` |
| Node X `xSpec : M3I.XSpec` (exponent partition M3: ladder cut-off, gap pairing with clause 6, windows, twinless count ≤ Σk_g + 18) | PROVEN (standard axioms) | `PowerProducts/ExpPartitionM3.lean` |
| Node Z `lemmaZ_m3 : M3I.ZSpec` (balance: Lemma 11 signs with C1 = 11, absorber, twin pairs, targets); **`power_products_ge_8462`** | PROVEN (standard axioms) | `PowerProducts/LemmaZM3.lean`, `PowerProducts/M3.lean` |
| **Layout for M3 from n ≥ 8462: `layout_low (n) (hn : 8462 ≤ n)`** — one existential with `16122 ≤ A`, exact identity `2n − coreJ r + 4·coreT r = 8·gadgetCount A`, `RoomOK A (2n − coreJ r)`, `100000·(2n − coreJ r) ≤ 107346·A + 34200000`, and `layout`'s conclusion without `103A ≤ 100(N − j)`; ingredients `layout_m3`, `gcount_add_coreT`, `gcount_upper`, `hi_upper`, `gadgetCount_eq_gcF` (exact count for A ≤ 40000, 99 tops), `room_all` (44 grid intervals on [16122, 40000], `gcount_linear` above), `A_ge_of_count` | PROVEN (standard axioms) | `PowerProducts/LayoutLow.lean` |
| M3 twinless count, lag and exact variants: `LagWindow`, `lag_twinless_bound`, `lag_twinless_bound_int`, `lagWindow_D` (D_g, g = 1..10; tables by `table_D`), `exact_twinless_bound`, `twinless_D_exact`; odd-key subadditivity `card_oddKeys_flatten_le`, `length_eq_card_oddKeys` | PROVEN (standard axioms) | `PowerProducts/TwinlessLag.lean` |
| M3 paper proof: all n ≥ 8462 (A ≥ 16122) | CONJECTURED (paper proof, numerically CHECKED for A ≤ 400000; **audited 2026-12-06: no fatal error, 237/237 independent end-to-end checks in [8462, 60000], n₀ = 8462 reproduced; repaired for R1–R11**; layout facts PROVEN, `layout_low`) | `research/m3_proof.md` (section "Changes after audit"), `research/audit_m3/findings.md` |
| **M3 Lean interfaces** (`PowerProducts.M3I`): a `Spec` (Prop) per node (`LayoutM3eSpec`, `LadderSpec`, `WindowSpec`, `TargetSpec`, `XSpec`, `TwinLowSpec`, `TwinHighSpec`, `TwinSpec`, `ZSpec`; `NumSpec` proven) and the composition **`m3_of_specs : LayoutM3eSpec → XSpec → TwinSpec → ZSpec → ∀ n ≥ 8462, Nonempty (Solution n)`** | composition PROVEN (standard axioms), in the library; L0+E, W, T, N, G-T, F-(T) discharged (rows below); **remaining nodes: only X (`XSpec`) and Z (`ZSpec`)**: `m3_of_xz : XSpec → ZSpec → ∀ n ≥ 8462, Nonempty (Solution n)` (`M3Specs.lean`). `LadderSpec` restricted to NEED > 12179 (2026-12-06; false for this design at NEED = 12179, unused there) | `PowerProducts/M3Interfaces.lean`, `research/m3_proof.md` §6 |
| M3 node L0+E: `layout_m3x` (layout with swap structure, R1), `layout_m3e` (+ node E facts), `expList_facts` (Lemmas 1, 2, 3, 3′), `sorted_gaps` (Lemma 3 for a sorted enumeration); `layoutM3eSpec : M3I.LayoutM3eSpec` | PROVEN (standard axioms) | `PowerProducts/LayoutM3.lean`, `PowerProducts/M3Specs.lean` |
| M3 nodes W, T: windows (35 double + 10 odd, kernel-checked), `patch_lemma` (leftover pairs + patch of 108 covered by squares; worst case 108 at gaps [1..9, 19], 2816 configurations, `cfg_all`), target table (310, 221, 105, 93) over the 45 non-AB types (`target_bound_ty`, `tgt_table`); `windowSpec : M3I.WindowSpec`, `targetSpec : M3I.TargetSpec` | PROVEN (standard axioms) | `PowerProducts/WindowsTargets.lean`, `PowerProducts/M3Specs.lean` |
| M3 node N (ladder, Lemmas 4–5, R7): `coreLad_at`, `nest_step` (Lemma 4), `ladder_exists` (Lemma 5; invariant c ≡ 0 mod 4, 476 ≤ c, 12179 + 119(c − 476) ≤ S replaces the regime table), `ladder_exists_mono` (R7), `ladderSpec : M3I.LadderSpec` (NEED > 12179) | PROVEN (standard axioms) | `PowerProducts/Ladder.lean`, `PowerProducts/M3Specs.lean` |
| M3 nodes G-T and F-(T): `twinLowSpec` ((T) on [16122, 16817], exact greedy K_g, 4 intervals, margins 0, 0, 0, 7), `twinHighSpec` ((T) for A ≥ 16818: closed form linear in A via (k − u_g)² ≥ 0, no square roots; exact interval [16818, 16899], `linarith` from 16900), `twinSpec : M3I.TwinSpec` | PROVEN (standard axioms) | `PowerProducts/TwinGrid.lean` |
| Basic library: `prodPow` algebra (append, perm, `= List.prod`), `isPermOfRange_iff` (↔ `List.Perm` of `range' 1 m`), `Solution.ofPerm`, `Solution.swap`, `Solution.length` | PROVEN (standard axioms only) | `PowerProducts/Basic.lean` |
| Cube gadget: multiplicative 3-cube of bases + additive 3-cube of exponents, sides by parity, is balanced (`cube_balanced`); balanced gadgets combine (`prodPow_flatMap_balanced`) | PROVEN (propext only) | `PowerProducts/Cube.lean`, `research/cube_gadgets.md` |
| Cube-gadget construction (≈ 99% cubes + 32-number CP-SAT repair) solves n = 2000, 2200, …, 3400 | COMPUTATIONALLY VERIFIED | `scripts/cube_construct.py` |
| Lean certificates from cube constructions: `scripts/cube_lean.py N` emits `certified_n_N`; gadgets proved symbolically (`prodPow_cubesLhs_eq`), permutation by linear bitmask check (`isPermOfRange_of_fastPermCheck`); n = 200 in the library, n = 600..10000 in `research/scratch/big/` (2–8 s each) | PROVEN (standard axioms) for n = 200; scratch files kernel-checked | `PowerProducts/CubeCert.lean`, `research/lean_big_certificates.md` |
| H1-shaped (class zero-sum) solutions exist for n = 3..40 | COMPUTATIONALLY VERIFIED | `data/solutions_h1.json` |
| Supplied Python certifier finds solutions for n = 3..10 | COMPUTATIONALLY VERIFIED | `certify_power_products.py` |

## Plan in force

**`research/plan_full_lean.md`** (adopted 2026-12-05; full Lean certification is mandatory).
**Current milestone M1 (owner, 2026-12-05): Lean theorem for all sufficiently large n (N₀ explicit,
any size); finite range deferred. Design and Lean order: plan §5.**
**M1 proof (mathematics): `research/asymptotic_proof.md`, no computation needed, A₀ ≈ 3·10¹¹;
its §7 lists the Lean to-do pieces. Prototype `research/scratch/m1/construct_m1.py` verified.**
**M1 Lean foundations PROVEN: `QGadget` (quadruple gadgets, defect formula, `solution_of_QGs`
assembly), `Signs` (per-position signs from Lemma C), `Pairing` (consecutive pairing, grouping by
key/difference into squares), `Psi` (box bound on smooth numbers, polylog ≤ linear),
`Orient` (8 orientations of a square on a tile, `mkQG`), `Absorb` (Lemma Z absorber: signs for
the four basis coefficient lists ⇒ gadgets of total defect −R), `Chunks` (class chunk squares,
shape invariance chunk c vs c+96), `NearRough` (§3.2 greedy near rough cells, (S1)),
`Cancel` (exact cancellation of same-type gadget pairs with same-shape square pairs; X gadgets),
`TopInterval` (§3.4 complete: partner pairs and triples placed as holes, Lemma H with a count of
non-block squares, ≥ (hi−lo)/8 blocks), `AbsorbRich` (Lemma C wrapper for rich coefficient
lists; parity fix with 3 absorber flips + the odd-weight X gadget), `Rows` (§3.3: rows of the
rough class minus O paired and grouped into squares; ≤ |O|+1 leftover pairs, ≤ #rows T cells,
#210-squares ≥ (|R| − #rows − 3|O| − 2)/4), `ClassDecomp` (non-base numbers ≤ A = disjoint union
of class runs s·ρ_i, i ∈ [Φ(A/m_s), Φ(A/s)), over ≤ (log₂A+1)⁴ smooth s), `RunChunks` (a class run
with deletions D = chunk squares of shape (s·g, 210s) + ≤ 95(|D|+1) leftovers), `AbsorbAll`
(Lemma Z steps 1, 3–5: singles X with blocks + odd-weight single + three absorber families with
≥ 210 blocks / K 210-squares per direction ⇒ gadgets of total defect 0, parity included),
`GadCounts`, `RoughRows`, `Layout` (Lemma B in full: for n ≥ 42000, core + gadgets + parity swap with
[1, 2n] ~ core ++ gadget cells ++ E, E = class runs \ Del ++ Add ++ (A, 2n − j] \ Del, #odd(E)
even, |E| = 4·#gadgets, N ≤ 2A + 26, 103A ≤ 100(N − j)), `LemmaZ` (§4 in full: gadgets with
types in Ty and squares Qreg ++ Qirr, with enough blocks, 210-squares, AB gadgets and a star pair,
⇒ valid QGs with Σ defZ = 0 using exactly those numbers).**
`ExpPartition` (Lemma E: the layout's E = chunk squares + blocks (Qreg, ≤ 5P+1 shapes) + rough-class
row squares and top non-blocks (Qirr), with 4|Qirr| ≤ |R| + 20000P, |R| ≤ 4·#210-squares + 2000P,
#blocks ≥ (N−j−A)/8 − 200, P = (log₂A+1)⁴).
`Large` (`power_products_large`, the assembly: layout → exp_partition → type counts → lemmaZ →
`solution_of_QGs`; all size conditions by `omega` from 10⁹P ≤ A and Φ bounds).
**M1 Lean assembly plan and remaining pieces: `research/m1_lean_plan.md`.**
**M1 audit (2026-12-05, `research/scratch/m1/AUDIT.md`): 4 BUG / 4 GAP / 6 NIT, all fixable,
construction sound; fixes being applied to `asymptotic_proof.md`.**
The older table of `research/plan_review.md` steps is kept in the log; steps 0a–8 are done or
superseded.

| WP | Step | Status | Owner / branch |
|---|---|---|---|
| 0 | `Main.lean` skeleton: final theorem from three ranges (conditional until done) | TODO | — |
| 1 | Design ⇒ `Solution n` (square gadgets, core, defect vector) | DONE: `Design.lean` (`solution_of_items`, `solution_of_sqCert`); n = 3000 certificate checks in 6.5 s | `ccr-3f092685-h6ymcu` |
| 2 | Bases: tiling exact cover, Φ table and the 53/35 bound, T0 ratios, capacity | IN PROGRESS: Φ bound, T0 ratios, smooth–rough decomposition, tiling exact cover PROVEN; next: gadgets, base set, capacity | `ccr-3f092685-h6ymcu` |
| 3 | Exponent partition: period tables, Lemma D, P, E1 counting (H done) | IN PROGRESS: ρ / RES / gap set PROVEN; T0 ratios PROVEN | — |
| 4 | Balance: D'Hondt, Lemma N, W, parity rank, Z counting (C, R, Z* done) | TODO | — |
| 5 | Lean interval checker + analytic tail | TODO | — |
| 6 | Finite range 1000 < n < N₀ | TODO (needs R1) | — |
| R1 | Threshold reduction (critical path; see plan §2) | TODO | `ccr-3f092685-h6ymcu` |

When you take a step, write your branch name in the last column, commit and push **before**
doing the work, so a concurrent agent does not duplicate it.

## Next action

**Proof map: `research/proof_outline.md`** (ranges, lemmas (B), (E), (Z) with status).

**Main line: the square architecture, now fully solver-free** (`research/square_architecture.md`,
section "Solver-free construction"; OPEN_QUESTIONS #00). One square gadget per (tile, column);
the gadget identity and the defect calculus are PROVEN (`PowerProducts/Square.lean`). The
construction `research/scratch/explicit_construct.py` uses only explicit rules (hybrid tiling,
fixed cores per n mod 4, greedy local exponent squares, a balance rule) and is COMPUTATIONALLY
VERIFIED on every n tested from 1000 up (sweep log: `data/explicit/sweep_greedy.log`).

The proof for all n reduces to three lemmas (details and status in the blueprint):
1. **(E″) square partition** — class scheme, proof variant; all steps explicit. (E1) partners:
   exact per-n scan (robust to the parity swap) DONE on [60000, 1.2·10⁶]: holds for every n from
   77170 (last failure 77169; final slack 198); interval
   check to A = 10¹²; analytic tail beyond. Lemma H and the |T| < 8 fallback are PROVEN (paper).
2. **(Z) balance** — `clean_balance.assign_proof` (one-basis orientation BUG fixed 2026-12-05,
   see `research/scratch/AUDIT_checkers.md`); per-n checker `z_check.py` (fixed checkers: holds for every n
   from 70030 up to the scan front; last failure 70029); interval checker `grid_check.py`; `tail_check.py`.
3. **(B) capacity** — exact to 10⁶, analytic beyond (independent audit: sound, C exact, Φ error 53/35).
OPEN: let the Z scan finish to 1.2·10⁶ (E1 scan done; grid rerun: 4477 intervals, 0 fails); the
class sweep must reach n = 77169; independent re-check of Lemma P (Pd); then merge to master. Draft proof text:
`research/proof_draft.md`.
Then join to computation: n ≤ 1000 by certificates; the middle range by the explicit
construction (fast; ideally a fast checker of the lemma hypotheses rather than full big-integer
verification).

Background: the cube sweep (`scripts/sweep_and_push.sh`) extends stored certificates beyond
1000; run `scripts/stored_lean.py --max M` + `scripts/check.sh` when a contiguous block is done.
Older cube-architecture notes: `research/cube_gadgets.md`.

### n = 86 — RESOLVED on `exp/n86-diagnosis` (H1 model solution; certified in `solution_of_le_400`)

Claimed by an independent agent (not the sweep runner). `n = 86` is the only value in 41..225
with no stored solution, and unlike the other failures in `data/cube_sweep.csv` (176, 206, 207,
212, 213, 217, 218 — all ≥ 60 s, i.e. the repair timeout) it fails in **0.0 s**, so it is a
structural rejection rather than a search budget issue.

Work in progress on `exp/n86-diagnosis`:
- reproduce the instant failure and identify the exact rejection point in `cube_construct.py`;
- test the parity hypothesis (total v₂ / v₃ of the reserve must be even) against n = 86;
- search for a verified solution for n = 86 by other means (direct CP-SAT model, H1 model, or a
  cube construction with a different reserve / repair), and store it as
  `data/cube_solutions/n00086.json.gz` only after exact verification.

Findings will be appended to `RESEARCH_LOG.md` in the commit that lands them. Do not restart a
sweep over 86 in the meantime.

## Blockers

None.

## Latest relevant commit

See `git log -1 master`. This file is updated in the same commit as the work it describes.

## M4 / W1 handoff (2026-12-06, session credits nearly exhausted)

Goal: lower the general Lean threshold below 8462. M3 (`power_products_ge_8462`) stays the
verified fallback. **Stage 1 is on `master` since 2026-12-06: `power_products_ge_6698`
(`PowerProducts/M4.lean`, from `m4/lean` a1fa62b).** **W1 is on `master` since 2026-12-06:
`power_products_ge_5398` (`PowerProducts/W1.lean`, from `m4/structure` 4e49d07); the rows below are
DONE for the 5398 route** (room 457 at A₀ = 10332; the 5214 / 3198 routes remain open further work).

| Node | Branch / files | State |
|------|----------------|-------|
| W1 composition, room 412 route | `m4/structure`, research/m4/structure/lean/W1Closed.lean (`w1_5214`, `w1_5214_m3table`) | DONE (W1Final, in library as PowerProducts/W1/) |
| Layout `LayoutW 5214 10010 412`, `LayoutW 3198 6180 210` | `w0/layout`, research/m4/w0/layout/LayoutW1.lean | proven (both sharp); `LayoutW 5398 10332 457` DONE in library |
| LadPick (ladder; pool form wanted, A₀ = 10010 first) | `w0/absorber` (H3) | DONE (`ladPickU_33`, pool_ladder_A9) |
| TwinCountQ (premise twinlessNB Rest + 91 ≤ |Rest|) + LemmaZ4 (ZSpecW twQ) | `m4/lean`, research/m4/lean/ (tb_check.py: TB(10010) = 470) | DONE (`M4W.twinCountQ`, `lemmaZ_q_m3`) |
| TwinCountQ premise from gadget count over A ∈ [10010, 16121] | `m4/structure` | DONE for the 5398 route (`numWU_q`) |
| Fill below A for room 210 (n ≥ 3198) | `m4/structure`, plan in w0_proof.md §11 | Lean steps 1–3 started |
| Greedy X lemma (H2) | `w0/lean-small` | lower priority |

Numbers: (T) for W1 at A₀ = 10010 holds when TB + LB ≤ 721 (constant form); TB(10010) = 470, so
LB ≤ 251; real ladders use ≤ 45. Each branch's STATUS.md says what is proven and the next step.
Once all nodes close: integrate into `PowerProducts/` and prove `power_products_ge_5214`; run
`scripts/check.sh`; audit; lower the certificate target in research/local_agent_cert_prompt.md.

## Final integration (done, 2026-12-06)

Branch `integrate/final`: master 825cfca + `cert/finite-range` 68e38cf (merge cb8a8d2) + the final
module and `scripts/check_final.sh` (0dcbde0) + two name-clash fixes (9cf062a, 5ba90de:
`Certs/Decode.lean`'s `rough` renamed to `certDecodeRough7`; unused `Certs/W0_3000.lean` removed).
A first clean build of 0dcbde0 compiled every dependency but failed at the final import with the
`rough` clash; the clean build of 5ba90de passed. Merged to master. Possible next research (not
needed for the proof): lower the general threshold further (W1 room 446, 210 route from n ≥ 3198),
shrink or speed up the certificates.
