# W0 / W1: proof plan, interfaces and status (lead document)

_Owner of this file: `m4/structure`. Started 2026-12-06. Labels: PROVEN (Lean, file named),
PAPER, CHECKED (computation, script named), CONJ, OPEN. Experimental basis: `report.md`
(W0 solves every n in [610, END], END in STATUS.md)._

## 0. Key observation: the M3 back end is already generic

`PowerProducts/M3Interfaces.lean` splits M3 into specs, and **`ZSpec` (PROVEN as `lemmaZ_m3`)
does not mention A, the top interval or where squares lie.** Its hypotheses are only:

* all squares `SqN`; `blk0` a block; `Lad` squares have p = 1 (`q.2.1 = q.1 + 1`), |Lad| ≥ 33,
  `1 :: Lad.map sqQ` complete, Σ Q ≥ 310; `Fill`: ≥ 50 blocks;
* `Rest`: 1 ≤ p ≤ 20, q ≤ Σ_Lad Q + 1, at most one square with p > 10;
* counts: |gads| = 1 + |Lad| + |Fill| + |Rest|, ≥ 2 star gadgets, #AB1 ≥ 221, #AB2 ≥ 105,
  #AB3 ≥ 93, and **twinlessNB Rest + |Lad| + 5 ≤ #AB1 + #AB2 + #AB3**.

A rung square of the M3 ladder is just "two gap-1 pairs at distance Q": nothing in ZSpec asks
them to be contiguous or in the top interval, and Fill blocks may be *any* four consecutive
integers of E. So W1 below reuses ZSpec, `solution_of_QGs`, `gads_tile_count`, the core and the
layout verbatim; what is new is an exponent-partition spec `XSpecW` and the layout facts for
smaller A.

## 1. Statement (target)

**Theorem W1.** For every n ≥ n₁ there is a solution, where n₁ is fixed in §5
(phase 1: n₁ ≈ 3900 with ZSpec unchanged; phase 2: n₁ ≈ 1000–2000 with ZSpec′).
Final Lean target: `w1_of_specs : LayoutLowW → XSpecW → ZSpec(′) → ∀ n ≥ n₁, Nonempty (Solution n)`,
then `Main` = `solution_of_le_1000` ∪ per-n certificates on (1000, n₁) ∪ W1 (∪ M3 as fallback).

## 2. Construction W1 (W0 made provable)

Input: `layout n` (M3 bases, core, E with `EFacts`; unchanged).
1. **Exponent squares (owner H1, `w0/twins`).** A partition of E into squares with
   twins by construction (periodic chunks; gap squares only where needed; blocks in the dense
   region). Output must meet interface I1 (§3).
2. **Fill (owner: this file).** 50 blocks taken from the blocks of step 1 (natural blocks below A:
   70 at n = 1000, 131 at 2000, 248 at 4000; plus top-interval blocks; CHECKED
   `blocks_stats.py`). Needs from I1 a provable lower bound #blocks ≥ 50 + 1 (+ blk0).
3. **Floating ladder (owner H3, `w0/absorber`).** Collect the gap-1 pairs of all squares of shape
   (1, Q) from step 1 (any such square is two gap-1 pairs); re-match a subset of them into rung
   squares (1, Q_i) with Q_i ≤ 1 + 1 + Σ_{j<i} Q_j, |Lad| ≥ 33, Σ Q ≥ NEED := max q over Rest
   (or ≥ hi − ⌈A/6⌉ as a uniform bound); re-match the remaining gap-1 pairs consecutively (their
   squares go to Rest, p = 1). Interface I3.
   Data: gap-1 pairs below A have spacing ≤ 35 in (A/2, A] and ≤ 106 in (A/3, A/2] (n ≤ 8000),
   so rungs with any Q up to ≈ 2A/3 within ±35 exist; Σ Q ≥ A needs only a few rungs of size A/2.
4. **Parity of gap groups (owner H2, `w0/lean-small`).** Only if step 1 still leaves gap pairs:
   either M3 windows (`WindowSpec`, PROVEN; 108 top cells) or a guaranteed local re-pairing
   lemma. Interface I2b.
5. **Balance: `lemmaZ_m3` (PROVEN)**; phase 2 replaces its target table (221, 105, 93) by the greedy
   X-sign bound (owner H2, interface I2a).

## 3. Interfaces the helpers' results must meet

**I1 (H1: exponent partition).** For all A in the target range and E with `EFacts A hi Del E Atop kh`
(+ `E.Nodup`, `|E| ≡ 0 mod 4`, #odd(E) even): a list SQ of `SqN` squares with
`(SQ.flatMap sqList).Perm E`, such that
* (a) every square has 1 ≤ p ≤ 20 and at most one has p > 10 (needed by ZSpec; p goes to the
  e2/d5/d7 directions);
* (b) **twinlessNB SQ ≤ T_W(A)** with T_W explicit and provable (target: O(#classes), e.g.
  ≤ 0.03·A + c at A ≈ 2000–8000; must satisfy (T_W) of §5);
* (c) **#blocks(SQ) ≥ b_W(A)** and **the multiset of gap-1 pairs inside squares of shape (1, Q)**
  satisfies the density hypothesis of I3 (state it as: for each window of the form
  [Atop − L, Atop − L/2], 64 ≤ L ≤ 2A/3, at least one gap-1 pair; and ≥ 70 gap-1 pairs in
  (A/2, A]);
* (d) q ≤ hi − ⌈A/6⌉ for every square (automatic: all cells in [⌈A/6⌉, hi]).
Note: re-matching gap-1 pairs and removing blocks changes shapes; T_W must be proved for the
*final* Rest, or (simpler) H1 should prove (b) for SQ minus any set of blocks and with the gap-1
squares re-matched: twinlessNB counts non-block shapes, so H1 should bound the twinless count of
the non-gap-1 squares and treat the gap-1 squares as one category (Lemma 8 subadditivity:
the re-matched gap-1 rest has at most (its number of distinct Q) twinless).

**I2a (H2: greedy X signs).** A variant `ZSpec′` of `ZSpec` whose hypotheses
`221 ≤ #AB1, 105 ≤ #AB2, 93 ≤ #AB3` are replaced by `c₁ ≤ #AB1, c₂ ≤ #AB2, c₃ ≤ #AB3` with
(c₁, c₂, c₃) from the greedy bound (CHECKED estimate 44 for (e2, d5, d7) jointly,
`x_greedy.py 3d`), proved by modifying `plus_gadgets`/`absorb_m3` so X gadgets take signs ±.
Since S_d7 can also be raised by giving AB3 gadgets squares with min side ≥ 2, H2 may instead
state the condition as `|t_b| ≤ S_b` with S_b the actual sums.

**I2b (H2: parity fix).** Only needed if I1 leaves gap-paired leftovers. Generic statement:
given the leftover pairs (≤ 1 per gap value) and a set of cells available for re-pairing, the
cells are covered by squares with p ≤ 20, at most k new non-block shapes. If no uniform
local lemma exists, keep `WindowSpec` (108 top cells; fine for n ≳ 3000).

**I3 (H3: floating ladder / natural completeness).** Given a list P of disjoint gap-1 pairs
(y, y + 1) inside [⌈A/6⌉, hi] with the density hypothesis of I1(c), and NEED ≤ hi − ⌈A/6⌉:
a sublist of 2m pairs and their matching into squares `Lad` (p = 1) with |Lad| ≥ 33,
`Complete (1 :: Lad.map sqQ)`, NEED ≤ Σ Q, plus `blk0`; the other pairs of P matched into squares
with p = 1 (any rule). Alternative deliverable: a proof that the natural gap-1 squares
themselves (GapPairing rule) contain such a sublist.

**I4 — exact form (2026-12-06, `lean/W1Interfaces.lean`, `LayoutW n₁ A₀`).** For every n ≥ n₁:
∃ r A gads Del Add Atop kh with **A₀ ≤ A**, **A + 210 ≤ 2n − coreJ r** (= hi; the only room W1
needs: 108 window cells above Atop ≤ A + 100), `SWBlock r A Del Add Atop`,
`EFacts A hi Del (expList …) Atop kh`, `LayoutBody n r A gads Del Add` (unchanged M3 defs).
No `RoomOK`, no `100000·hi ≤ 107346·A + …`, no exact gadget-count identity. Ladder and Fill
need no top room (taken inside E). If the windows are later replaced by a window-free parity
lemma, the room condition drops to A + 100 < hi (already in `LayoutBody` as A + 200 < N − j).

**I4 (background — please assign): layout facts below 8462.** `LayoutM3eSpec` and `LowFacts`
are stated for n ≥ 8462 (`16122 ≤ A`, exact count certified to 40000 from 16122). W1 needs the
same conclusions (`LayoutBody`, `SWBlock`, `EFacts`) for n ≥ n₁: rerun the exact-count grid down
to A₀(n₁) and check which steps of `layout_m3e` use `16122 ≤ A` (most need only A > 400 or so).
This is a mechanical decide/grid job and on the critical path of every phase.

## 4. Lemma list, owners, status

| id | statement | owner | status |
|---|---|---|---|
| Z | `ZSpec` (balance, absorber, twins on non-AB pairs) | M3 | PROVEN (`lemmaZ_m3`) |
| Z′ | ZSpec with greedy X targets | H2 | OPEN |
| L | layout facts for n ≥ n₁ (I4) | unassigned | OPEN |
| X1 | exponent partition with twins by construction (I1) | H1 | OPEN |
| X2 | Fill: ≥ 51 blocks in SQ | H1 (count) / lead (extraction) | CHECKED data only |
| X3 | floating ladder (I3) | H3 | OPEN |
| X4 | parity fix (I2b) or windows | H2 / M3 `WindowSpec` | windows PROVEN |
| ZQ | ZSpec variant with zero-sum quads | levers agent / H2 (to assign) | OPEN (weak_sidon in scratch) |
| T | count: T_W(A) + |Lad| + 5 ≤ Φ₆ + Φ₁₀ + Φ₁₈ − 6 | lead, from H1's T_W | OPEN |
| G | targets: (221,105,93) ≤ (Φ₆,Φ₁₀,Φ₁₈) − 2 (phase 1) or I2a (phase 2) | lead | phase 1: arithmetic |
| M | composition `w1_of_specs` | lead | **PROVEN (scratch)** `lean/W1Interfaces.lean`, axioms standard |
| Z0 | `ZSpecW twinlessNB 221 105 93` (= ZSpec) | M3 | **PROVEN** `zSpecW_m3` |

Dependency map: L → (E facts) → X1 → {X2, X3, X4} → XSpecW; XSpecW + Z(′) + T + G → M.

## 5. Threshold arithmetic

* (G) with ZSpec unchanged: #AB3 ≥ Φ(A/18) − 2 ≥ 93 needs Φ(⌊A/18⌋) ≥ 95, i.e. A ≳ 7520,
  **n ≳ 3900**; #AB1 ≥ 221 needs A ≳ 5850. This is the phase-1 floor whatever X1 achieves.
* (T_W): Φ₆ + Φ₁₀ + Φ₁₈ − 6 ≈ 0.0737·A − 6 ≥ T_W(A) + |Lad| + 5, |Lad| ≈ 33–45. At A = 7520:
  supply ≈ 548, so **T_W(7520) ≤ ≈ 495** suffices for phase 1 (M3's √-bound gives ≈ 760: fails;
  true count ≈ 93). At A = 1925 (n = 1000): supply ≈ 136, so T_W ≤ ≈ 85 (true 48).
* Room: with Fill and Lad taken outside the top interval, the top interval only hosts the
  windows (≤ 108, only if gap leftovers remain) — fine for n ≳ 2500 (hi − A ≥ 150); below that
  X4 must be window-free.
* Phase 1 target: **n₁ = 3900** (needs L, X1 with T_W ≤ 495 at A ≈ 7500, X2, X3, windows, M).
  Phase 2 target: **n₁ ≈ 1000–1900** (adds Z′, window-free X4, T_W ≤ 85 at A ≈ 1925).


## 5a. Zero-sum quads (levers agent, `m4/research`) — evaluation for W1 (2026-12-06)

Quads: four twinless gap-g squares with q_a + q_b = q_c + q_d on two same-type non-AB pairs,
orientations (g, q_a), (g, q_b), (−g, −q_c), (−g, −q_d): defect (q_a + q_b − q_c − q_d)·u = 0.
After greedy extraction each gap family's remainder is weak-Sidon, q_i ≥ q_1 + ⌈i(i−1)/4⌉
(`weak_sidon`, Lean scratch on `m4/research`). With hull sums Σ(q + g + 1) ≤ s this gives
K′_g(s) ≈ (12 s)^{1/3} instead of √(2s). CHECKED (`quad_threshold.py`, residues for g ≥ 6
ignored, |Lad| = 45): supply − (Σ_g K′_g + 19 + |Lad| + 5) ≥ 0 from **A ≈ 6400 (n ≈ 3350)**;
margin −188 at A = 2000, −67 at 5000, +62 at 7500 (levers agent: A ≥ 6624 with exact nsq).

Consequences for W1:
* Phase 1 needs **no H1**: M3 gap pairing + quads + floating ladder (X3) + Fill (X2) + windows
  meets (T) from n ≈ 3350; the binding item is then (G) with ZSpec's table (n ≈ 3900).
  With the greedy X-sign lemma (Z′) the floor becomes (T)_quad: **n₁ ≈ 3400**. Room: only windows
  (108) in the top interval (hi − A ≈ 230 there): fine.
* New Lean item **ZQ**: a ZSpec variant whose non-AB cancellation accepts quads (capacity
  H = Σ_types ⌊NP_type/2⌋ pairs-of-pairs) and whose count condition is
  twinlessNB(Rest after quads) + |Lad| + 5 ≤ #AB. Owner: levers agent or H2 (please assign).
* Below n ≈ 3400 the √-bound is gone but the cube-root bound still exceeds supply by 3× at
  n ≈ 1000 (T′ ≈ 280 vs supply ≈ 135). H1 (twins by construction) is therefore
  **complementary, not obsolete**: its job becomes to shrink the population to which the Sidon
  bound applies (periodic chunks for the rough class and the classes below A/2, leaving gap
  squares only in a short/sparse part), and its T_W must beat the quad bound; target n₁ ≤ 2000.
* Revised phases: phase 1 = quads + ZQ + X2/X3 + windows + L (n₁ ≈ 3900, ≈ 3400 with Z′);
  phase 2 = H1 + Z′ + window-free parity (n₁ ≈ 1000–2000).

## 7. Lean status of the W1 skeleton (`lean/W1Interfaces.lean`, compiles, standard axioms)

* `w1_of_specs : LayoutW n₁ A₀ → XSpecW A₀ tw TB LB → NumW A₀ c₁ c₂ c₃ TB LB → ZSpecW tw c₁ c₂ c₃ →
  ∀ n ≥ n₁, Nonempty (Solution n)` — PROVEN (copy of `m3_of_specs`).
* `zSpecW_m3 : ZSpecW twinlessNB 221 105 93` — PROVEN (= `lemmaZ_m3`).
* `xSpecW_of : WindowSpec → ReshapeSpec A₀ tw TB LB → XSpecW A₀ tw TB LB` — PROVEN: gap pairing
  (`gp_aux`) of E ∩ [1, B] with **B = hi − 108**, M3 windows on the patch (B, hi], then one call of
  `ReshapeSpec`.
* `w1_of_parts : LayoutW → ReshapeSpec → NumW → ZSpecW → ∀ n ≥ n₁, …` — PROVEN.

**So W1 = four open nodes:**
1. `LayoutW n₁ A₀` (I4; layout agent `w0/layout`).
2. `ReshapeSpec A₀ tw TB LB` — the only new combinatorics. Input: `XP.GSet E L A hi Atop kh B SQ LP`
   (the M3 gap-pairing output with all its proven facts: `sq_bounds`, `lp_info`, hull
   disjointness per gap, clause 6, …), `B + 108 = hi`, the window squares `SQW` with their
   facts. Output: a re-cut of the cells of `SQ ++ SQW` into rung-0 block, floating ladder
   (`q.2.1 = q.1 + 1`, ≥ 33, `1 :: Q`'s complete, Σ Q ≥ 310 and ≥ every q of Rest − 1,
   |Lad| ≤ LB A), ≥ 50 Fill blocks, Rest (p ∈ [1, 20], ≤ 1 with p > 10), `tw Rest ≤ TB A`.
   Owners: floating ladder H3 (I3), Fill blocks H1/H3, twin count with quads Stage-1 agent; the
   lead assembles it. Suggested split: (a) `LadderFromPairs` (H3): from ≥ K gap-1 squares of SQ
   with a density hypothesis, build Lad, blk0 and re-matched gap-1 squares; (b) `FillFromBlocks`:
   ≥ 50 blocks among the rest; (c) `TwinCount`: tw of what remains ≤ TB A.
3. `NumW A₀ c₁ c₂ c₃ TB LB`: targets c_i + 2 ≤ Φ(A/6), Φ(A/10), Φ(A/18); 4 ≤ Φ(A/32);
   TB A + LB A + 11 ≤ Φ₆ + Φ₁₀ + Φ₁₈ (arithmetic, `roughCount_bound` + a grid).
4. `ZSpecW tw c₁ c₂ c₃`: M3 instance proven; the quads instance (tw = twin count after quads)
   and the greedy-X instance (smaller c_i) are the Stage-1 agent's / H2's. **Requirement for
   them: prove exactly `ZSpecW tw c₁ c₂ c₃` (position- and A-free) for their tw and c_i.**

## 8. Feasibility of the reshape on real data (`w1_check.py`, CHECKED)

Python mirror of `w1_of_parts`: B = hi − 108, gap pairing (gp_aux rule), M3 windows, then the
reshape: all gap-1 squares split into gap-1 pairs; floating ladder built greedily (highest unused
pair u, lowest unused l with u − l ≤ S + 2) until |Lad| ≥ 33 and ΣQ ≥ NEED = max q of the rest − 1;
other gap-1 pairs re-matched consecutively; blk0 + 50 Fill from the resulting blocks.

| n | A | hi−A | |Lad| | ΣQ | NEED | blocks | tw | tw after quads | supply | (T) margin plain / quads | (Tg) M3 / greedy |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 3200 | 6180 | 220 | 33 | 8058 | 5277 | 231 | 75 | 43 | 449 | 336 / 368 | −17 / 32 |
| 3700 | 7134 | 266 | 33 | 8203 | 6060 | 275 | 90 | 42 | 520 | 392 / 440 | −5 / 44 |
| 4200 | 8032 | 368 | 33 | 8202 | 6962 | 313 | 93 | 45 | 586 | 455 / 503 | 7 / 56 |
| 5200 | 9980 | 420 | 33 | 15964 | 8605 | 410 | 108 | 48 | 729 | 583 / 643 | 31 / 80 |

* The room condition `A + 210 ≤ hi` of `LayoutW` holds for **every n ≥ 3198** (`room_scan.py`,
  each n in [2000, 7000]; last failure n = 3197 with hi − A = 208).
* ReshapeSpec is comfortably satisfiable: 33 natural rungs already give ΣQ > NEED; blocks ≥ 231.
* With actual counts the binding item in [3198, 3900) is (Tg) with M3's table; with the greedy
  X lemma nothing binds. So the *provable* phase-1 floor is set by the worst-case bounds
  (T)_quad (n ≈ 3350) and (Tg) (n ≈ 3900, or ≈ 1900 greedy), plus room n ≥ 3198.
* **Sweep, every n in [3198, 4600] (1403 values): all pass** (`data/w1_check_3198_4600.log`):
  min (T) margin 322 plain / 368 with quads; tw ≤ 113, after quads ≤ 59; blocks ≥ 217;
  ΣQ − NEED ≥ 63; (Tg) with M3's table holds for every n ≥ 3830 (fails at some n < 3830), with
  the greedy-X bound 44 everywhere (margin ≥ 32).
* Consequence: **phase-1 provable target n₁ = 3830 with M3's ZSpec unchanged** if the worst-case
  (T) bound (quads) holds there (estimate: from n ≈ 3350) and the reshape lemmas are proven with
  the actual data's slack; **n₁ = 3198 (room-bound) with the greedy X lemma**.
* Note for the twin-count proof: the re-matched gap-1 pairs are joined *consecutively in sorted
  order*, so their squares have disjoint hulls and the K_1 / Sidon bound applies to them
  unchanged (ladder rungs are not in Rest).

## 6. Log
* 2026-12-06: plan written; ZSpec reuse identified; interfaces I1–I4 defined.
* 2026-12-06: zero-sum quads evaluated (§5a): phase 1 reachable without H1, n₁ ≈ 3400–3900.
* 2026-12-06: `lean/W1Interfaces.lean`: ZSpecW, LayoutW (I4), XSpecW, NumW; `w1_of_specs` and `zSpecW_m3` compile (propext, Classical.choice, Quot.sound).
* 2026-12-06: `xSpecW_of`, `w1_of_parts` proven; W1 reduced to LayoutW, ReshapeSpec, NumW, ZSpecW.
* 2026-12-06: w1_check sweep [3198, 4600] all pass; phase-1 target n₁ = 3830 (M3 Z) / 3198 (greedy X).

## 9. Lean status update (2026-12-06, commits 23daa9c, 7a4bde5)

All in `lean/W1Interfaces.lean` + `lean/W1Closed.lean` (build: `lean/mk.sh`), standard axioms only.
* Room is now a parameter: `LayoutW n₁ A₀ R`, `XSpecW A₀ R …` (old = R 210).
* **I4 CLOSED for R = 210**: `W1.layoutW_3198 : LayoutW 3198 6180 210` (from the layout agent's
  `W1L.layoutW_3198`, pinned copy `lean/LayoutW1.lean`, f8bcdbc); `w1_3198 : ReshapeSpec 6180 … →
  NumW 6180 … → ZSpecW … → ∀ n ≥ 3198, Solution n`. `LayoutW.mono` (room monotone).
* **Phase 1a route (Fill CLOSED)**: `xSpecW_ofF : WindowSpec → LadSpec → XSpecW A₀ 412` — cut at
  B = hi − 312; the 204 cells (B, B+204] ⊂ E (they lie above Atop) are blk0 + 50 Fill blocks
  (`fillBlocks`, `blocks_cells`), windows at B + 205. Needs room A + 412 ≤ hi (CHECKED: hi − A ≥
  424 for every n ≥ 5282; 412 a little lower). Fill from blocks *below* A (keeps room 210) remains
  the phase-1b improvement (needs class-run membership in the X interface; see below).
* **`ladSpec_of : LadPick A₀ LB → TwinCount A₀ tw TB → LadSpec A₀ tw TB LB`** PROVEN.
  - `LadPick` (H3, the exact target): from GSet with B + 312 = hi: `Lad`, `R1` with
    cells(Lad ++ R1) ~ cells(SQ.filter (p = 1)), all SqN with p = 1, R1 hulls ordered disjoint,
    33 ≤ |Lad| ≤ LB A, `1 :: Q` complete, 310 ≤ ΣQ, **hi ≤ ΣQ + 1 + ⌈A/6⌉**.
  - `TwinCount` (explicit hypothesis; quads): tw(SQ.filter (p ≠ 1) ++ SQW ++ R1) ≤ TB A for every
    such R1.
* `w1_of_partsL : LayoutW n₁ A₀ 412 → LadPick → TwinCount → NumW → ZSpecW → ∀ n ≥ n₁, …` PROVEN.
* **NumW CLOSED as a reduction**: `numW_of` (targets checked at A₀ by `roughCount_bound`, (T) as
  35(TB A + LB A + 11) + 159 ≤ 8(A/6 + A/10 + A/18)); `numW_const` for constant TB, LB (all at A₀).
  M3 table (221, 105, 93) passes from A₀ = 7614.

Open for phase 1a: `LayoutW n₁ A₀ 412` (layout agent: `room_of_grid` with d = 412), `LadPick` (H3),
`TwinCount` + `ZSpecW tw …` with the quad twin count (Stage-1 agent), then one `numW_const`/`numW_of`
instance. Open for phase 1 at 3198: `ReshapeSpec` (Fill below A).

## 10. H1 result (branch `w0/twins`, `research/m4/w0/twins/notes.md`) — negative for phase 2

Periodic chunking does not help at A ≤ ~4000: span-based bounds do not shrink, ≥ 40% of E lies in
short classes, and quads are capacity-bound until A ≈ 6100 in W0 form (H = 12 at A = 2000). H1's
design BF (carry-scan blocks above A/2, translate squares (g, 210) in (A/6, A/2], pool) restates (T)
as B + C ≥ |X| + 2·NP + 10 with the trivial twinless bound. It works on every 3rd n in [610, 3500]
(CHECKED), but its margin is thin (≈ 0.016A ideal; negative at 99 n with exact counts), and provable
block counts lose 15–20%. H1's estimate: nothing provable below ≈ 2700–3500, i.e. no better than quads
(≈ 3400). **Decision (coordinator, 2026-12-06): phase 1 (n ≈ 3198–3400) is W1's realistic provable
target. Phase 2 (n ≈ 1000) is dropped unless a genuinely new idea appears.**

## 11. Dead end: Fill below A without touching the gap-pairing facts

The idea was to cut 51 blocks out of E ∩ (A/2, A] before `gp_aux`, choosing blocks with no cell
coprime to 210 so that GSet's gap clause (only kh may be rough inside a gap) survives. Cells x with
smooth part in {2, 3, 4, 5} lie in E (class runs). But runs of 4 consecutive such x have density
96/12600, and the largest gap between run starts is 413 (CHECKED). That gives about 23 runs in
(A/2, A] at A = 6180, short of 51. Fill at room 210 (n = 3198) therefore has to count the natural
blocks in the `gp_aux` output (a `GPInv` hull argument), or extend GSet to allow holes. That is
harder; it is deferred. Fill with room 412 is PROVEN (`xSpecW_ofF`).

## 12. 412 route wired; Fill below A for room 210 (2026-12-06)

* `W1Closed.lean`: `layoutW_5214 : LayoutW 5214 10010 412` (layout agent, c86f46d);
  `w1_5214` (LadPick, TwinCount, NumW, ZSpecW ⇒ n ≥ 5214); `w1_5214_m3table`: NumW discharged for
  (221, 105, 93) with constant bounds; remaining numeric condition **t + l ≤ 721**.
* Fill at room 210, measured (`fill_runs.py`):
  - natural gap-pairing blocks: not locally guaranteed (needs 7-runs; E has none below A since
    smooth part 6 ∉ E);
  - holes in GSet: rough-free 4-runs ≈ 23 < 51, else re-prove the GSet invariants (costly);
  - **chosen: Fill from the gap-1 pair pool.** A 5-run of E-cells contains two aligned adjacent gap-1
    pairs whatever the parity. Provable 5-runs (class-run rule, uniform for A in each interval):
    ≥ 67 per interval on 20 intervals of 5% covering A ∈ [6180, 16121] with
    s ∈ {1,2,3,4,5,7,8,9,12,14,15,16} (≥ 218 with all s). Need 55 (51 + 3 Del + 1 LP). A ≥ 16122 is
    n ≥ 8462: M3.
  - H3 asked for the pool form of the ladder (I3), from which both LadPick and the 210 route follow.
