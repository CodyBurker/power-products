# W1 item I4: layout and E facts below n = 8462 (branch `w0/layout`)

Files: `LayoutW1.lean` (Lean, checked with `lake env lean`), `scan.py` (per-n scan of A, hi,
swap, Atop), `grids.py` (grid points for the room checks).

## Status

**Update (3dc573f interface, `LayoutW n₁ A₀ R`):** `W1L.LayoutW` is now the 3-parameter copy.
* PROVEN `layoutW_3198 : LayoutW 3198 6180 210` (sharp: fails at 3197).
* PROVEN `layoutW_5214 : LayoutW 5214 10010 412` (sharp: `A + 412 ≤ hi` fails at n = 5213,
  hi − A = 411 there; the "424 from 5282" figure is a different margin). `room412`: `gcF 10008 =
  gcF 10009 = 1304` ⇒ A ≥ 10010 for n ≥ 5214; grid `tChk 411 16121 pts411` (55 intervals) via
  `room_of_grid`; `room_all` above 16121.
* Both via `layoutW_of_room` (any `R ≥ 201`, `A₀ ≥ 500`, from a room fact for top cells).
  File ≈ 25 s user.

* **PROVEN** `W1L.layoutW_3198 : LayoutW 3198 6180` (`LayoutW` = verbatim copy of
  `W1.LayoutW` from `research/m4/structure/lean/W1Interfaces.lean`, 908e909). Axioms: propext,
  Classical.choice, Quot.sound. Whole file ≈ 45 s wall (16 s user).
  Proof: library `layout_m3s` (needs only `20 < A`, `A + 200 < hi`) + library `expList_facts`
  (needs `500 ≤ A`, `A + 200 < hi`) + `room210` (new):
  - `A_gt_of_n`: `4·G(a) < n + 3 ⇒ a < A` (G = gadgetCount, exact via `gcF` for a ≤ 40000);
    `gcF 6176 = 800`, so n ≥ 3198 ⇒ A ≥ 6177; no top cell in [6177, 6179] ⇒ A ≥ 6180.
  - `tChk 209 16121 pts209` (83 intervals, `decide +kernel`): for every **top cell** A in
    [6177, 16121], A + 209 + 16 < 8 G(A) ≤ hi + 16. Intervals with no top cell are skipped
    (`gcF b = gcF (a−1)`, lemma `no_top_of_gcF`); A is a top cell by `selA_top`.
  - A ≥ 16122: `room_all` gives A + 576 ≤ hi.
  3198 is sharp for this statement (data: A + 210 ≤ hi fails at n = 3197, hi − A = 208).
  Without the top-cell refinement (per-A grid over all A) the bound would only start at n = 3278.

## Which steps of the M3 layout use what (task item 1)

| step | M3 hypothesis | really needed |
|---|---|---|
| `layout_m3` / `layout_m3s` / `layout_gen` | `20 < A`, `A + 200 < hi` | `20 < A`, `A < hi`, every cell of `Del` ≤ hi (i.e. `Atop ≤ hi` when swapping). `A + 200` is used only via `A + 100 < hi` in `count_logic`/`layout_perm`/`parity_id`, to put `Del ⊂ (A/10, A+100]` below hi. |
| `swap_facts`, `swapK_bounds` | `10 ≤ A` | same |
| `selA_top` | `1 ≤ G` | same |
| `expList_facts` (E facts) | `500 ≤ A`, `A + 200 < N − j` | `400 ≤ A` (a τB swap needs `8k' ≤ A`, k' ≤ A/10 + 10; τA needs `3k' ≤ A`, A ≥ 60), `A < N − j`. Copy `W1L.expList_facts_w` PROVEN. |
| `layout_m3x`/`layout_m3e` | `16122 ≤ A`, `RoomOK` | only to get `A + 200 < hi`; `RoomOK`, the exact identity and F5 are carried along, not used. |
| `sorted_gaps` | none | none |

`W1L.layout_gen_w` (PROVEN): `layout_gen` with `A < hi` and `Del ⊂ [1, hi]`.

## Python swap failures (task item 2)

The Lean swap step has no hypothesis that fails at small n except **`Atop ≤ hi`** (implicit in
`A + 200 < hi`). `scan.py` (Lean swap rule: τB iff the Add gadget has an even number of odd
cells, k' = least rough > A/m, Atop = m k') gives `Atop > hi` exactly at
n ∈ 478–485, 594–605, 607, 609 — the Python `StopIteration` set (the Python `m3_layout` fails at
478–485 too; the task text said 480–485). For every n in [610, 9000] the swap gadget fits.

## From which n each fact holds (data, `scan.py 300 9000`; hi = 2n − coreJ)

| fact | true from n (data) | provable per-A grid, all A, t = 4 | with top-cell refinement |
|---|---|---|---|
| A < hi | ≤ 300 | 178 | |
| A + 50 < hi | 814 | 894 | |
| A + 75 < hi | 1126 | 1426 | |
| A + 100 < hi | 2038 | 2142 | |
| A + 108 < hi | 2150 | 2154 | |
| A + 150 < hi | 2290 | 2350 | |
| A + 200 < hi | 3174 | 3190 | |
| A + 210 ≤ hi | 3198 | 3278 | **3198 (PROVEN)** |
| A + 250 < hi | 3758 | 3762 | |
| A + 300 < hi | 3970 | 3974 | |
| swap fits (Atop ≤ hi) | 610 | 1110 (both τA and τB fit for all A ≥ 2140) | 1110 (at A = 2118 (Add tile τA, so a swap would use τB) τB does not fit; no swap happens there at n = 1106–1109, but proving that needs the per-n parity) |

Upper bound on hi: `hi_upper` (library, every A): `100000 hi ≤ 107346 A + 34200000`. Data:
`hi ≤ 8 G(A) − 8 ≤ 1.072 A` for every A in [1000, 40000] (not yet in Lean).

## Phase 2: without the room condition (PROVEN)

* `W1L.LayoutBodyW n r A gads Del Add` = `M3I.LayoutBody` with `A + 200 < N − coreJ r` replaced
  by `A < N − coreJ r` (all other 19 conjuncts identical).
  `layoutBody_of_W : LayoutBodyW … → A + 200 < hi → LayoutBody …` (PROVEN).
* `W1L.LayoutW0 n₁ A₀ := ∀ n ≥ n₁, ∃ r A gads Del Add Atop kh, A₀ ≤ A ∧ Atop ≤ hi ∧
  SWBlock r A Del Add Atop ∧ EFacts A hi Del (expList …) Atop kh ∧ LayoutBodyW n r A gads Del Add`.
* **PROVEN `layoutW0_1110 : LayoutW0 1110 2140`** (axioms standard). Pieces: `layout_w_s`
  (copy of `layout_m3s` over `layout_gen_w`; hypotheses `20 < A`, `A < hi`, both swap gadgets
  `m·swapK τ A ≤ hi`), `expList_facts_w`, `fit1110` (A ≥ 2140 from `gcF 2139 = 278`; swap-fit grid
  `sChk 16121 swPts`, 67 intervals with rough witnesses `z6 > b/6`, `z10 > b/10`, `decide +kernel`;
  `room_all` above 16121).
* What limits 1110: the grid needs *both* τA and τB to fit (the Lean rule picks τ' from the Add
  tile's parity, which the grid does not compute). τB = 10·k' fails to fit at the top cells
  A ∈ {1130, 1140, 1146, 1158, 1176, 1310, 1312, 1570, 1990, 2020, 2110, 2118}. For 1990, 2020, 2110
  the Add tile has an odd number of odd cells (τ' = τA, fits). A = 2118 (n = 1106–1109) is a
  τA-tile top where τB would be chosen; there no swap happens (data), and at n = 1106, 1108 τB
  would fit anyway; n = 1107, 1109 need the parity of E, i.e. a per-n computation. So going to
  1001 needs (i) per-A facts "τ' = τA" at 1990, 2020, 2110 (`tileOf (sv A)` by decide) and (ii) a
  per-n parity certificate at n = 1107, 1109 (or per-n certificates for 1001–1109).
* Generic tools for the lead: `room_of_grid` (any margin d ≤ 559 from a `tChk d 16121` grid made
  by `grids.py d a0`), `A_gt_of_n` (`4·gcF a < n + 3 ⇒ a < A`), `hi_ge_count`
  (`hi + 4 coreT = 8 G(A)`, `8 G(A) ≤ hi + 16`), `no_top_of_gcF`.

Kernel cost of the whole file: ≈ 23 s user (≈ 2 min wall on the shared machine).

## Etop (pool ladder seed and uppers), `TopSeed.lean` — PROVEN

`W1L.top_seed_of_EFacts (hEF : EFacts A hi Del E Atop kh) (hm : m ≤ 15) (hroom : A + 144 ≤ hi)`:
∃ p0 U, `A < p0`, `p0 + 43 ≤ hi`, `∀ i < 22, p0 + 2i ∈ E ∧ p0 + 2i + 1 ∈ E`, `U.length = 5 + m`,
`U.Pairwise (b + 2 ≤ a)`, `U.Pairwise (· > ·)`, `∀ u ∈ U, A + 2 ≤ u ≤ A + 42 ∧ u, u + 1 ∈ E ∧
u + 1 < p0`, `∀ u ∈ U, ∀ i < 22, u ≠ p0 + 2i` (= `hseed`/`hcp`/`hUl`/`hUd`/`hUr`/`hUs` of
`PL.pool_ladder_A9`, once P contains these pairs). Axioms standard; ≈ 4 s.
Construction: seed `p0 = A + 101` (cells `[A+101, A+144]`, above `Atop ≤ A + 100`); uppers
`A + 42 − 2i` if above `Atop`, else `A + 40 − 2i`, `i < 5 + m` (one pair skipped at the hole).
Needs only room `A + 144 ≤ hi`: fits at room 412 for every A (no Python search needed; the
statement is uniform in A and Atop). NB: the uppers lie in `[A+2, A+43]` and the seed in
`[A+101, A+144]`, i.e. **below** the cut `B = hi − 312 ≥ A + 100` when hi − A ≥ 412; they are
pairs of `(A, B]`, not of the top run `(B, hi]`. If `(A, B]` is reserved for something else the
lead must reconcile (a seed inside `(B, hi]` would also work: any 44 hole-free cells above A).

### Etop v2 (lead's request) — PROVEN, `TopSeed.lean`
`W1L.top_seed2_of_EFacts (x) (hEF : EFacts …) (hm : 5 + m ≤ 17) (hroom : A + 191 ≤ hi)`:
seed `A + 102 ≤ p0 ≤ A + 147` (p0 = A + 102, or x + 2 if the pair (x, x+1) meets
[A+102, A+145]), `p0 + 44 ≤ hi`, every seed cell c ∈ [p0, p0+43] has c−1, c, c+1 ∈ E,
`x + 1 < p0 ∨ p0 + 43 < x`; uppers: `U.length = 5 + m`, decreasing by ≥ 2, each u ∈ [A+2, A+42]
with u, u+1 ∈ E, u + 1 < p0, `Atop ∉ {u−1, u, u+1, u+2}`, `x + 1 < u ∨ u + 1 < x`, u ≠ seed
starts. Uppers = top `5 + m` of the good slots `A + 2 + 2k` (k < 21); ≥ 17 good slots by
`goodB_count` (`decide +kernel` over offsets a, e < 61). Whole file ≈ 15 s.

### Room 457 — PROVEN
`layoutW_5398 : LayoutW 5398 10332 457` (sharp: A + 457 ≤ hi fails at n = 5397). `room457`:
`gcF 10330 = gcF 10331 = 1350` ⇒ A ≥ 10332 for n ≥ 5398; grid `tChk 456 16121 pts456`
(88 intervals) via `room_of_grid`; `room_all` above 16121.
