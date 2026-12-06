# W1 item I4: layout and E facts below n = 8462 (branch `w0/layout`)

Files: `LayoutW1.lean` (Lean, checked with `lake env lean`), `scan.py` (per-n scan of A, hi,
swap, Atop), `grids.py` (grid points for the room checks).

## Status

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
| swap fits (Atop ≤ hi) | 610 | 1110 (both τA and τB fit for all A ≥ 2140) | 1110 (A = 2118 is a τB-type top where τB does not fit; no swap happens there at n = 1106–1109, but proving that needs the per-n parity) |

Upper bound on hi: `hi_upper` (library, every A): `100000 hi ≤ 107346 A + 34200000`. Data:
`hi ≤ 8 G(A) − 8 ≤ 1.072 A` for every A in [1000, 40000] (not yet in Lean).

## Next

Phase 2: the object without the room condition (`LayoutBody` with `A + 200 < hi` replaced by
`A < hi`, plus `Atop ≤ hi`) for n ≥ 1110 from `layout_gen_w` + `expList_facts_w` + a swap-fit grid.
