# The fine weight on K's "coins, crumbs, change" (Agent C2, adjustment 6)

Status words: **LEAN** (kernel-checked single file, axioms ⊆ {propext, Classical.choice,
Quot.sound}, no sorry), **TESTED** (exact computation, evidence below), **CAND** (paper).

## 1. The rule (builder `scripts/coins_fine.py`, a copy of K's `coins_fc.py`, changes marked C2)

K's layout is unchanged (count d, square, one slide of triples, fives, sixes, coins from the
bottom, rests → domino quads and crumbs). Changes:

* **Where the fine weight comes from.** The bottom of V is taken by K's sixes, the O-numbers next
  to it by the triples and fives; the only place where a member of V and three odd neighbours are
  free is **the top**: v = the largest member of V with v + 1 < N (v = N − 2 for n even, N − 4
  for n odd), and the pool **v − 3, v − 1, v, v + 1** (C's pool {−1, 0, 1, 3} mirrored; same
  range 11, `fine_offsets'`). Mirroring matters: for d = −1 we have v ≡ 6 (mod 8), so the odd
  members are ≡ 3, 5, 7 (mod 8) and never meet the square p² ≡ 1 (with {v−1, v+1, v+3} the
  collisions p² = v ± 1 occur for infinitely many n, e.g. 185, 425, 485, …). Room needed: the top
  of V and of O free after the families (K's I1, slack ≈ N/127; it fails only for n ≤ 171), and
  **four cells of column 1**: crumbs + 4 + [d = +1] ≤ t + 1.
* **Coins in one order** (x, −(x+2s), −(x+s), x+3s), torque 5s (10 on O, 20 on V), alternating
  signs in each ladder. **No parity switch, no orders 10/8/6.**
* **Change:** notes (2Δ each) bring |R| ≤ Δ; O-coins changing side (20 each) bring |R| ≤ 10;
  the fine weight (cells 1, 2, 4, 8: `d`; `a, b` on one side, `c` on the other) pays R exactly.
  Crumbs as in K (largest first, alternating sides), now on the cells 16, 32, …

Worked example **n = 64** (smallest n that works; column 1 is full): fine weight
`1^127 · 2^126 · 4^123` against `8^125` pays R = 3 (126 + 246 − 375 = −3). Full solution:
`python3 scripts/coins_fine.py 64 --full`. **No example with n ≤ 20 exists by these rules**: for
every n ≤ 63 the top of V is taken by the triples' w's ("fine"), column 1 (≤ 6 cells for n ≤ 31)
cannot hold 4 + crumbs, or the notes do not suffice.

## 2. Evidence (TESTED; no search, no fallback; exact check `verify`: 1..2n once, prime by prime)

* **E1** `coins_fine.py 3 12000 -q`, commit 5ce5068: 11792 ok, 206 failures, **last 483**;
  `data/sweep_fine_coins_3_12000.txt`, "completed". Failures by cause: fine (top not free) 52,
  max 171; crumbs (column 1 too short) 53, max 483; change (notes) 80, max 334; K's own causes
  (board 2, square 5, triples 4, fives 9, sixes 1), all ≤ 106. In [181, 483]: 60 failures
  (31 change, 29 crumbs). Residuals paid: every value −11 … 11 occurs; max change coins 158.
* **E2** `sample_fine.py`: 88 values in [12119, 196610] (around 2^t, 3·2^(t−1), t = 14…17, and
  40 seeded random), 88 ok, max 9 crumbs; Lean hypotheses hold on all;
  `data/sample_fine_coins_large.txt`, "completed".
* **E3** Lean hypotheses (option built into the builder): hg with c = 11 over all tiles in the
  fixed orders, hE for one-sided crumbs at levels 4…: hold for every working n ≥ 1120 up to 12000
  (last failure 1119). Column 1 full (use1 = 0) occurs for n ≥ 4096 (e.g. 4530, 4531, 4581, 4594).

**Threshold: 484 instead of K's 181.** Precisely why: (i) the fine weight needs 4 cells of column 1;
the crumb count is fixed mod 4 by the count, so where K's column 1 held crumbs + 0…3 spare cells,
this design needs 4 crumbs fewer — fails (crumbs > t − 3 − up) for 29 n ≤ 483, last 483 (10 crumbs,
10 cells); (ii) the crumbs sit 4 levels higher, so |R0| ≤ 9 N instead of 4.4 N and the notes run out
for 31 n ≤ 334. For the Lean threshold n ≥ 4096 neither matters (TESTED to 12000 + sample).

## 3. Lean: `lean/C6FineFrame.lean` (LEAN, 585 lines, imports FC.Crumbs, LN.Balance; checked in the
audit tree, output `lean/C6FineFrame.check.txt`: no error, no warning)

**`solution_of_crumbs_fine`** — `FC.solution_of_crumbs` with these replacements:

| in `solution_of_crumbs` | here |
|---|---|
| `Room n cr.length p` (`r + up + 3 ≤ height`) | `RoomF n (4 + cr.length) p`: `r + up ≤ height`; **column 1 may be full** |
| crumbs on the cells 1, 2, 4, … | fine weight on 1, 2, 4, 8, crumbs `crumbsFrom 4 cr` |
| `hexps` | the same with `[v − 3, v − 1, v, v + 1]` added; `3 ≤ v` |
| `F`, `Qa`, `xs`, `hsplit : (F ++ Qa).Perm …`, `hQ`, `hK : 2 ≤ K` | `hsplit : F.Perm (T3 ++ T5 ++ T6 ++ Q)`: all blocks in F, each in one order (coins too) |
| `hg` with `10 K` | `hg` with **11** |
| `hE : torque cr ≤ 10 K + Σ\|D\|` | `hE : torqueFrom 4 cr ≤ 11 + Σ\|D\|` |
| `hpar : Even (Σ D + torque cr)` | **nothing** |

Proof route: `balance_blocks_residual` (scale to |R| ≤ 11) → **`fine_pays`** (four pieces on 1, 2, 4,
8 with the pool and excess −R) → **`solution_of_inventory_free`** (new generic frame: any balanced
choice `bs'` with `Rel`, columns of usable height 0 allowed — the assignment runs over the columns
with use ≠ 0) after `use_one_mod4F` (use 1 ≡ 0 mod 4, hence 0 or ≥ 4) and the RoomF versions of
`pack`, `uncovered_perm`, `board_count`, `hnum_of_exps`. Not used: C6Fine's `balance_fine` itself
(its pool is the unmirrored one); its content is re-proved here for the mirrored pool.

## 4. Tally on K's design (N's rules; shares are judgements)

Removed: the **switch** (BS: 1 choice, 1 exception = 2), the **bank** (orders 10/8/6 and which coin
pays what, `K ≥ 2`: 1.5 constants + 0.5 hidden = 2; in Lean: `Qa`, `xs`, `hQ`, `hK`, `hpar`).
Added: the fine weight: where v sits (1 choice), the pool and its range 11 (1 constant), the room of
the top and the 4 cells (0.5 hidden; the column-1 inequality I4 changes form, no new item).
"Coins change side" is the notes' rule again (0). **Balance 6.25 → ≈ 4.75; total ≈ 28 → ≈ 26.5;
exceptions 4 → 3** (square, 2^t crumb, rest of a run). Paid for with the threshold (181 → 484).

## 5. Blocking statement (smallest precise form)

For n ≥ 4096, on K's layout with the fine weight at the top: v − 3, v − 1, v, v + 1 free after the
families (I1 with slack ≥ 2 members of V, and the top three O below N not used); crumbs + 4 + up ≤
t + 1; hg with 11 (sorted |D|) and torqueFrom 4 cr ≤ 11 + Σ|D|. (TESTED to 12000 and on the sample;
not proved.) Everything else of the balance is LEAN.
