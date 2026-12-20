# FC/ — the free-column candidate in Lean, stage 1: the generic half (agent LF)

**Status words.** LEAN = kernel-checked, sorry-free, axioms ⊆ {propext, Classical.choice,
Quot.sound}, built after the last edit. TESTED = evaluated by the `--run` harness on data from a
Python builder (a discovery tool, not a proof). OPEN = not stated or not proved in Lean.

**What this is.** Agent C's FREE COLUMN candidate (adjustment 6;
`research/beautiful/c6/CANDIDATE_FREE_COLUMN.md` on `exp/adj6-c-uniform`): column 1 needs no zero
sums, so every leftover exponent (*crumb*) goes alone on a cell `2^j` of column 1 (torque `j·e`);
the classes `n mod 8`, the bit `h`, the window quad, the hole pair, the 1-triple, `1^(2^t)` and the
parity lemmas disappear; only `d = #cells − #exponents ∈ {−1, 0, +1}` (`n mod 4`) remains.

**Where we are (2026-12-20).** Stage 1 — everything that does not depend on how the triples,
fives and sixes are generated — is LEAN (`Frame`, `Crumbs`, `Shed`). Stage 2 has started: the
layout (`FC/Layout.lean`, definitions only) is written and TESTED end to end (section "Stage 2"
below). **There is no Lean proof of the conjecture by this candidate yet**: cover, position and
balance of the layout are OPEN. Branch `exp/fc-lean` (from `exp/free6-lean`); `LN/`, `Slide/`,
`Free6/`, `PowerProducts*`, `Certs/` are untouched. `Frame`, `Crumbs`, `Shed` import only `LN/`;
`Layout` also imports `Slide.Layout` (for `Slide.sqp`, the odd square root, only).

## Build and check

    export PATH=$HOME/.elan/bin:$PATH
    nice -n 10 lake build FC          # 4 modules, < 30 s (Crumbs 12 s)

Run at the head of `exp/fc-lean`: `lake build FC` — "Build completed successfully", no warning in
`FC/`; `#print axioms` of all 71 theorems of `Frame`, `Crumbs`, `Shed`: every one within
{propext, Classical.choice, Quot.sound} (the main ones — `solution_of_inventory_offset`,
`use_one_mod4`, `solution_of_free_column`, `board_count`, `solution_of_crumbs`,
`closure_shed_runs` — use exactly these three); no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `@[extern]` in `FC/`. Lake library `FC` (globs `FC.+`) added to `lakefile.toml`.

## Files and theorems (namespace `PowerProducts.FC`)

| file | content | status |
|---|---|---|
| `FC/Frame.lean` | **Agent C's** offset frame theorems, copied verbatim from `c6/lean/C6Frame.lean` (only the namespace changed): `balance_blocks_offset`, `solution_of_columns_balanced_offset`, `solution_of_inventory_offset` (the pieces' total excess `E` is a fixed offset of the scale: `\|E\| ≤ 10K + Σ\|D\|`, `Σ D + E` even) | LEAN |
| `FC/Crumbs.lean` | column 1 as the free column (below) | LEAN |
| `FC/Shed.lean` | the one closure rule (below) | LEAN |
| `FC/Test.lean` | `--run` harness against C's builder | not a proof |
| `scripts/fc_crosscheck.py` | writes the harness's data from C's `build_fc.py` | discovery tool |

### `FC/Crumbs.lean`

* **Crumbs.** `crumbPiece j e` (C's piece: `e` alone on the cell `2^j`, excess `j·e`),
  `crumbs cr` = the list `cr` on the cells `1, 2, 4, …` in the order of the list,
  `torque cr = Σ_j j·cr[j]`, `tri r = Σ_{j<r} j`.
  `crumbs_valid`, `crumbs_cells` (the cells are `2^0, …, 2^(r−1)`), `crumbs_exps`,
  `crumbs_excess` (total excess = `torque cr`), **`torque_le`**: every crumb `≤ B` ⇒
  `torque cr ≤ tri r · B`; `torque_le_of_le_ten`: `r ≤ 10` ⇒ `torque cr ≤ 45·B`. The order of the
  crumbs is free (C: largest on the cell 1); nothing here depends on it.
* **The count.** `up n = [n ≡ 2 mod 4]` (`d = +1`), `dn n = [n ≡ 1 mod 4]` (`d = −1`);
  `card_frame : #bases(2n) + dn n = n + up n ∧ #exponents(2n) + up n = n + dn n`.
* **The board**, for an arbitrary number `r` of crumbs and an arbitrary `p`:
  `start n r p k` = `r` for `k = 1`, `1` for `k = p` when `d = −1`, else `0`;
  `use n r p k` = `height − start`, minus 1 for column 1 when `d = +1` (the top cell `2^t` is an
  exponent); `pieces n p cr = crumbs cr ++ [square p n]` (the square `(p²)^n = p^(2n)`, LN's
  `Piece.square`, only when `d = −1`).
  `structure Room n r p`: `col1 : r + up n + 3 ≤ height (2n) 1`; for `d = −1`: `p` odd, `3 ≤ p`,
  `8p ≤ 2n`. `room_of_le`: `4096 ≤ n`, `r ≤ 10`, (`d = −1` → `p` odd, `3 ≤ p`, `4p ≤ n`) ⇒ `Room`.
  Under `Room`: **`pack`** (`huse`), `uncovered_perm` (the uncovered cells are
  `1, …, 2^(r−1)`, `2^t` if `d = +1`, `p` if `d = −1`), **`board_count`** (`hcount`, one statement
  for the three values of `d` and every `r`), `pieces_valid`, `pieces_cells`, `pieces_exps`,
  `pieces_excess` (the square has no torque), **`hnum_of_exps`** (`hnum` follows from a statement
  about exponents only).
* **Column 1 comes out by the count alone.** `cols3 N` = the columns `m ≥ 3`,
  `oddCols_eq : oddCols N = 1 :: cols3 N`. **`use_one_quads`**, **`use_one_mod4`**: for *any*
  `start`, `use`, pieces and inventory — if the inventory meets the demand of the columns `m ≥ 3`
  (`|T3|, |T5|, |T6|` = numbers of columns of `cols3` with `use ≡ 3, 1, 2 mod 4`) and `hcount`,
  `hnum`, `huse` hold, then `use 1 + 4·(quads of cols3) = 4·|Q|`, so `use 1 ≡ 0 (mod 4)`. No
  residue class of `n` enters. **`solution_of_free_column`**: C's `solution_of_inventory_offset`
  with `c3`, `c5`, `c6` stated over `cols3` only.
* **`solution_of_crumbs`** — the frame theorem of the candidate (exact statement in the file):

      (n) (hn : 2 ≤ n) (p) (cr : List ℕ) (hroom : Room n cr.length p) (T3 T5 T6 Q)
      l3 l5 l6 l4                                              -- block sizes 3, 5, 6, 4
      c3 : T3.length = classCount (use3 n p) (cols3 (2n)) 3    -- c5: class 1, c6: class 2
      hexps : ((T3 ++ T5 ++ T6 ++ Q).flatMap exps ++ cr ++ (if dn n = 1 then [p², n, 2n] else [])).Perm
                ((if up n = 1 then [2^⌊log₂ 2n⌋] else []) ++ frameExps (2n))
      (F Qa xs) hsplit hF hQ hK hg                             -- the scale, as in solution_of_inventory
      hE   : torque cr ≤ 10·|xs| + Σ_{b ∈ F} |D b|
      hpar : Even (Σ_{b ∈ F} D b + torque cr)
      ⊢ Nonempty (Solution n)

  `use3 n p k = height (2n) k − [d = −1 ∧ k = p]` is the usable height of a column `m ≥ 3`; it
  does not depend on the crumbs (`classCount_use`), so the demand `m, F, H` can be defined before
  the layout.

### `FC/Shed.lean` — pair up; the odd one out is shed

One definition, `pairs : List α → List (α × α)` with the remainder `oddOut : List α → List α`;
`pairs_append_oddOut` (a list is its pairs followed by its odd one out; no hypothesis),
`length_pairs`, `length_oddOut`, `oddOut_subset`. Used at both levels:

* level 1 — `pairs_run`, `oddOut_run`, **`run_shed`**:
  `run a d len = pairsFlat d (domBottoms a d (len/2)) ++ topOf a d len` (dominoes from the bottom,
  and the top iff `len` is odd); `orun_shed` (an O-run: AP quads, at most one more domino, at most
  one top; uses LN's `orun_perm`);
* level 2 — `pairUp_eq_pairs` (LN's `pairUp d l` is `pairs l` read as quads), **`pairUp_zero`**
  (they are zero-sum quads of length 4, for every `l`), **`pairUp_shed`**
  (`exps (pairUp d l) ++ pairsFlat d (oddOut l) = pairsFlat d l`), `length_pairUp`.

The closure, **without any parity hypothesis** (LN's `closure_explicit` needs `Even |L2|` and
`Even (|P4| + f)`): `recuts f nP = ⌈(f − nP)/2⌉`, `d4all A P4 f` (the pairs of difference 4: the
given ones, then the re-cut AP quads), `crumbs2`;

* **`closure_shed A L2 P4 f`**: delivered pairs `(d4all).take f`, quads
  `pairUp 4 ((d4all).drop f) ++ pairUp 2 L2`, AP quads `A.drop (recuts f |P4|)`, crumbs
  `crumbs2` — a permutation of `A`'s AP quads, `L2`'s dominoes and `P4`'s pairs;
  `length_take_d4all` (`f ≤ |P4| + 2|A|` ⇒ exactly `f` pairs), `length_crumbs2_le` (`≤ 4`);
* for free runs `Os` (step 2), `Vs` (step 4) given as `(bottom, number of members)`: `apO`,
  `left2`, `dom4`, `tops`, `members`, `crumbsOf`; `runs_shed`, **`closure_shed_runs`** (the
  members of the runs are delivered pairs ++ zero-sum quads ++ AP quads ++ `crumbsOf Os Vs f`),
  `closure_quads_zero`, **`length_crumbsOf_le`** (`|crumbsOf| ≤ #Os + #Vs + 4`),
  **`mem_crumbsOf`** (every crumb is a member of a run).

The lists are taken in the order given: which O-domino or which pair of difference 4 is "the top"
is decided by the order in which the stage-2 layout lists `Os`, `A`, `P4` (C's builder sheds the
top O-domino of all runs and re-cuts from the top; any order is covered).

## What remains for stage 2 (precisely)

Stage 2 defines, for `n ≥ 4096`, the parameters and the layout (generator of triples, fives,
sixes; free runs `Os`, `Vs`; `cr`; `p`) and proves the hypotheses of `solution_of_crumbs`:

1. **Layout (definitions).** `m, F, H` := class counts of `use3 n p` over `cols3 (2n)`; the
   generator; the free runs; `cr` := `crumbsOf Os Vs (F + H)` (and `2^t` when `d = +1`), in the
   chosen order; `T3`, `T5`, `T6` (pairs from `(d4all …).take (F + H)`, blocks from
   `(apO Os).drop recuts`), `Q`, the bank.
2. **Crumb count / room** — `Room n cr.length p`, via `room_of_le`: `cr.length ≤ 10` (from
   `length_crumbsOf_le`: at most five O-runs and one V-run, plus `2^t` only when there is no hole)
   and, for `d = −1`, `p` odd, `3 ≤ p`, `4p ≤ n`. Note: the frame needs `3 ≤ use 1`, i.e.
   `r + up n + 3 ≤ t + 1`; this is where `r ≤ 10 < t` is used (it fails for small `n`, e.g.
   `n = 150`, where column 1 is all crumbs).
3. **Demand** — `c3`, `c5`, `c6`, i.e. `a − F + c = m − F`-type counts of the generator, and the
   position inequalities that make the generator's truncated subtractions honest (the analogue of
   `CountSpec` → `Position6`: `1 ≤ c`, `F + 1 ≤ a`, order of the blocks of the O and V chains,
   room for the sixes' blocks: `F + H ≤ |dom4| + 2|apO|`, `recuts + H ≤ |apO|`).
4. **The square's position** (`d = −1`): `p` = the largest odd number with `p² ≤ 3n/2`;
   C's inequality `n + 2c < p² < 3σ + 2a − 8H − 8` (so `p²` is a member of a free O-run, which
   it splits in two runs of `Os`), and `n`, `2n` are the tops of `S` and `V`, not used by the
   generator.
5. **Cover** — `hexps`: the exponents of the rigid part of the tiles, the members of the free
   runs (`members Os Vs`, then `closure_shed_runs`), `p², n, 2n` (`d = −1`) are exactly
   `frameExps (2n)` and `2^t` (`d = +1`). No hole cases, no window forms, no parity hypotheses.
6. **Balance with offset** — `hsplit`, `hF`, `hQ`, `hK`, `hg` as in `Free6/Balance.lean`, and
   * `hE`: by `torque_le_of_le_ten` and `mem_crumbsOf` (every crumb `≤ 2n`), `torque cr ≤ 90n`,
     so it suffices that `90n ≤ 10K + Σ_{b ∈ F} |D b|`;
   * `hpar`: `Σ D + torque cr` even — the change of order of one triple (the switch) now has to
     be decided by the parity of `Σ D + torque cr`, and `torque cr` is not a closed formula;
   * the bank: `2 ≤ K`, `|κ| ≤ 10K`, `M ≤ 10K + c|κ|`.

Nothing of 1–6 is stated in Lean yet. The parity lemmas of `Free6/Parity.lean` have no
counterpart (they are replaced by `use_one_mod4` and the hypothesis-free `closure_shed`).

## Tests (discovery tools; exact ranges)

`scripts/fc_crosscheck.py DIR n…` runs Agent C's `build_fc.py` (branch `exp/adj6-c-uniform`,
`research/beautiful/c6/scripts/`, not on this branch; `DIR` = a copy of that directory), checks
each solution exactly, and writes one line per `n`; `lake env lean --run FC/Test.lean DATA`
evaluates on it: `Room`; `c3`, `c5`, `c6` (with `use3`, `cols3`); the number of exponents; `hexps`
(by sorting); `use 1 ≡ 0 (mod 4)` and `≥ 3`; the tops of the odd runs (`FC.tops`) are among the
builder's crumbs; `|FC.crumbsOf Os Vs (F + H)| + up n` = the builder's number of crumbs;
`torque cr ≤ 45·2n`.

| n | result |
|---|---|
| 4096..4351 (256 values) | 0 failures |
| 9000 + 13i, i < 64; 30001..30008; 65530..65541 (84 values) | 0 failures |
| 39, 53, 151, 154, 4096..4103, 5001, 6002, 7003 | 0 failures |
| 150 (control: column 1 is all crumbs, `use 1 = 0`) | fails `room`, `col1` — as it must |

On the 340 values `n ≥ 4096`: `d = −1, 0, +1` occur 85, 170, 85 times; `r` takes every value
0..9; `use 1 ∈ {4, 8, 12, 16}`; the largest `torque cr / 2n` is 29.7 (bound: 45). So the generic
statements of stage 1 fit C's construction for the three values of `d`. The scale hypotheses
(`hg`, `hE`, `hpar`) are not tested here.

## Stage 2 — the layout (`FC/Layout.lean`) and its end-to-end validation

`FC/Layout.lean` (definitions only; the authoritative statement of the construction): the
free-column version of Free Sixes with C's generators (fold + slide, fives from fold triples,
free sixes); `FC.Params` (`n, σ, τ, m, F, H, p`), `params n`, no `h`, `ε`, `ι`, `θ`, `z`, window,
hole pair, 1-triple: `c = |S| − m − 2·dn`, `a = m − c`; fold `s_i = σ + 2i`,
`v_i = 2σ + 4(a − 1 − i)`, `b_i = s_i + v_i` (`+ 4` for the fives `i < F`); slide
`s′_j = σ + 2a + 2j`, `b′_j = τ + 2 + 2j`, `v′_j = s′_j + b′_j`; square `(p², n)`, `(p, 2n)` with
`p = sqroot n` = the largest odd `p` with `p² ≤ 3n/2`; free runs `Os = [R1] ++ R23 ++ [dom, R4]`
(R23 split at the hole `p²` when `d = −1`), `Vs = [W]`; closure by `FC/Shed.lean` with
`f = F + H`; `cr` = `2^t` (`d = +1`) ++ `crumbsOf Os Vs f`, sorted decreasingly (largest on the
cell 1); the switch (fold triple `i = F`) by the parity of `Σ D + torque cr`. The chain table is
in the header of the file.

Deviations from C's `build_fc.py` (the Lean definition is authoritative):

1. Fives take the first `F` pairs of difference 4 of `D4` (V-dominoes from the bottom of W, then
   re-cuts), the sixes the next `H`, and the sixes' AP blocks are the first `H` AP quads that are
   not re-cut, bottom-up (builder: sixes take the first `H` V-dominoes and blocks from the top of
   R23; fives the rest).
2. Re-cuts bottom-up (builder: from the top). The odd O-domino that is shed is the last leftover
   domino in the order of the runs (builder: the top O-domino of all runs); the odd pair of
   difference 4 is the last of `D4`.
3. The hole `p²` is assumed to lie in R23 (builder: wherever it is free).
4. The crumbs and the square are a fixed offset of the scale (the builder's `--offset` mode); the
   five is in LN's order `fiveBlock`.

**Validation (TESTED, discovery tools).** `lake env lean --run FC/TestLayout.lean check lo cnt
[step]` evaluates every hypothesis of the frame theorem `solution_of_crumbs` on the layout
(`room`, `l3..l4`, `c3 c5 c6`, `hexps` by sorting, `hF`, `hK`, `hM`, `hsmall`, `hE`, `hpar`);
`… dump lo cnt [step] | python3 scripts/fc_verify.py` builds the solution from the Lean inventory
(columns packed as in the frame theorem, greedy with the crumbs' torque as offset, bank) and
**checks it exactly against the original statement** (the numbers `1..2n` once each, `n` powers,
equal products prime by prime).

| n | hypotheses (`check`) | exact check of the solution (`fc_verify.py`) |
|---|---|---|
| 150..1200 (1051 values) | 24 failures: `hE` (and `room`) at 150, 166, 182, 198, 214, 230, 246, 266, 282, …, 426 (step 16) and `hE` at 161; `room` only at 442, 458, 474, 490, 506 | 1032 ok; 19 failures = exactly the 19 values with `hE` false ("bank: residual unreachable"); every `n ≥ 427` ok |
| 4096..4351 (256 values, every residue mod 256) | 0 failures | 256 ok |
| 5000 + 7i, i < 128 | 0 failures | 128 ok |
| 8185..8200, 16378..16393, 65530..65545 (around powers of two) | 0 failures | 48 ok |
| 30000 + 13i, i < 32; 100000..100007; 250000..250003 | 0 failures | 44 ok |

So for every tested `n ≥ 4096` (476 values, the three values of `d`) all hypotheses hold and the
solution built from the Lean layout is exactly right; in [150, 1200] the layout itself never
fails — the failures are the offset hypothesis `hE` for 19 values `n ≤ 426`, and `room` (the
frame needs `3 ≤ use 1`; for `n ≡ 6, 10 (mod 16)`, `n < 512`, column 1 is all crumbs, `use 1 = 0`,
which the Python packing accepts but `solution_of_inventory_offset` does not). Control: changing
one exponent of the dump makes `fc_verify.py` fail ("EXACT CHECK FAILED"). (Reordering the crumbs
does not: the verifier recomputes the torque and rebalances, and any order of the crumbs is a
solution as long as the scale can absorb the torque.)

## Status after the change of generator (2026-12-20)

The orchestrator moved the Lean target to Agent K's design B (`Coins/`, see `Coins/README.md`).
The layout with the Free Sixes generators stays here as a **validated alternative** (TESTED, table
above) and is **not continued**: `FC/Layout.lean` (definitions), `FC/Balance.lean` (builds: size
and balance hypotheses, closure, `solution_of_fc` — conditional on position, counts and cover,
which are not proved) — there is no `FC/Spec`, `FC/Main`, `FC/Cover`. These two files import
`Slide/`; the generic files `FC/Frame`, `FC/Crumbs`, `FC/Shed`, `FC/Greedy` import `LN/` only and
are what `Coins/` uses. `FC/Greedy.lean`: `solution_of_crumbs_unsorted` (the frame theorem with
`hg` replaced by `hM` + `hsmall`). The square's exponent is a parameter `e` of
`solution_of_crumbs` since then (`e = n` for this layout).
