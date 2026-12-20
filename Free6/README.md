# Free6/ — the free-sixes variant of the slide design in Lean (handoff document, agent LF)

**Status words.** LEAN = kernel-checked, sorry-free, axioms ⊆ {propext, Classical.choice,
Quot.sound}, built after the last edit. A *spec* is a statement, not a result. TESTED = evaluated
by the `--run` harness or a Python script (discovery tools, not proofs).

**Where we are (2026-12-20).** Everything is LEAN:

* `Free6.free6_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)` (`Free6/Final.lean`) — the
  free-sixes construction with all seven obligations proved;
* `PowerProducts.power_products_free6 : PowerProductConjecture` (`PowerProductsFree6.lean`:
  certificates 3..4095 + `free6_solutions`). **This file needs the certificate build, which is not
  in LF's worktree.** It was checked once with `lean` directly, read-only against the `.olean`s of
  the shared worktree (`LEAN_PATH` = packages + LF's build + `…/worktrees/slide-lean/.lake/build`):
  exit 0, `#print axioms` = [propext, Classical.choice, Quot.sound]. `lake build
  PowerProductsFree6` and `scripts/check_free6.sh --full` have **not** been run (to do in the
  shared worktree).

The variant: the slide design (`Slide/`) **without the laid-out block of sixes, without its two
forms `six1`/`six3` and without slide (t)** (Agent N's proposal P1; Agent CL's
`research/beautiful/cl/FREE6.md` on `exp/beauty-cl`). A six is made from the leftovers of the
closure — one pair of difference 4 `{w, w + 4}` and one AP block `{x, x + 2, x + 4, x + 6}`:

    (w + 4) + x + (x + 4) = w + (x + 2) + (x + 6).

## Build and check

    export PATH=$HOME/.elan/bin:$PATH
    nice -n 10 lake build Free6                # 9 modules, < 1 min in total (largest: Cover 16 s, Parity 15 s)
    scripts/check_free6.sh                     # spec + slide design untouched, build, placeholder scan,
                                               # axiom audit of every theorem, obligations, dependency report
    scripts/check_free6.sh --full              # the same + PowerProductsFree6 (needs the Certs build)

Audit at the head of `exp/free6-lean` (LF's worktree, `scripts/check_free6.sh`, without `--full`):
PASSED — existing proof identical to origin/master, `LN/`, `Slide/` identical to
origin/exp/slide-lean (1d9d65b); 9 modules built; 9 files clean; 101 theorems with axioms within
{propext, Classical.choice, Quot.sound}; the seven obligations proved; dependency report below.

Lake libraries added to `lakefile.toml`: `Free6` (globs `Free6.+`) and `PowerProductsFree6`
(root; the second entry is needed for `lake build PowerProductsFree6`, as for `PowerProductsSlide`).

Never run `lake update`, `lake clean`, `lake exe cache get`; if Lake starts compiling `Mathlib.*`
or `Certs.*`, stop.

## Files

| file | content | status |
|---|---|---|
| `Free6/Layout.lean` | **the construction**: what changes w.r.t. `Slide/Layout.lean` (R23, W, window quad, closure, `freeSix`, inventory) | definitions |
| `Free6/Balance.lean` | `freeSix_ssum`, `freeSix_D` (`D = 2 − w`), `sixes_exps`; sizes, zero sums, `hsplit6`, `hQ6`, `hpar6`, `hM6`, `hsmall6`; `closure6`; `solution_of_free6` | LEAN |
| `Free6/Spec.lean` | `Position6`, `Parity6`, `CoverSpec6`, `BankSpec6` and their obligations | statements |
| `Free6/Main.lean` | `length_d4`, `length_T5/T6/T3`; `solution_of_specs6`, `free6_theorem`, `free6_of_obligations` | LEAN |
| `Free6/Position.lean` | `position_obl6 : PositionObl6`, `bank_obl6 : BankObl6` | LEAN |
| `Free6/Parity.lean` | `parity_obl6 : ParityObl6` (`r23_len`: `\|R23\| + 3c + ε + 2h + 2ι + 1 = σ`) | LEAN |
| `Free6/Cover.lean` | `cover_obl6 : CoverObl6` (`Lin6`, `oChain6`, `vChain6`, `window_e/o`, `free_exps`, `cover_core`) | LEAN |
| `Free6/Final.lean` | `free6_solutions` | LEAN |
| `Free6/Test.lean` | `--run` harness (`check`, `cross`, `info`) | not a proof |
| `PowerProductsFree6.lean` | `power_products_of_free6_specs`, `power_products_free6 : PowerProductConjecture` | checked with `lean` against the shared Certs `.olean`s; `lake build` to be run in the shared worktree |
| `scripts/check_free6.sh`, `scripts/free6_deps.lean`, `scripts/free6_crosscheck.py` | audit, dependency report, cross-check with N's builder | — |

Naming: namespace `PowerProducts.Free6`; the definitions are applied to `P : Slide.Params`
(`r23Len P`, `Os P`, `T6 P`, …). **`P.Os`, `P.T6`, `P.bank`, `P.wLen`, … are the objects of the
slide design, not of this variant** — do not mix them (the audit's step (f) would catch a proof
that uses them).

## The construction in one page (authoritative: `Free6/Layout.lean` + `Slide/Layout.lean`)

Reused verbatim from `Slide/Layout.lean`: `Params`, `params n`, `start`, `use`, `sqp`; flags
`ε ι θ zv`; slides `h` (h), `θ` (top); `c`, `a`, `x0`, `bLow`, `cS0`, `cB0`, `sF`, `vF`; families
`fives`, `aRest`, `cRun`, `oneTriple` (`T3rest`); R1 (`r1Start`, `r1Len`, `sq`, `holeOff`,
`r1Pieces`, `holePairs`), the domino (`domStart`), R4 (`r4Start`, `r4Len`); `z`, `e`, `pieces`, `M`.

| chain | block | start | elements |
|---|---|---|---|
| O | A-run `s` (fives `i < F`, switch `i = F`, `aRest`); `e` (`ε`); C-run `s′` | `σ` | `a + ε + c` |
| O | **R1** (hole `p²` when `ε = 1`) | `r1Start` | `c + 2h + 2ι` |
| O | C-run `b′` | `cB0` | `c` |
| O | **R23** | `r23Start = cB0 + 2c` | `r23Len = (bLow − r23Start)/2` `= σ − 1 − 3c − ε − 2h − 2ι` |
| O | A-run `b`; **domino**; fives' `b + 4` | `bLow` | `a − F`, 2, `F` |
| O | **R4**; `N − 1` (`θ`) | `r4Start` | `r4Len`, `θ` |
| V | A-run `v`; `2e` (`ε`) | `2σ` | `a + ε` |
| V | **W**; `z` (`zv`) | `x0` | `wLen = c + h + ι − zv`, `zv` |
| V | C-run `v′`; `N − 2` (`ι`) | `cS0 + cB0` | `c + ι` |

(O: 14 blocks in `oChain6`, the slide design has 16 in `oChain_eq`; V: 8 instead of 9.)

Closure (all explicit): hole as in the slide design. `oDom0` = number of O-dominoes
(`Σ r1Pieces + r23Len/2 + 1 + r4Len/2`), `win = oDom0 % 2`. Window quad (when `win = 1`): the
bottom V-domino `{x0, x0 + 4}` of W with, by the parity of the offset `q = (x0 − 1 − r23Start)/2`
of `x0 − 1` in R23, `q` even: `{x0 − 1, x0 + 5}` (`winLA0 (x0 − 1)`, the domino `{x0 + 1, x0 + 3}`
is left over), `q` odd: `{x0 + 1, x0 + 3}` (`winLA1 (x0 − 3)`). `r23Pieces` = R23 below / (left
over) / above the window; `wPieces`. `Os`, `Vs`, `apA` (AP blocks), `left2`, `pairs4` (V-dominoes ++
hole pair) as in the slide design. `recuts = (F + H − |pairs4|)/2`;
`d4 = pairs4.take (F + H) ++ (apA.take recuts).flatMap [x, x + 2]` — the `F + H` pairs of
difference 4; `fivePairs = d4.take F`, `sixPairs = d4.drop F`;
`sixBlocks = (apA.drop recuts).take H`; `bank = apA.drop (recuts + H)`;
`sixes = zipWith freeSix sixPairs sixBlocks`,
`freeSix w x = [x+, (x+2)−, (w+4)+, w−, (x+6)−, (x+4)+]` (`D = 2 − w`);
`Qrest = window ++ pairUp 4 (pairs4.drop (F + H)) ++ pairUp 2 left2`, `Qa = bank.map apBlock`.
Inventory: `T3 = switch :: T3rest` (same switch mechanism, over the new `core`), `T5 = fives
fivePairs`, `T6 = sixes`, `Q = Qrest ++ Qa`, `Fl = T3 ++ T5 ++ T6 ++ Qrest`.

## The specs (exact statements: `Free6/Spec.lean`, `Slide/Spec.lean`)

`n₀ = 4096` (`Slide.n₀`). `P = params n`.

| spec | statement | obligation | proof | status |
|---|---|---|---|---|
| `CountSpec n` (Slide) | Lemma C3 for `F, H, m` | `CountObl` | `Slide.count_obl` (LA) | LEAN, reused |
| `PackSpec n` (Slide) | `∀ k ∈ oddCols (2n), 3 ≤ use n k ∧ start n k + use n k ≤ height (2n) k` | `PackObl` | `Slide.pack_obl` (LN) | LEAN, reused |
| `BoardSpec n` (Slide) | `hcount` for `P.pieces`, `start n`, `use n` | `BoardObl` | `Slide.board_obl` (LN) | LEAN, reused |
| `PositionSpec6 n` = `Position6 P` | 9 fields: `c_pos : 1 ≤ c`; `F_lt_a : F + 1 ≤ a`; `r23 : r23Start + 1 ≤ x0`; `room : x0 + 7 ≤ bLow`; `r4 : r4Start ≤ 2n + 1 − 2θ`; `w : 2H + zv + 2 ≤ c + h + ι`; `sq : ε = 1 → r1Start ≤ p²`; `pairs : F + H ≤ \|pairs4\| + 2\|apA\|`; `blocks : recuts + H ≤ \|apA\|` | `PositionObl6 := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec6 n` | `position_obl6` (`Free6/Position.lean`) | **LEAN** |
| `ParitySpec6 n` = `Parity6 P` | 5 fields: `r1 : r1Len % 2 = ε`; `r23 : r23Len % 2 = 0`; `r4 : r4Len % 2 = 0`; `w : wLen % 2 = 0`; `quads : (oDom0 + wLen/2 + \|holePairs\| + F + H) % 2 = 0` | `ParityObl6 := ∀ n, n₀ ≤ n → PackSpec n → PositionSpec6 n → ParitySpec6 n` | `parity_obl6` (`Free6/Parity.lean`) | **LEAN** |
| `CoverSpec6 n` | `hnum`: `P.pieces` cells ++ exponents of `T3 P ++ T5 P ++ T6 P ++ Q P` ++ `P.pieces` exponents ~ `uncoveredU (2n) (start n) (use n) ++ frameExps (2n)` | `CoverObl6 := ∀ n, n₀ ≤ n → PositionSpec6 n → ParitySpec6 n → CoverSpec6 n` | `cover_obl6` (`Free6/Cover.lean`) | **LEAN** |
| `BankSpec6 n` | `2 ≤ K ∧ \|κ\| ≤ 10K ∧ 6n ≤ 10K + c·\|κ\|` (`K = \|bank P\|`, `κ = cB0 − cS0`) | `BankObl6 := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec6 n → ParitySpec6 n → BankSpec6 n` | `bank_obl6` (`Free6/Position.lean`) | **LEAN** |

Reductions: `solution_of_specs6 (n) : PackSpec n → BoardSpec n → PositionSpec6 n → ParitySpec6 n →
CoverSpec6 n → BankSpec6 n → Nonempty (Solution n)`; `free6_theorem`; `free6_of_obligations :
CountObl → PackObl → BoardObl → PositionObl6 → ParityObl6 → CoverObl6 → BankObl6 → ∀ n, n₀ ≤ n →
Nonempty (Solution n)`; `free6_solutions`.

No spec field was found false for any tested `n ≥ 4096`, and none was weakened.

## What is reused from the slide design, and what the variant still drags along

`scripts/check_free6.sh` (f) computes the constants of `PowerProducts.Slide` that the proof term of
`free6_solutions` depends on (188). It **fails** if the proof uses the slide design's own
obligations (`position_obl`, `parity_obl`, `cover_obl`, `bank_obl`), its `Position`/`Parity`
structures, its sixes, inventory or closure (`sixes`, `T3`, `T5`, `T6`, `Q`, `Os`, `apA`, `bank`,
`windowBlock`, `r2Len`, `r3Len`, …), LC's `pos_P4`, `pos_P5`, `honest_runs`, `order_O/V`, or LA's
`Lin`, `cover_core`. It does not: the variant is proved independently of the six block's proofs.

Six constants about the six block still occur, **in statements only**:

* `t6`, `y0`, `r2Start`, `r3Start`, `wStart`: conjuncts of LC's bundled lemmas `Params.lite`
  (`t6 ≤ 1`) and `Params.clean` (the definitions of `y0`, `r2Start`, `r3Start`, `wStart`), which
  `Free6/Position.lean` destructures and drops; `t6` also in the field `ht6` of LN's
  `Params.Facts` (never used);
* `wStart`, `wLen` (the slide design's): inside the reused `P.z`, written
  `x0 + 8H + 4(c + h + ι − 2H − zv)` there. `Lin6.hz` proves it equal to `x0 + 4·wLen P`; this is
  the only reason why `Position6.w` keeps the `2H` (FREE6.md lists the same inequality; the
  variant itself needs only `zv + 2 ≤ c + h + ι`). LA's `extras_perm` is reused through this
  equation.

To delete the six block from `Slide/` for good (not done here; LA's/LC's/LN's files are not mine to
edit): drop `t6`, `y0`, `sixes`, `r2*`, `r3*` and LN's `six1`, `six3`, `sixes1/3`, `six1LA`,
`six3LA` with their lemmas; rewrite `z` with `x0`; remove the conjuncts above from `lite`, `clean`,
`Facts`; then `Position6.w` can become `zv + 2 ≤ c + h + ι`.

## Deviations from FREE6.md (the Lean definition is authoritative)

1. **Any pair, any block** (orchestrator's decision, FREE6.md §2.2 Remark / §3 last paragraph):
   the sixes do not take the V-dominoes at the bottom of W and the blocks at the top of R23. The
   `F + H` pairs of difference 4 are `d4`; the fives take the first `F`, the sixes the next `H`
   (so a six may get a V-domino, the hole pair or a re-cut pair — `w` may be odd); the sixes' AP
   blocks are the first `H` AP blocks that are not re-cut, bottom-up (R1 first). Hence `room` is
   `x0 + 7 ≤ bLow` (no `8H`), and the new field `blocks : recuts + H ≤ |apA|` replaces "the `H`
   blocks at the top of R23 are free".
2. `room` is required unconditionally (FREE6.md: only when the window is used); `r23` is
   `r23Start + 1 ≤ x0` (`q ≥ 0` honest).
3. Re-cuts: the first `recuts` AP blocks bottom-up, as in `Slide/Layout.lean` (N's builder re-cuts
   from the top). The number of re-cuts is the same (cross-check below).
4. The window quad is written with LN's blocks `winLA0 (x0 − 1)` (`q` even, `D = −7`) and
   `winLA1 (x0 − 3)` (`q` odd, `D = 5`); "form 1" of FREE6.md §2.3 is `q` odd.
5. `freeSix` in CL's order, `D = 2 − w` (FREE6.md §4); `|D| ≤ 3N` from `w + 4 ≤ N`
   (`good_freeSix`).
6. `Position6.w` keeps `2H + zv + 2 ≤ c + h + ι` (see above); hole pair by the offset, switch at
   the A-triple `i = F`, `M = 6n`, bank bound `10K`: as in `Slide/README.md`.

## Tests (discovery tools; exact ranges)

Harness: `lake env lean --run Free6/Test.lean check LO CNT [STEP]` — for `n = LO + STEP·i`,
`i < CNT`: the 17 hypotheses of `solution_of_inventory_unsorted` (`hnum` by sorting both sides),
the six decidable specs (`CountSpec`, `PackSpec`, `BoardSpec`, `PositionSpec6`, `ParitySpec6`,
`BankSpec6`) and the consistency of the reused `P.z`. At most 128 values per process.

| n | failures |
|---|---|
| 4096..4479 (384 values, three runs of 128) | 0 |
| 5120 + 3i, i < 128 | 0 |
| 5504 + 3i, i < 128 | 0 |
| 6656 + 13i, i < 128 | 0 |
| 8320 + 13i, i < 128 | 0 |
| 10000 + 97i, i < 64 | 0 |
| 20000..20031 | 0 |
| 50000..50015 | 0 |
| 100000..100015 | 0 |
| 250000..250015 | 0 |
| 100..105 (below the threshold, control) | failures at every n (`BankSpec6` at all six; `hnum`, `PositionSpec6` at 101, 104, 105; `hsmall` at 102; `c6`, `ParitySpec6` at 104): the harness does detect failures |

1040 distinct `n ≥ 4096`, every residue mod 16, all true (run with the layout and specs of the
head; `Layout.lean`, `Spec.lean`, `Test.lean` have not changed since). These are tests, not proofs,
and are superseded by the theorems above.

Cross-check with Agent N's builder (`origin/exp/beauty-n` 018225d,
`research/beautiful/n/scripts/build.py`, `build(n, free6=True)`, which builds the solution;
`scripts/free6_crosscheck.py` verifies it exactly and prints one line per `n`; compare with
`lake env lean --run Free6/Test.lean cross LO CNT [STEP]`): the lines (m, F, H, h, c, a, x0, hole
pair, window quad and its form, z, number of re-cuts, free runs before the window) are
**identical** for n = 4096..4143, 9001..9016, 20003 + 5i (i < 16), 50001 + 3i (i < 8): 88 values.
The bank is not compared (other rule for the sixes' blocks, deviation 1); at n = 4096 it is
K = 338 with 18 re-cuts and q = 345, the numbers of FREE6.md §3.

## Is it simpler than the slide design? (honest list)

Simpler:

* no `t6`, `y0`, no slide (t); `six1`, `six3` and their two "exponents are runs" lemmas are
  replaced by one block `freeSix` and one induction (`sixes_exps`);
* `|R23|` has the closed form `r23_len` (`|R23| + 3c + ε + 2h + 2ι + 1 = σ`), so its parity is
  two lines (`r23_par`); the slide design needs `r2_par`, `r3_par` (cases of `t6` mod 4) and
  `r23_eq`;
* the chains have 14 and 8 blocks instead of 16 and 9; the fives and the sixes are served by one
  call of LN's `closure_explicit` with `f = F + H` (`closure6`);
* every file builds in ≤ 16 s; nothing needed more than a second attempt.

Not simpler, or new:

* the bit `t` survives as `q % 2`: the window lemma still has three cases (none / `q` even /
  `q` odd), and the window now sits in the middle of a run, so `r23Pieces` has up to three pieces
  and `window_e`, `window_o` are wrappers around LA's `window0`, `window1` with a lower part;
* the sixes are outputs of the closure: `Position6` has one more field (`blocks`), and `Main` needs
  `length_d4`, `length_sixPairs`, `length_sixBlocks` (the `zipWith` needs equal lengths);
* the count modulo 16 (`quads_par`) is unchanged — LN's `quads_final` is reused verbatim with a
  new congruence `qa_k6`; the position inequalities are the same in number (`pos_r23`, `pos_room`
  instead of P4, P5) and the bank estimate is the same linear certificate;
* `Free6/` is 1 590 lines for what `Slide/` does in about 2 600, but that is not a fair count:
  `Free6/` imports the reusable half of `Slide/` (list above). A merged, stand-alone version would
  save the six-specific parts only — roughly the definitions and lemmas named in "to delete the
  six block for good" — a modest saving in Lean, larger on paper (one identity, one slide and two
  blocks of each chain fewer).
