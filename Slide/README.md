# Slide/ — end-to-end Lean formalization of the slide design (handoff document, agent LA)

**Status words.** LEAN = kernel-checked, sorry-free, axioms ⊆ {propext, Classical.choice,
Quot.sound}. A *spec* is a statement, not a result. TESTED = evaluated by the `#eval` harness or
a Python scout (discovery tools, not proofs).

**Where we are.** The construction is defined (`Slide/Layout.lean`), the proof is decomposed into
seven specs (`Slide/Spec.lean`), and the reduction "specs ⟹ conjecture" is LEAN
(`Slide/Main.lean`, `PowerProductsSlide.lean`). Three obligations are LEAN (`count_obl`,
`pack_obl`, `board_obl`); four are open (`position_obl`, `bank_obl`, `parity_obl`, `cover_obl`).
For `parity_obl` a file exists (`Slide/Parity.lean`, LN, commit 4a379d5) but it does **not**
compile as committed (see the audit state below), so it is not LEAN.
The conjecture itself is therefore **not** yet proved by this route: it is conditional on the
four open obligations.

## Layout changes (newest first) — read this if you prove things about `Slide/Layout.lean`

* (4) `M := 6·n` again (= 3N, as LN's `hM_slide` proves); the version (3) with `30·n` lived for
  one commit only (2095c88).
* (3) `windowBlock := if t6 = 0 then winLA0 r3Start else winLA1 r3Start` (LN's blocks, same
  entries and order as before). Imports `LN.LayoutBlocks`, `LN.Board`.
* (2) after 9915880: the families are LN's constructors — `fives xs := aFives σ (2σ + 4(a − F)) xs`,
  `aRest := aTriples (σ + 2F + 2) (2σ) (a − F − 1)`, `cRun := cTriples cS0 cB0 c`,
  `sixes := if t6 = 0 then sixes1 y0 H else sixes3 y0 H`, `oneTriple := tripleBlock 1 (2n − 2)`,
  `switch := tripleBlock sF vF` or `tripleBlock' sF vF`. So the block ORDERS are LN's
  (`fiveBlock`: D = v − s − x + 8; `six1`/`six3`: D = y), not those of 9915880. `sA/vA/bA/sC/bC`,
  `aTriple`, `five`, `six` no longer exist. `pieces` lists the loose piece first, then the square.
* (1) 9915880: first version.

The definitions are meant to be stable from here on. Any further change will be listed here.

## Build and check

    export PATH=$HOME/.elan/bin:$PATH          # from the worktree root; one Lean process at a time
    nice -n 5 lake build LN Slide              # all modules LN.*, Slide.* (≈ 1–2 min, no Mathlib rebuild)
    nice -n 5 lake build PowerProductsSlide    # + certificates 3 ≤ n ≤ 4099 (compiled .olean must be in .lake/build)
    scripts/check_slide.sh                     # spec unchanged, build, placeholder scan, axiom audit of every theorem, open obligations
    scripts/check_slide.sh --full              # the same + PowerProductsSlide
    SLIDE_SKIP="Slide/Position.lean Slide/Parity.lean" scripts/check_slide.sh --full   # leave out files that do not build (reported as SKIPPED; their obligations are reported OPEN)

State of the audit at the end of stage 2 (LA, 2026-12-20, branch head 4a379d5 + this README,
`SLIDE_SKIP="Slide/Position.lean Slide/Parity.lean" scripts/check_slide.sh --full`): PASSED —
spec identical to origin/master (b6a64dd); 27 modules + `PowerProductsSlide` built, 28 files
clean, 327 theorems with axioms ⊆ {propext, Classical.choice, Quot.sound}; obligations proved:
`count_obl`, `pack_obl`, `board_obl`; open: `position_obl`, `bank_obl`, `parity_obl`,
`cover_obl`; `power_products_slide` does not exist yet. Without `SLIDE_SKIP` the script FAILS at
the build step, because of the two skipped files:

* `Slide/Position.lean` (LC, work in progress at 2a15e5b): `lake build` ran 303 s and Lean was
  killed for memory (exit 137). Not re-tested since; LC has newer uncommitted work.
* `Slide/Parity.lean` (LN, 4a379d5, announced as LEAN): **does not compile as committed.**
  (i) line 52, `hFm := by show _ ≤ _ + _; omega` — `omega could not prove the goal`
  (`(params n).F` stays an atom; `hFm := Nat.le_add_right _ _` works); (ii) the last `omega` of
  `quads_par` (line 135) exhausts memory: three `lake build Slide.Parity` runs were killed by the
  memory cgroup (exit 137) after ≈ 190 s at ≈ 11 GB resident. With (i) fixed and that one `omega`
  replaced by `sorry`, the file compiles in ≈ 40 s under 4.5 GB (scratch test, nothing
  committed), so `r1_par` … `w_par` are fine and `quads_par` is the only obstacle: it needs a
  lighter proof (case split on the flags first, or separate lemmas for `|R2| + |R3|` etc.).

Never run `lake update`, `lake clean`, `lake exe cache get`; if Lake starts compiling `Mathlib.*`
or `Certs.*`, stop. Lake libraries (in `lakefile.toml`): `LN` (globs `LN.+`), `Slide` (globs
`Slide.+`), `PowerProductsSlide` (root).

Tests (discovery tools):

    lake env lean --run Slide/Test.lean check LO CNT [STEP]   # failing hypotheses/specs for n = LO + STEP·i, i < CNT
    lake env lean --run Slide/Test.lean cross LO CNT [STEP]   # one line per n, to diff against:
    scripts/slide_crosscheck.py CL_DIR LO CNT [STEP]          # CL's closure.py (CL_DIR: files of origin/exp/beauty-cl:research/beautiful/cl/)
    scripts/slide_specs.py LO HI [STEP]                       # O(log n) Python mirror of the arithmetic specs (far-range scout)

## Files and owners

| file | owner | content | status |
|---|---|---|---|
| `PowerProducts.lean` | — | immutable specification | never edit |
| `LN/*.lean` | LN | frame (`solution_of_inventory_unsorted`), chains, families, closure lemmas, board count | LEAN |
| `Slide/Layout.lean` | LA | **the construction**: `Params`, `params n`, `start`, `use`, families, free runs, closure, inventory, pieces | definitions (+ `sqp_spec`, LEAN) |
| `Slide/Spec.lean` | LA | the seven specs and their obligations | statements |
| `Slide/Main.lean` | LA | `solution_of_specs`, `slide_theorem`, `slide_of_obligations`, `count_obl` | LEAN |
| `Slide/Test.lean`, `Slide/TestRun.lean` | LA | `#eval` harness, recorded runs | not proofs |
| `Slide/Cover.lean` | LA | `cover_obl : CoverObl` | to do (stage 3) |
| `Slide/Count.lean` | LC | Lemma C3 for the raw heights, `count_adjusted` | LEAN |
| `Slide/Position.lean` | LC | `position_obl : PositionObl`, `bank_obl : BankObl` | in progress |
| `Slide/Balance.lean` | LN | balance layer for arbitrary `Params` (`balance_slide`, `solution_of_slide`), closure part of hnum (`closure_slide`, `T5_exps`) | LEAN |
| `Slide/Pack.lean`, `Slide/Board.lean` | LN | `pack_obl : PackObl`, `board_obl : BoardObl` | LEAN |
| `Slide/Parity.lean` | LN | `parity_obl : ParityObl` | committed (4a379d5) but does not compile: `hFm` (line 52) fails, `quads_par` runs out of memory — not LEAN |
| `PowerProductsSlide.lean` | LA | certificates 3 ≤ n ≤ 4095 + slide design ⟹ `PowerProductConjecture` (conditional) | LEAN reductions |
| `scripts/check_slide.sh`, `scripts/slide_crosscheck.py`, `scripts/slide_specs.py`, `lakefile.toml` | LA | audit, cross-check, scout | — |

Commit only your own files:
`flock /home/user/power-products/.git/slide.lock bash -c 'git add <files> && git commit -q -m "…" -- <files> && git fetch -q origin && git merge -q --no-edit origin/exp/slide-lean && git push -q origin HEAD:exp/slide-lean'`.

## Naming conventions

* Namespace `PowerProducts.Slide`; LN's frame is `PowerProducts.TileFrame` (opened everywhere).
* `P : Params` is the generic parameter record; `params n` the real one. Generic lemmas live in
  `namespace Params` and take hypotheses such as `Position P`, `Parity P`, `P.σ % 2 = 1`.
  Facts specific to the board are stated for `params n` (`(params n).σ = sigma (2 * n)`,
  `(params n).m = classCount (use n) (oddCols (2 * n)) 1 + classCount … 3` hold by `rfl`).
* A spec is `XSpec n : Prop`; its obligation is `XObl : Prop` (in `Slide/Spec.lean`); **the proof
  of the obligation is the theorem `x_obl : XObl`** (`count_obl`, `pack_obl`, `board_obl`,
  `position_obl`, `parity_obl`, `cover_obl`, `bank_obl`). `scripts/check_slide.sh` looks for
  exactly these names and reports which are open.
* `n₀ = 4096` (`Slide.n₀`).

## The specs (`Slide/Spec.lean`; exact statements there)

| spec | one line | obligation | owner / file | status |
|---|---|---|---|---|
| `CountSpec n` | Lemma C3 for `(params n).F, H, m` (LC's `count_adjusted (2n) 2 (use n)`, classes 1, 2, 3) | `CountObl := ∀ n, CountSpec n` | LA, `Slide/Main.lean` | **LEAN** (`count_obl`) |
| `PackSpec n` | `∀ k ∈ oddCols (2n), 3 ≤ use n k ∧ start n k + use n k ≤ height (2n) k` | `PackObl := ∀ n, n₀ ≤ n → PackSpec n` | LN, `Slide/Pack.lean` | **LEAN** (`pack_obl`) |
| `BoardSpec n` | `hcount` for `(params n).pieces`, `start n`, `use n` | `BoardObl := ∀ n, n₀ ≤ n → BoardSpec n` | LN, `Slide/Board.lean` | **LEAN** (`board_obl`) |
| `PositionSpec n` = `Position (params n)` | 8 fields: `c_pos`, `F_lt_a`, `r2`, `r3`, `r4`, `w`, `sq`, `pairs` | `PositionObl := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec n` | LC, `Slide/Position.lean` | open (M), in progress |
| `ParitySpec n` = `Parity (params n)` | `r1Len % 2 = ε`; `r2Len`, `r3Len`, `r4Len`, `wLen` even; `quads`: (#O-dominoes + #V-dominoes + #hole pairs + F) even | `ParityObl := ∀ n, n₀ ≤ n → PackSpec n → PositionSpec n → ParitySpec n` | LN, `Slide/Parity.lean` | open: file exists, does not compile yet (S to repair) |
| `CoverSpec n` | `hnum`: pieces' cells ++ exponents of `T3 ++ T5 ++ T6 ++ Q` ++ pieces' exponents ~ `uncoveredU (2n) (start n) (use n) ++ frameExps (2n)` | `CoverObl := ∀ n, n₀ ≤ n → PositionSpec n → ParitySpec n → CoverSpec n` | LA, `Slide/Cover.lean` | open (L) |
| `BankSpec n` | `2 ≤ K`, `\|κ\| ≤ 10K`, `6n ≤ 10K + c·\|κ\|` (`K = bank.length`, `κ = cB0 − cS0`) | `BankObl := ∀ n, n₀ ≤ n → CountSpec n → PositionSpec n → ParitySpec n → BankSpec n` | LC, `Slide/Position.lean` | open (S–M) |

Reductions that are LEAN now:

* `Slide.solution_of_specs (n) : PackSpec n → BoardSpec n → PositionSpec n → ParitySpec n →
  CoverSpec n → BankSpec n → Nonempty (Solution n)`;
* `Slide.slide_theorem` (the same for all `n ≥ n₀`), `Slide.slide_of_obligations`;
* `PowerProducts.power_products_of_slide_specs`, `PowerProducts.power_products_of_slide_obligations :
  PackObl → BoardObl → PositionObl → ParityObl → CoverObl → BankObl → PowerProductConjecture`.

When every obligation is proved, add to the end of `PowerProductsSlide.lean`:

    theorem power_products_slide : PowerProductConjecture :=
      power_products_of_slide_obligations Slide.pack_obl Slide.board_obl Slide.position_obl
        Slide.parity_obl Slide.cover_obl Slide.bank_obl

(and import the files that hold the proofs).

### Notes for the owners

* **Position** (LC). The fields are exactly what `Main`/`Cover` use. With `σ = sigma (2n)`,
  `τ = tau (2n)` (both odd, `omega` after `unfold sigma tau`) they imply the whole block order of
  CLOSURE.md §4.1 by linear arithmetic. `pairs` is `F ≤ pairs4.length + 2 * apA.length`;
  `Params.length_pairs4` (Main.lean) gives `pairs4.length`, and `apA.length = Σ_{r ∈ Os} r.2 / 2`
  (`simp [apA, Os, apStarts, List.length_flatMap]`). `sq` needs only the lower end
  `r1Start ≤ p²`; use `sqp_spec`.
* **Parity** (LN took it over from CL; `Slide/Parity.lean`, see the audit state above). `r3` is slide (t), `r1` slide (h), `r2` CL's step 3, `r4` the table mod 8 —
  all linear arithmetic over the definitions once `Position` makes the subtractions honest
  (case split on `n % 8`, `n = 8q + r`). `w` and `quads` need the *cell count*: from `PackSpec`,
  LN's `sum_use`, `length_uncoveredU_of`, `card_frameBases`, `card_bases_mod4`, `nO_add_nV`:
  `3·(m − F) + 5F + 6H + 4·quadSum = #bases − #uncovered`, which gives `m mod 2` (for `w`) and
  `#free ≡ 2F (mod 4)` (for `quads`). These are derived, not assumed (reviewer RV).
* **Bank** (LC). `κ` is `Params.κ` of `Slide/Balance.lean`.
* **Cover** (LA). Uses LN's `frameExps_perm_chains`, `run_split`, the family lemmas
  `aTriples_exps`, `aFives_exps`, `cTriples_exps`, `sixes1_exps`, `sixes3_exps`, and LN's
  `closure_slide` (`Slide/Balance.lean`).

## The construction in one page (authoritative: `Slide/Layout.lean`)

`N = 2n`; `σ = sigma N` (least odd > N/4), `τ = tau N` (greatest odd ≤ N/2), `S = (τ − σ)/2 + 1`.
Flags: `ε = [n ≡ 1 (4)]`, `ι = [n ≡ 2 (8)]`, `θ = [n mod 8 ∈ {1,2,4,7}]`, `zv = [n mod 8 ∈ {0,3,5}]`.
Columns: `start n k = 1` for `k = 1` and for `k = p` when `ε = 1`, else `0`;
`use n k = height − start − [k = 1 ∧ n ≡ 6 (8)]`. `m, F, H` = numbers of columns with `use` odd,
`≡ 1`, `≡ 2 (mod 4)`. `p = sqp n` (largest odd `p` with `p² ≤ n`; `sqp_spec`).

Slides: `h = (S + m + ι) % 2`; `c = S − (m + ε + h + ι)`; `a = m − ι − c`;
`x0 = 2σ + 4a + 4ε`; `bLow = 3σ + 2a − 2`; `t6 = [(2a + 1 + 3σ) % 4 ≠ 0]`; `y0 = x0 − 1 − 2·t6`.

| chain | block | start | elements |
|---|---|---|---|
| O | A-run `s` (fives `i < F`, switch `i = F`, `aRest`) | `σ` | `a` |
| O | `e = σ + 2a` (square piece, `ε`) | | `ε` |
| O | C-run `s′` | `cS0 = σ + 2a + 2ε` | `c` |
| O | **R1** (hole `p²` when `ε = 1`) | `r1Start = cS0 + 2c` | `r1Len = c + 2h + 2ι` |
| O | C-run `b′` | `cB0 = τ + 2 + 2h` | `c` |
| O | **R2** | `r2Start = cB0 + 2c` | `r2Len = (y0 − r2Start)/2` |
| O | sixes | `y0` | `4H` |
| O | **R3** | `r3Start = y0 + 8H` | `r3Len = (bLow − r3Start)/2` |
| O | `b` of `aRest`, then of the switch | `bLow` | `a − F` |
| O | **domino** | `domStart = bLow + 2(a − F)` | 2 |
| O | fives' `b + 4` | `domStart + 4` | `F` |
| O | **R4** | `r4Start = 3σ + 4a + 2` | `r4Len = (N + 1 − 2θ − r4Start)/2` |
| O | `N − 1` (`θ = 1`: loose `z`, or in the 1-triple) | | `θ` |
| V | A-run `v` | `2σ` | `a` |
| V | `2e` | `2σ + 4a` | `ε` |
| V | sixes | `x0` | `2H` |
| V | **W** (shortened by `z` when `zv = 1`) | `wStart = x0 + 8H` | `wLen = c + h + ι − 2H − zv` |
| V | `z = wStart + 4·wLen` | | `zv` |
| V | C-run `v′ = s′ + b′` | `cS0 + cB0` | `c` |
| V | `N − 2` (1-triple) | | `ι` |

Closure (all explicit, no search): hole at offset `holeOff = (p² − r1Start)/2` — R1 becomes the two
sides `r1Pieces`, and when the offset is odd the neighbours are the hole pair `holePairs = [p² − 2]`.
`oDom0` = number of O-dominoes; `win = oDom0 % 2`; when `win = 1` the window quad `windowBlock`
takes the bottom V-domino of W and two O-elements at the bottom of R3 (`r3Pieces`, `wPieces`).
`Os`, `Vs` = the free runs as `(start, dominoes)`; `apA` = AP-quad starts (two consecutive
dominoes of one run), `left2` = left-over O-dominoes, `pairs4` = V-dominoes ++ hole pair.
`recuts = (F − |pairs4|)/2`; `fivePairs = pairs4.take F ++ (apA.take recuts).flatMap [x, x+2]`;
`bank = apA.drop recuts`; `Qrest = window ++ pairUp 4 (pairs4.drop F) ++ pairUp 2 left2`;
`Qa = bank.map apBlock`; `Q = Qrest ++ Qa`.
Inventory: `T3 = switch :: aRest ++ cRun ++ [oneTriple if ι]`, `T5 = fives fivePairs`,
`T6 = sixes`; `Fl = T3 ++ T5 ++ T6 ++ Qrest` (mirrored blocks), bank `Qa`.
Pieces: `1^z` (`z = N − 1` if `θ = 1`, else top of W), or `1^(2^t)` (`n ≡ 6`), or none (`n ≡ 2`);
plus `(p²)^e = p^(2e)` (`ε = 1`).

## Deviations from CLOSURE.md (the Lean definition is authoritative)

None changes the mathematics of the slide design; each is a choice the paper leaves open or
states differently.

1. **Explicit closure.** CLOSURE.md Theorem 3 is an existence statement; `closure.py` re-cuts the
   *topmost* consecutive O-dominoes and gives the pairs to the fives in its own order. Lean:
   the AP quads are computed **after** the hole and the window quad have been cut out
   (`Os` holds the post-window runs), the first `recuts` of them (bottom-up, R1 first) are re-cut,
   the fives take `pairs4` first (V-dominoes bottom-up, then the hole pair), then the re-cut
   pairs. So the window quad can never destroy a block that is re-cut afterwards (reviewer RV's
   objection to Theorem 3 (b) as stated does not arise), and the condition "enough pairs" is the
   explicit field `Position.pairs` about the post-window runs.
2. **Hole pair by the offset, not by `n mod 8`.** The hole pair is used iff `holeOff` is odd
   (as in `closure.py`); SQ's Lemma (b) (iff `n ≡ 1 mod 8`) is then not needed for the proof.
3. **Parity switch fixed at the A-triple `i = F`.** TILING3 §7 says "switch one A-triple if
   needed"; Lean: `switch` is the triple `(s_F, v_F)` in the order `(s, b, v)` or `(b, v, s)`,
   chosen by the parity of `Σ D` of all other mirrored blocks. Hence `Position.F_lt_a` asks
   `F + 1 ≤ a` (paper: `F ≤ a`).
4. **`2 ≤ F` is not required** (CLOSURE.md §4.4 lists `2 ≤ F ≤ a`; nothing in the Lean route
   uses `2 ≤ F`).
5. **Block orders** are LN's (`LN/Families.lean`, `LN/LayoutBlocks.lean`), e.g. the window quads
   are written `(r, r+1, r+5, r+6)` / `(r+3, r+4, r+6, r+7)` from `r = r3Start` (`D = −7 / 5`),
   not in the order of LN's round-3 `windowQuad` (`|D| ≈ 4N > 3N`).
6. **Additive definitions.** The C-run is defined from the bottom (`s′_j = cS0 + 2j`,
   `b′_j = cB0 + 2j`, `v′_j = s′_j + b′_j`), the free runs by their starts; the paper's "ends"
   (`v′_j = 2τ − 4ι − 4(c − 1 − j)`, R1 ends at `τ + 2h`, …) are consequences (Cover), not
   definitions. `t6` is computed as `(2a + 1 + 3σ) % 4 ≠ 0` (≡ CL's `(x0 − 1 − bLow) % 4 ≠ 0`).
7. **The square**: `p = sqp n` only (largest odd `p`, `p² ≤ n`), `e = σ + 2a`. `closure.py`'s
   default rule 'auto' falls back to larger squares for small `n`; the Lean definition has no
   fallback (TESTED: the square lies in R1 for every `n ≥ 438`, `n ≡ 1 mod 4`, up to 4·10⁶).
8. `M = 3N` is `6·n`; the bank bound is `10·K`.

CLOSURE.md §6 (TESTED) and the worked example are still placeholders on `exp/beauty-cl`; the
parameters of the Lean layout agree with `closure.py` (commit of `origin/exp/beauty-cl` at the time
of writing) on every `n` compared (below).

## Tests (discovery tools; exact ranges)

* Lean harness `check` (all 17 hypotheses of `solution_of_inventory_unsorted` + the six decidable
  specs, `hnum` by sorting): see the sweep table at the end of this file.
* Cross-check with `closure.py` (which builds and exactly verifies each solution): the lines
  (m, F, H, h, c, a, x0, six start, hole pair, window, z, free runs) agree for n = 4096..4159,
  9001..9016, 20003 + 5i (i < 16), 50001 + 3i (i < 8): 104 values, all eight classes.
* `scripts/slide_specs.py` (Python mirror of the arithmetic specs Position, Parity, Bank, Count;
  agrees with the Lean `decide`s on n = 100..105 and 4096..4111): **no failing field for any n in
  [438, 4 000 000]**; the last failures are `Position.sq` at n = 425, 429, 433, 437.
  So `n₀ = 4096` has a wide numeric margin; nothing suggests a larger threshold is needed.

### Sweep table (Lean harness `Slide/Test.lean`, command `check LO CNT STEP`: n = LO + STEP·i, i < CNT)

Every line was run as `lake env lean --run Slide/Test.lean check LO CNT STEP` (at most 128 values
per process: a single process over thousands of n grows beyond 3 GB). "all" = the 17 hypotheses
of `solution_of_inventory_unsorted` and the six decidable specs (Count, Pack, Board, Position,
Parity, Bank); `CoverSpec` is the hypothesis `hnum`, tested by sorting.

| n | what | failures |
|---|---|---|
| 4096..5119 (all 1024) | the 17 hypotheses only, with the layout *before* it was rewritten with LN's family definitions (same parameters, checked by the closure.py cross-check); not repeated with the current harness | 0 |
| 4096..4111 (`Slide/TestRun.lean`) | all | 0 |
| 5120..5183 (step 1, 64) | all | 0 |
| 5120 + 3i, i < 128 | all | 0 |
| 5504 + 3i, i < 128 | all | 0 |
| 5888 + 3i, i < 128 | all | 0 |
| 6272 + 3i, i < 128 | all | 0 |
| 6656 + 13i, i < 128 | all | 0 |
| 8320 + 13i, i < 128 | all | 0 |
| 10000 + 97i, i < 64 | all | 0 |
| 20000..20015 | all | 0 |
| 50000..50007 | all | 0 |
| 100000..100007 | all | 0 |
| 100..105 (below the threshold, control) | all | failures at every n (BankSpec at all six; PositionSpec and hnum at 101, 104, 105; ParitySpec at 104): the harness does detect failures |

With the current layout that is 16 + 64 + 6·128 + 64 + 16 + 8 + 8 = 944 checks, 922 distinct
n ≥ 4096 (22 values of 5120..5183 occur twice), all true. These are tests, not proofs: the largest
tested n is 100 007, and nothing here replaces the open obligations.
