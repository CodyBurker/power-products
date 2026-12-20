# CoinsN — "coins, crumbs, change" balanced BY RULE (K's rule; Lean: agent LF)

Branch `exp/fc-lean`. Library `CoinsN` (lakefile entry), on top of `Coins/` (layout of the three
families, counts, room, cover — unchanged, audited at `9facc66`), `FC/Crumbs`, `FC/Shed` and
`LN/`. Source of the rule: `research/beautiful/k6/CANDIDATE_COINS.md` §2 items 5–7 and
`k6/scripts/coins_fc.py` on `exp/adj6-k-coins` (fe4ce33); identities as in K's `Foursome.lean`,
`Change.lean`.

Status words: **LEAN** = built after the last edit, axioms printed (propext, Classical.choice,
Quot.sound only); **TESTED** = computation with the evidence record below.

**State (2026-12-20).** `CoinsN.rule_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n)` is
**LEAN**, and `scripts/check_coinsn.sh` passes (see "Audit"). In this proof every side is given
by the rule; no greedy scale and no search (checked on the dependency closure by the script,
part (f)). The statement for every `n ≥ 3`, `PowerProducts.power_products_coins_notes :
PowerProductConjecture` (`PowerProductsCoinsNotes.lean`, certificates for `3 ≤ n ≤ 4095`), has
been checked **only with direct `lean`** against the certificate oleans of another worktree
(0 errors, standard axioms); `scripts/check_coinsn.sh --full` has **not** been run here (no
certificate build in this worktree).

## The rule, as it is in Lean (`CoinsN/Layout.lean`, `LR`)

1. Triples `tri i` (all of torque `Δ`): sides `+ − + − …`.
2. Fives: `+ − − + …` (`fivesR`). Sixes: `+ − …` (`sixesR`).
3. Domino quads in the order of torque `x + 2d − y` (`dqB`), O first, then V: `+ − …`
   (`dquadsR`). V-coins and O-coins in the order of torque 0.
4. Crumbs on column 1, the largest on the cell 1, then 2, 4, …, sides alternating
   (`CoinsN.scrumbs`; torque `storque`).
5. `R0` = what is left: `Δ·(T mod 2)` + fives + sixes + domino quads + crumbs. If `R0` is odd
   (`sw`), the last triple is taken in the order `(w, x, y)` (torque `x + 2y`, odd), on the side
   that lowers `|R0|` (`swSide`); `R1` is the total after that.
6. Notes: `k = ⌊(|R1| + Δ) / 2Δ⌋` triples change side — the first `k` of the side of `R1`
   (`noteSign`, `notesR`).
7. Change: the even remainder `r`, `|r| ≤ Δ` (`afterNotes_le`), is paid by the first O-coins in
   the orders of torque `10, …, 10` and `8, −6` / `10, −6` / `6` / `8` (`change`, `pay`,
   `coinB`).

Free part (K's, differs from `Coins/Layout.lean`): adjacent free runs are joined and empty ones
dropped (`merge`); `p²` is cut out of whichever O-gap contains it (`cut`); each V-run is cut into
V-coins and at most one domino (`vstarts`, `vleftover`). On the tested range the Lean layout
agrees with `coins_fc.py` in every recorded number (below). The crumbs are sorted by insertion
sort so that the kernel can evaluate them (`Small.lean`).

## Files

| file | content | status |
|---|---|---|
| `Change.lean` | sides (`sg`, `turn`, `alt`), `notes_sum`, `afterNotes_le`, `change_sum`, `pay_sum`, `payCoins_rel`, **`notes_and_change`**: notes of equal torque `Δ`, coins, an even remainder ⇒ explicit sides with total 0, under `NotesFit` (the notes that change side exist) and "the change is at most the coins"; `change_small` (`≤ Δ/10 + 2` coins) | LEAN |
| `Signs.lean` | **`foursome`** (torques in arithmetic progression with `+ − − +` cancel in fours), `alt_const`, `notesFit_of_lt` (`|R| < m·Δ ⇒ NotesFit`) | LEAN |
| `Frame.lean` | `solution_of_inventory_orders` (LN's frame with the chosen orders given explicitly), crumbs on alternating sides (`scrumbPiece`, `storque`, `storque_bounds`: `−25B ≤ · ≤ 20B` for ten crumbs `≤ B`), `Tray` (column 1 may be full), **`solution_of_orders`** | LEAN |
| `Layout.lean` | the free part and all sides as executable definitions (`Os`, `Vs`, `bank`, `cr`, `Qc`, `R0`, `sw`, `R1`, `LR`) | builds; definitions only |
| `Main.lean` | **`solution_of_rule`**: for every `n ≥ 2`, `Tray`, `CoverN`, `sw → 1 ≤ T`, `NotesFit`, change `≤` coins ⇒ `Nonempty (Solution n)` | LEAN |
| `Small.lean` | `rule_11`, `rule_14`, `rule_37`, `rule_39`, `rule_181`: the five hypotheses evaluated by the kernel (`decide +kernel`; standard axioms) | LEAN |
| `Cover.lean` | `cover_n` (from `Coins.cover_spec`: same families, same free members; `merge_members`, `Os_eq`, `vrun_perm`, `closureN`), `length_cr_le` (≤ 10 crumbs), `bank_ge` | LEAN |
| `Balance.lean` | **`fits`**: `NotesFit` and the change, from room, capacity, cover (table below) | LEAN |
| `Final.lean` | **`rule_solutions`** | LEAN |
| `TestLayout.lean` | harness: `check` (the hypotheses as `Bool`s), `dump` (for `scripts/rule_verify.py`), `info` | discovery tool, not a proof |
| `PowerProductsCoinsNotes.lean` (library `PowerProductsCoinsNotes`) | `power_products_coins_notes : PowerProductConjecture`; certificate chain copied from `PowerProductsCoins.lean` (namespace `CoinsNCerts`) | checked with direct `lean` only |
| `scripts/check_coinsn.sh` | audit (below) | passes; `--full` not run here |
| `scripts/rule_verify.py` | exact check of a dumped solution (packs the columns as the frame does, balances nothing) | discovery tool |

Untouched: `Coins/`, `FC/`, `LN/`, `PowerProductsCoins.lean`, `scripts/check_coins.sh` (the
script compares them with `9facc66`). `lakefile.toml`: two library entries added.

## The balance (`Balance.lean`) against `Coins/Balance.lean`

`Coins/`: obligation `BalanceSpec` with five fields (`hF`, `hM`, `hsmall`, `hE`, `hpar`) for the
sorted greedy scale (`FC.solution_of_crumbs_unsorted`, `LN/Greedy`, `greedy_of_sorted`), the
crumbs a one-sided offset; the signs exist but are not described. 279 lines.

`CoinsN/`: two hypotheses (`NotesFit`, change `≤` coins), every sign explicit. `Balance.lean`,
180 lines with its table; the proof `fits` is five bounds and one line of `linarith`:

| part | sides | what is left | bound |
|---|---|---|---|
| fives, torque `A − 2i` (`five_step`) | `+ − − +` | `foursome`: one torque and one step | `6N + 2` |
| sixes, constant torque (`six_D`) | `+ −` | `alt_const`: `H mod 2` of them | `3N` |
| domino quads, at most three (`length_dqs_le`) | `+ −` | all | `3(N + 4)` |
| crumbs, at most ten, alternating | | `storque_bounds` | `25N` |
| the switched triple | | torque `x + 2y`, `x + y ≤ N` | `2N` |

`|R1| ≤ Δ + 39N + 14 < (T − 1)·Δ` by `45N ≤ T·Δ` (`Coins.Capacity.offset`, unchanged) and
`Δ ≤ N`, for `N ≥ 8`: so **`n₀ = 4096` closes with the existing capacity** (the margin is
`6N − 2Δ − 14`, not tight). Change: `≤ Δ/10 + 2` coins and `Δ + 20 ≤ 10·#coins`
(`Capacity.change`, `bank_ge`). Cover enters only as "every exponent is `≤ N`".

## Validation (TESTED; 2026-12-20, after the last change of `Layout.lean`)

`lake env lean --run CoinsN/TestLayout.lean check lo cnt [step]` evaluates all hypotheses of
`solution_of_rule` and the balance; `dump … | python3 scripts/rule_verify.py -q` checks the
solution exactly (unique use of `1..2n`, equal prime exponents).

| range | checks pass | exactly verified |
|---|---|---|
| `n = 11, 14, 37, 39` | 4 / 4 | 4 / 4 |
| `[181, 1200]` | 1020 / 1020 | 1020 / 1020 |
| `[3, 180]` | 129 / 178; fail: 3–10, 12, 13, 15–19, 21, 23–34, 36, 38, 41, 42, 47, 52, 53, 55, 57, 59, 61, 63, 64, 70, 73, 74, 77, 78, 81, 106, 180 — the failure set of `coins_fc.py` | 129 |
| `n ≥ 4096`: 4096..4351, 5000 + 7i (i < 128), 8185..8200, 16378..16393, 65530..65545, 30000 + 13i (i < 32), 100000..100007, 250000..250003 | 476 / 476 | 476 / 476 |

`R0`, switch, number of notes, change, crumbs, domino quads agree with `coins_fc.py` for all 1149
successes in `[3, 1200]` and the 464 compared values `≥ 4096` (comparison made before the crumb
sort was changed from merge sort to insertion sort; the Lean `info` output is identical before
and after). Controls: flipping one sign of a block, or swapping two crumbs, makes the exact
check fail. `n = 11`: `1^14 · 3^7 · 4^15 · 8^21 · 10^22 · 12^11 = 2^17 · 5^9 · 6^18 · 16^19 ·
20^13`.

Kernel-checked instances (`Small.lean`, LEAN): `n = 11, 14, 37, 39, 181`. `decide +kernel` at
`n = 1000` takes about 20 s (measured once, not committed); the range `181 ≤ n ≤ 4095` could be
taken from certificates to the rule this way, at an estimated 100 CPU hours (not done).

## Audit

`scripts/check_coinsn.sh` (sibling of `check_coins.sh`): (a) spec checksum, existing proof
identical to `origin/master`, `LN/` identical to `origin/exp/slide-lean`, the audited Coins proof
identical to `9facc66`; (b) build of the modules of `CoinsN/` (`--full`: also
`PowerProductsCoinsNotes`); (c) placeholder scan of `CoinsN/`, `Coins/`, the FC files, the root;
(d) imports (no `Slide/`, no `Free6/`), `#print axioms` of every theorem of `CoinsN/` and of the
main theorems; (e) type of `rule_solutions` (`--full`: of `power_products_coins_notes`);
(f) **by rule**: the dependency closure of `rule_solutions` inside this repository contains no
module `*.Greedy` and no constant `greedy*`, `solution_of_crumbs*`,
`solution_of_inventory_offset`, `solution_of_inventory_unsorted`, `BalanceSpec` (the same query on
`Coins.coins_solutions` lists 19 such constants).
