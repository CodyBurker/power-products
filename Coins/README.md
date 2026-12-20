# Coins — "coins, crumbs, change" in Lean (Agent K's design B; Lean: agent LF)

Branch `exp/fc-lean`. Library `Coins` (lakefile entry), on top of `LN/` (frame) and the generic
files of `FC/` (`FC/Frame`, `FC/Crumbs`, `FC/Shed`, `FC/Greedy`) only: no import of `Slide/` or
`Free6/`. Source of the construction: `research/beautiful/k6/CANDIDATE_COINS.md` §2 and
`k6/scripts/coins_fc.py` (default mode `--pair`) on `exp/adj6-k-coins`.

Status words: **LEAN** = built after the last edit, axioms printed (propext, Classical.choice,
Quot.sound only); **TESTED** = computation with an evidence record below; anything else is a plan.
**State (2026-12-20):** all five obligations are closed. `Coins.coins_solutions : ∀ n, 4096 ≤ n →
Nonempty (Solution n)` is **LEAN** (`scripts/check_coins.sh --closed` passes: 10 modules, 15 files
clean, 182 theorems on the three standard axioms, five obligations proved). The statement for
every `n ≥ 3`, `PowerProducts.power_products_coins : PowerProductConjecture`
(`PowerProductsCoins.lean`, certificates for `3 ≤ n ≤ 4095`), has been checked **only with direct
`lean`** against the certificate oleans of another worktree (0 errors, standard axioms); it has
**not** been built with `lake build PowerProductsCoins` in this worktree (no certificate build
here). Until `scripts/check_coins.sh --full --closed` has been run, call it "checked directly",
not LEAN.

## Files

| file | content | status |
|---|---|---|
| `Coins/Layout.lean` | the layout as executable definitions (`Params`, `params n`, `T3`, `T5`, `T6`, `Q`, `bank`, `cr`, `Fl`, `switch`) | builds; definitions only |
| `Coins/TestLayout.lean` | harness: `check` (every hypothesis of the frame theorem as a `Bool`), `dump` (inventory for `scripts/fc_verify.py`), `info` | discovery tool, not a proof |
| `Coins/Spec.lean` | the obligations as named Props | builds; definitions only |
| `Coins/Main.lean` | `solution_of_specs`, `coins_of_obligations` (conditional on the five obligations) | LEAN (conditional) |
| `Coins/Count.lean` | LC's Lemma C3 (copy), `count_obl` | LEAN |
| `Coins/Cover.lean` | `cover_obl`: ladders as segments (`oChain`, `vChain`), families as runs (`T3_exps`, `T5_exps`, `T6_exps`), free runs (`closure0`) | LEAN |
| `Coins/Balance.lean` | `balance_obl`: torques of the blocks, `hF`, `hM` (M = 6N), `hsmall`/`hE` from the `T − 1` plain triples of torque `Δ`, `hpar` from `switch` | LEAN |
| `Coins/Room.lean` | **Agent D's** room arithmetic: copy of `research/beautiful/d6/lean/KRoom.lean` (`exp/adj6-d-bounds`, 702afd7), namespace `Coins.KRoom`, import reduced to `LN.TileFrame`: `k_room`, `k_room_sq`, `B.change`, `Q.change`, `B.offset` | LEAN |
| `Coins/Position.lean` | `position_obl`, `capacity_obl`: `kbase`, `ksq` (the layout's numbers satisfy D's hypotheses), `root_spec`, `length_bank_ge` | LEAN |
| `Coins/Final.lean` | `coins_solutions : ∀ n, n₀ ≤ n → Nonempty (Solution n)` | LEAN |
| `PowerProductsCoins.lean` (library `PowerProductsCoins`) | `power_products_coins : PowerProductConjecture`; certificate chain copied from `PowerProductsSlide.lean` (namespace `CoinsCerts`) | checked with direct `lean` only (see above) |
| `scripts/check_coins.sh` | audit: untouched spec/proof/LN, build, placeholder scan, imports (no Slide/Free6), axioms of every theorem, proved/open obligations (`--closed` fails if one is open; `--full` also builds `PowerProductsCoins`) | `--closed` passes; `--full` not run here |

Change in `FC/` made for this library: the square's exponent is now a parameter `e` of
`FC.squarePieces`, `FC.pieces`, `FC.solution_of_crumbs`, `FC.solution_of_crumbs_unsorted`
(`(p²)^e = p^(2e)`; Agent C: `e = n`, Agent K: `e = σ`). `scripts/fc_verify.py` reads the
exponent from the header (sixth field, default `n`).

## The layout (`Coins/Layout.lean`)

`N = 2n`, `σ = sigma N` (bottom of O), `τ = tau N` (V = `2σ, 2σ+4, …, 2τ`), `p = root N` (largest
odd `p` with `p² < N`), `T, F, H = classCount (FC.use3 n p) (FC.cols3 N) 3, 1, 2`.
`a₀ = σ + 2·dn`, `b₀ = 2a₀`, `Δ = 4⌈T/2⌉`, `E = a₀ + Δ + 2T`, `om = b₀ + Δ + 4T`,
`de = E + 6F + Δ`, `top = p²` (if `d = −1`) or `N + 1`.

O, from the bottom: `[σ]` (d = −1) · x (`T`) · gap (`T mod 2`) · y (`T`) · a, b, c (`3F`) ·
gap (`Δ/2 − 4H`) · the sixes' O-dominoes (`4H`) · d (`F`) · top run · `[p²]` · run above `p²`
(d = −1). V: `[2σ]` (d = −1) · the sixes' V-dominoes (`2H`) · gap (`(Δ − 8H)/4`) · w of the
triples (`T`) · w of the fives (`F`) · top run.

Blocks: `tri i = tripleBlock xᵢ yᵢ` (torque `Δ`), `five i = fiveB a b c d w`, `six j = sixB
(b₀+8j) (de−4−4j) (de−4−4H−4j)` (K's orders). Free runs `Os` (3 or 4), `Vs` (2), cut by
`FC/Shed`: coins `bank = apO Os` (AP quads, the frame's bank), domino quads
`dquads = pairUp 4 (dom4 Vs) ++ pairUp 2 (left2 Os)`, crumbs `crumbsOf Os Vs 0` (+ `2^t` when
`d = +1`), sorted, the largest on the cell 1. Parity: `switch` = the total torque with plain
triples is odd; then the last triple is `triOdd` (order `w, x, y`). Scale: `Fl = T3 ++ T5 ++ T6
++ dquads`, bound `M = 6N`; the signs are found by the frame's greedy (`FC.solution_of_crumbs_unsorted`).

Differences from `coins_fc.py` (no rule of §2 changes): V-dominoes are paired along the whole
ladder (K: inside a run first); blocks are in the frame's `pairBlock` order, so a V-coin has
torque 16 instead of 0 and sits on the scale; adjacent free runs are not merged (matters only if
a family is empty); **the balance is the offset greedy, not notes and change** — the crumbs'
torque is a fixed offset on one side, which costs the small n (see below).

## Validation of the layout (TESTED, step 1)

Commands (128 values per process):
`lake env lean --run Coins/TestLayout.lean check lo cnt [step]` and
`lake env lean --run Coins/TestLayout.lean dump lo cnt [step] | python3 scripts/fc_verify.py -q`.
`check` evaluates, on the Lean definitions: `pos` (I3 `8H ≤ Δ`; I1 `om + 4F ≤ 2τ + 4`;
I2 `de + 2F ≤ top`; `top ≤ N + 1`; `T ≥ 1`), `room` (`FC.Room`), `r10` (`#cr ≤ 10`), `l3 l5 l6 l4`,
`c3 c5 c6`, `hexps` (by sorting), `hF`, `hK`, `hg` (sorted greedy of `FC.solution_of_crumbs`),
`hM` + `hsmall` (with `M = 6N`), `hE`, `hpar`. `fc_verify.py` packs the columns as the frame
does, balances (offset greedy, then the bank) and checks the result exactly against the original
statement (1..2n once each, n powers, equal products prime by prime). No search, no fallback.

| range | values | `check` failures | exact check |
|---|---|---|---|
| 4096..4351 | 256 | 0 | 256 ok |
| 5000 + 7i, i < 128 | 128 | 0 | 128 ok |
| 8185..8200, 16378..16393, 65530..65545 | 48 | 0 | 48 ok |
| 30000 + 13i, i < 32 | 32 | 0 | 32 ok |
| 100000..100007, 250000..250003 | 12 | 0 | 12 ok |
| **all n ≥ 4096 tested** | **476** | **0** | **476 ok** |
| 181..1200 | 1020 | 108 (below) | 1011 ok, 9 failures |

Failures in 181..1200 (all below n₀ = 4096, where certificates are used):
* `hsmall` with the crude `M = 6N`: 104 values, the last one n = 287 (`hg` itself never fails);
* `hE` (crumbs' torque too large for the offset): n = 186, 206, 222, 242, 250, 271, 302, 366,
  398 — exactly the 9 values where the exact check fails ("bank: residual unreachable");
* `room` (the frame wants three spare cells in column 1): 186, 206, 222, 242, 250, 302, 366, 398,
  462;
* `pos`, `r10`, `hexps`, counts, `hF`, `hK`, `hg`, `hM`, `hpar`: never.
Every n ≥ 399 is exactly verified; every n ≥ 463 passes every check. K's own builder (crumbs on
alternating sides, notes and change) works from 181: the nine failures are the price of the
offset theorem, not of the layout.

Sample statistics (404 values n ≥ 4096): crumbs 1..9; max torque(cr)/N = 25.0; max |D|/N = 1.97;
least I1 slack 0.032 N; the parity switch is used in 190 of 404.
Control: changing one exponent of the dump makes the exact check fail.

## Obligations (step 2: `Coins/Spec.lean`, `Coins/Main.lean`)

`solution_of_specs` and `coins_of_obligations` (**LEAN**, conditional): for `n ≥ n₀ = 4096`,
`Position`, `Capacity`, `CoverSpec`, `BalanceSpec` of `P = params n` give `Nonempty (Solution n)`
by `FC.solution_of_crumbs_unsorted`. Proved in `Main` from the definitions: shapes, demand
(`T, F, H` are the class counts by definition), `hsplit`, `hQ`, `hK`, `#cr ≤ 10`, `FC.Room`.

| obligation | statement | status |
|---|---|---|
| `CountObl` | `∀ n, CountSpec n` (Lemma C3, shape of `count_adjusted`, j = 2) | **LEAN**: `count_obl` (`Coins/Count.lean`; LC's lemma copied from `Slide/Count.lean`) |
| `PositionObl` | `n ≥ n₀ → CountSpec n → Position P`: I1 `om + 4F ≤ 2τ + 4`, I2 `de + 2F ≤ top`, I3 `8H ≤ Δ`, `1 ≤ T`, square window | **LEAN**: `position_obl` (`Coins/Position.lean`, by Agent D's `k_room`, `k_room_sq`) |
| `CapacityObl` | `… → Capacity P`: `Δ + 20 ≤ 10·#bank`, `45N ≤ T·Δ` | **LEAN**: `capacity_obl` (`Coins/Position.lean`, by D's `B.change`, `Q.change`, `B.offset` and `length_bank_ge`) |
| `CoverObl` | `n ≥ n₀ → Position P → CoverSpec P` (`hexps`) | **LEAN**: `cover_obl` (`Coins/Cover.lean`) |
| `BalanceObl` | `… → BalanceSpec P`: `hF`, `hM` (M = 6N), `hsmall`, `hE`, `hpar` | **LEAN**: `balance_obl` (`Coins/Balance.lean`) |

Notes on the proofs. `Position` is stated with `P.om = 2a₀ + Δ + 4T`, `P.de + 2F = a₀ + 2Δ + 2T
+ 8F`, `P.Δ = 4·((T+1)/2)` (= D's `2T + 2(T mod 2)`), `P.top = p²` or `N + 1` (D's I2 for d = −1
gives `≤ p² + 1`; both sides are odd). `hsmall` and `hE`: the `T − 1` plain triples have torque `Δ ≤ 10K` (`K = #bank`,
by `Capacity.change`), so the small weight plus the bank is `(T − 1)Δ + 10K ≥ TΔ ≥ 45N`
(`Capacity.offset`), which is `≥ M = 6N` and `≥` the crumbs' torque (ten crumbs on levels `≤ 9`:
`FC.torque_le_of_le_ten`). `Capacity.change` also gives `K ≥ 2` (`hK`). `hpar`: the last triple
in the order `w, x, y` changes the torque by an odd number.

Threshold. `n₀ = 4096` is kept (the certificates reach 4099, so nothing is gained by lowering).
Where it is used: `ksq` (the square window `32p ≤ n`), D's `k_room`/`B.offset` (D states them
from 1024 / 3072), and the crude bound `M = 6N` in `hsmall`. D's estimate is that the room
arithmetic alone would allow `n₀ = 3072`; the tests above say the layout itself passes every
check from 463. Not attempted.

## Audit (2026-12-20, head `f580a6b` + this README)

`scripts/check_coins.sh --closed`:
```
== (a) ok: existing proof identical to origin/master (930b00c); LN/ identical to origin/exp/slide-lean (1d9d65b)
== (b) ok: 10 modules of Coins/
== (c) ok: 15 files clean
== (d) ok: imports stay inside Coins/, FC/{Frame,Crumbs,Shed,Greedy}, LN/ (no Slide/, no Free6/)
       ok: 182 theorems, axioms within {propext, Classical.choice, Quot.sound}
== (e) proved: CountObl, PositionObl, CapacityObl, CoverObl, BalanceObl
       Coins.coins_solutions : ∀ n, 4096 ≤ n → Nonempty (Solution n) is PROVED
ALL COINS CHECKS PASSED (Coins only; run with --full for PowerProductsCoins)
```
Root file: `LEAN_PATH="$(lake env printenv LEAN_PATH):<slide-lean worktree>/.lake/build/lib/lean"
lean PowerProductsCoins.lean` — no error; `power_products_of_large`, `power_products_coins`:
propext, Classical.choice, Quot.sound. **To do by whoever has a certificate build:**
`scripts/check_coins.sh --full --closed`.

Sizes: `Coins/` 1924 lines (of which `Count` 369 is LC's lemma, `Room` 167 is D's, `TestLayout`
124 is the harness); generic `FC/` files used: Frame, Crumbs, Shed, Greedy.
