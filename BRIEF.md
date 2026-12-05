# BRIEF — independent check of Lemma (B), capacity

You are an independent verifier. Your job is to check one lemma from scratch and to try to break it.

## Hard constraints

- Work **only** inside `/home/cody/pp-indep/verify-capacity/`. Create files only here.
- **Do not** read, clone, or fetch `github.com/CodyBurker/power-products`, and do not use any web
  tool. That repository is the author's work and is public; treat it as contaminated. Reading it
  destroys the only thing that makes your check worth anything.
- You have the lemma statement and the construction's input data, and nothing else. That is
  deliberate.
- This is a research check, not a proof-assistant task. Python 3 with stdlib only (numpy/sympy if
  already installed). No Lean.

## Protocol (this is the point of the exercise)

1. **Phase 1 — prediction.** From the definitions below, write your own code and compute every
   quantity. Commit to the local git repo when your numbers are in hand:
   `git add -A && git commit -m "phase 1: independent predictions"`.
   Do this **before** looking at the claimed values in the "Claims under test" section.
2. **Phase 2 — comparison.** Only after that commit, compare your numbers with the claims. Report
   each one as CONFIRMED, DISAGREES (give both numbers), or UNKNOWN.
   If your code and theirs are materially different but your numbers agree to every digit, say so
   explicitly — that is suspicious, not reassuring.

## Definitions (verbatim from the author's outline)

`N = 2n`, `n ≥ 3`.

- A **tile** is a 4-set `{s, 2s, 3s, 6s}` with `s = 4^a·9^b·5^c·7^d > 1000` ("T0" tiles), plus a
  finite fixed patch of 49 tiles below 1000, supplied as `inputs/hybrid_S1000.json`.
- A **gadget** is a pair (tile τ, 7-rough k); its cells are `s·k` for `s ∈ τ`.
- **7-rough** means coprime to 210, i.e. no prime factor in {2,3,5,7}.
- `Φ(x) = #{k ≤ x : k 7-rough}`.
- `G(A) = Σ_τ Φ(⌊A / max τ⌋)`, summed over tiles with `max τ ≤ A`. This counts gadgets with max
  cell ≤ A.
- The construction takes `G = (n − core)/4` gadgets with the **smallest** max cell
  `max(τ)·k`, and sets `A` = the largest max cell among those. (Max cells of distinct gadgets are
  distinct, so the base set is exactly the cells of gadgets with `max(τ)·k ≤ A`.)
- `I = (A, N]` minus the core tops; `|I|` is the leftover exponent-set size.
- `R` = the 7-rough numbers in `(A/6, A]`.

## The lemma, as stated

**(B) Capacity.** One needs `N − A ≥ c_I·N` with an explicit `c_I`; measured `A/N = 0.952–0.955`,
so `|I| ≈ 0.045N`. The proposed proof route:

- `Σ_τ 1/max τ = C/4` with **`C = 2.2931`** (claimed exact for the hybrid tiling);
- error terms `≤ #tiles·O(1) = O(Ψ(A,7))`;
- analytic part: `|Φ(x) − 8x/35| ≤ 1.514`, hence
  `(8/35)·0.965·C/4 = 0.12645 > 1/8`, leaving margin `0.00145·N`, which is claimed to dominate
  `1.514·#tiles(A) + t = O(log⁴ N)`.

## Claims under test — Phase 2 only

Numeric values the author reports:

| range | min |I|/N | min |I| |
|---|---|---|---|
| n ∈ [1000, 6000] | 0.0232 | 67 |
| n ∈ [6000, 10⁵] | 0.0427 | 514 |
| n ∈ [10⁵, 5·10⁵] | 0.0456 | — |
| n ∈ [5·10⁵, 2·10⁶] | 0.0460 | — |

## What to check, in priority order

1. **The constant `C = 2.2931`.** This is load-bearing: the entire margin `0.12645` is proportional
   to it. Sum `1/max τ` over all tiles independently: enumerate T0 tiles (bases `s = 4^a 9^b 5^c 7^d
   > 1000`, `max τ = 6s`) plus the 49-tile patch, compute partial sums to increasing bounds, and
   estimate the tail of the infinite sum. Does it converge to `4C = 9.1724`? To what precision? If
   `C` is wrong, say so loudly — everything downstream inherits it.
2. **The bound `|Φ(x) − 8x/35| ≤ 1.514`.** Compute the true maximum deviation for x up to at least
   10⁷. Is 1.514 a valid bound, and how tight is it? Does the deviation ever exceed it?
3. **The crossover.** Compute `#tiles(A)` as a function of `A`, then find the smallest `n` at which
   `1.514·#tiles(A) + t < 0.00145·N`, and determine whether it holds for **all** larger `n` or only
   up to some point. Report the ratio `error/margin` across a range and where it is worst. This is
   the claim most likely to be wrong: a linear margin against a `log⁴` error is fine asymptotically
   but the crossover is a numerical fact that has to be checked, and the `0.00145` was obtained by
   rounding `0.12645 − 0.125`.
4. **`min |I|/N`** on the four ranges. This needs the core tops from `inputs/cores.json`, whose
   format (`{"t","j","L","R"}`) is not documented in the material you have. If you cannot decode it
   from the definitions, report UNKNOWN for this item and move on — do not guess, and do not fetch
   the author's decoder. Items 1–3 do not need it.

## Deliverable

`REPORT.md` in this directory:

- a one-paragraph bottom line: does the lemma survive independent checking, and where is it weakest;
- a table: claim → CONFIRMED / DISAGREES / UNKNOWN → your number → author's number;
- for anything that disagrees: the smallest counterexample or the exact `n` where it fails;
- an explicit "**what I did not check**" section;
- code paths and how to re-run.

Commit and push nothing. Commit locally. I will read the git timestamps to confirm Phase 1 preceded
Phase 2. Work for at most ~90 minutes; if you run out, write the report with what you have and mark
the rest UNKNOWN rather than guessing.
