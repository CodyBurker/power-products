# Independent check of Lemma (B) (capacity), Power Products

Phase 1 numbers committed at **2026-12-05 17:18:17 UTC** (`c5d7903`, "phase 1: independent
predictions"), before this comparison was written (`git log --format='%H %ci %s'`). No web tool and
no access to the author's repository were used; everything below is computed from
`spec/research/*.md` + `inputs/*.json` inside this directory.

## Bottom line

Lemma (B) **survives**: the load-bearing constant is right, the crossover is real and lands well
below the range where the analytic argument is invoked, and the two large-`n` capacity numbers
reproduce. Two of the four claims are nonetheless *wrong as printed*: the
quoted `C = 2.2931` (and `4C = 9.1724`) is a mis-rounding of the exact `2.2933420816`
(`4C = 9.1733683`), and the bound `|Φ(x) − 8x/35| ≤ 1.514` is **false** — the sharp constant is
`53/35 = 1.5142857…`, attained at every `x ≡ 199 (mod 210)`. Both errors are numerically harmless
(together they move the error term by ~4·10⁻² at the crossover) but they are errors, and in a proof
they have to be corrected. The weakest point of the lemma is not the constant but the *step*
`A ≤ 0.965N`: the construction's own `A` exceeds `0.965N` for 59 values of `n` in [1992, 3164]
(max `A/N = 0.96912` at `n = 2040`) and exceeds `0.955N` for 2053 values below `n = 5500`, so
`c_I = 0.035` is a genuinely asymptotic statement, not a global one. My exact reconstruction of `A`
makes `|I|/N` *larger* than the author's by 16–31 cells at small `n` (the parity-swap gadget is not
in my model), so I do not reproduce the two small-`n` rows; I mark them UNKNOWN rather than
DISAGREES.

## Table

| # | claim | verdict | my number | author's number |
|---|---|---|---|---|
| 1 | `Σ_τ 1/max τ = C/4`, hybrid tiling | **CONFIRMED** (identity), printed value mis-rounded | `Σ = 0.5733355203930`, `C = 19660913399/8573040000 = 2.2933420815720` | `C = 2.2931`, `4C = 9.1724` (exact rational is right; the 4-dp decimal is low by 2.4·10⁻⁴) |
| 2 | `|Φ(x) − 8x/35| ≤ 1.514` for all `x` | **DISAGREES** | max = `53/35 = 1.5142857…` at `x ≡ 199 (mod 210)`; true sup = 1.51429 | 1.514 |
| 3 | `1.514·#tiles(A) + t < 0.00145·N`; crossover; holds for all larger `n` | **CONFIRMED** | first `n = 83 769` (t = tail), 76 745 (t=0), 94 340 (t=(8/35)#tiles); holds at all 3244 jump points up to `A = 10¹²` and asymptotically beyond; worst ratio error/margin = 21.6 at `n = 1067`, 0.88 at `n = 10⁵`, 0.096 at `n = 2·10⁶` | margin `0.00145·N`; `O(log⁴N)` |
| 4a | min #I/N, `n ∈ [10⁵, 5·10⁵]` | **CONFIRMED** | 0.04564 | 0.0456 |
| 4b | min #I/N, `n ∈ [5·10⁵, 2·10⁶]` | **CONFIRMED** | 0.04603 | 0.0460 |
| 4c | min #I/N = 0.0427, min #I = 514, `n ∈ [6000, 10⁵]` | **UNKNOWN** (not reproduced, not refuted) | 0.0440 / 530 | 0.0427 / 514 |
| 4d | min #I/N = 0.0232, min #I = 67, `n ∈ [1000, 6000]` | **UNKNOWN** (not reproduced, not refuted) | 0.0271 / 83 | 0.0232 / 67 |

(`#I` = `|I|`; pipes cannot appear inside a table cell.)

---

## 1. The constant C

`s` ranges over `4^a 9^b 5^c 7^d`, i.e. the 7-smooth numbers with **even** 2- and 3-adic valuations.
That family factorises over the four primes, so

```
Σ_{all s} 1/s = (1/(1−1/4))(1/(1−1/9))(1/(1−1/5))(1/(1−1/7)) = (4/3)(9/8)(5/4)(7/6) = 35/16.
```

The infinite background sum therefore has a **closed form** — there is no tail to estimate, it is
exactly `35/16 − Σ_{s≤1000} 1/s`. Hence

```
Σ_τ 1/max τ = Σ_patch 1/max τ + (1/6)(35/16 − Σ_{s≤1000} 1/s)
            = 0.5688670325 + 0.0044684879 = 0.5733355204      (exactly 19660913399/34292160000)
C = 4·Σ 1/max τ = 19660913399/8573040000 = 2.2933420815720
4C = 9.1733683262880
```

Structural checks I ran first (all pass):

* `#{s = 4^a9^b5^c7^d ≤ 1000} = 49` — exactly as many T0 tiles below the threshold as there are
  patch tiles, so the patch re-tiles the union `{s,2s,3s,6s : s ≤ 1000}` instead of adding tiles.
* the 49 patch tiles cover exactly those `4·49 = 196` elements, with no repeats;
* every patch tile is a multiplicative parallelogram (`a·d = b·c`);
* all tile maxima are distinct (patch ≤ 5880 < 6144 = smallest T0 max), so gadget max cells are
  distinct (a 7-smooth part is unique), which is what the construction needs.

So the hybrid family is a genuine partition of all 7-smooth numbers and `C` is exact. My derivation
is a different computation from the author's (closed-form geometric series + explicit `Fraction`
patch sum vs. their `C_inside/C_tail` decomposition), and it agrees with the exact rational stored
in `inputs/hybrid_S1000.json` **to all 16 digits**. I flag that as *expected, not corroborating*:
the input file contains `C`, `C_inside`, `C_tail`, so the value was visible. What is independently
established is the arithmetic itself, which is a finite rational identity, and the tiling structure.

Truncation deficits if you estimate by partial sums instead (from `results_phase1.json`):
`Y=10⁴ → 7.6·10⁻⁴`, `10⁶ → 1.8·10⁻⁵`, `10⁹ → 4.7·10⁻⁸` — an estimate to 4 decimals needs
`Y ≳ 10⁷`.

**The printed numbers are off.** `C = 2.2931` is a truncation of 2.2933 (correct at 4 dp), and
`4C = 9.1724` should be `9.17337`. Relative error `1.05·10⁻⁴`. `2.2931` is exactly what a *partial*
sum gives: truncating the background at `s ≤ 3·10⁵` gives `C = 2.29314`, at `s ≤ 10⁶` gives
`2.293269` (and only at `10⁷`, `2.2933318`). So the quoted constant looks like a numerically
truncated sum rather than the closed-form value; the closed form is exact and is the value to use.
Consequence for the margin:
`(8/35)(C/4)(0.965) − 1/8 = 0.00146143` with the exact `C`, but `0.00144809` with the quoted
`C = 2.2931`. The pair "`C = 2.2931` ⇒ margin `0.00145`" is therefore internally inconsistent at
the `1.3·10⁻⁶` level — the quoted `0.00145` is only valid with the exact `C`.

## 2. The deviation bound

`Φ(x) = 48q + pref[r]` for `x = 210q + r`, and `8·210/35 = 48` **exactly**, so
`D(x) = Φ(x) − 8x/35` satisfies `D(x+210) = D(x)`: it is exactly 210-periodic. The maximum over all
`x` is therefore attained on `1..210` and can be read off in one line:

```
max D = +53/35 = 1.514285714…   at x ≡ 199 (mod 210)     (Φ(199)=47, 8·199/35 = 45.4857…)
min D = −45/35 = −1.285714…     at x = 10
```

The claimed bound 1.514 is **violated**, by `1/3500 = 2.9·10⁻⁴`, at `x = 199, 409, 619, …` — i.e.
infinitely often, though never by more. A direct scan to `2·10⁷` confirms the maximum is at 199
(`results_phase1.json`, `sec2`). Sharpen to `53/35 ≤ 1.5143` (or `1.515`). Effect on claim 3: the
error term grows by `(53/35 − 1.514)·#tiles(A) ≈ 2.9·10⁻⁴·150 ≈ 0.04` at the crossover — nil.

## 3. `#tiles(A)` and the crossover

`#tiles(A) = #{patch tiles with max ≤ A} + #{s > 1000 : 6s ≤ A}` (exact, from the same tiling).

| A | 6·10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ | 10⁹ | 10¹² |
|---|---|---|---|---|---|---|---|---|
| `#tiles(A)` | 49 | 60 | 132 | 252 | 439 | 717 | 1104 | 3244 |
| `Σ_{maxτ>A} 1/maxτ` | 4.5e-3 | 3.0e-3 | 5.0e-4 | 7.9e-5 | 1.2e-5 | 1.6e-6 | 2.3e-7 | 4.9e-10 |

Growth is `≈ (ln(A/6))⁴/229 + 49`, i.e. `O(log⁴ N)`, as claimed.

With `A = 0.965N` and error `= 1.514·#tiles(A) + (8/35)·A·Σ_{maxτ>A}1/maxτ`:

| n | 6·10³ | 6·10⁴ | 8.4·10⁴ | 10⁵ | 2·10⁵ | 10⁶ | 2·10⁶ | 10⁷ |
|---|---|---|---|---|---|---|---|---|
| `#tiles` | 63 | 136 | 152 | 160 | 195 | 297 | 353 | 510 |
| error | 102.7 | 218.2 | 243.0 | 255.5 | 310.4 | 470.2 | 557.2 | 801.5 |
| margin `0.00145·2n` | 17.4 | 174 | 243.6 | 290 | 580 | 2900 | 5800 | 29000 |
| **error/margin** | **5.90** | 1.25 | 0.997 | 0.881 | 0.535 | 0.162 | 0.096 | 0.028 |

* First `n` with `error < margin`: **83 769** with `t = (8/35)A·tail(A)`; **76 745** with `t = 0`;
  **94 340** with `t = (8/35)·#tiles(A)`. Insensitive to the (undocumented) `t`, and all below `10⁵`.
* **"For all larger n":** I tested every jump point of `#tiles` (the only place the left side can
  increase faster than the right) up to `A = 10¹²` — 3244 points — and the ratio is `< 1` at every
  one of them above the crossover. Beyond `A = 10¹²`, `d(error)/dn / d(margin)/dn = 1.2·10⁻⁶`, so
  the inequality can never fail again. **Universal from `n = 83 769` on.**
* Worst ratio over `n ≥ 1000`: **22.5 at `n = 1000`** (21.6 at the worst jump point, `n = 1067`),
  decreasing monotonically thereafter; over `n ≥ 10⁵`:
  0.88 (at `n = 10⁵`). So the analytic bound *does* cover exactly the range where it is invoked
  (`n > 10⁵`), with ~12 % slack, and the crossover is a genuine numerical fact rather than an
  asymptotic wish.
* The margin coefficient `0.00145` checks out as a conservative rounding of the exact
  `0.00146143` (α = 0.965, exact `C`) — see the caveat in §1 about which `C` it is consistent with.

**Caveat on `A ≤ 0.965N`** (the weakest link). Computing the construction's `A` exactly (sieving
all gadget max cells, §4) gives `A/N` values up to **0.96912 at n = 2040** (core = `4t+j`
convention; the other convention, `A` = the `(n−j)/4`-th cell, gives 0.97293 at `n = 2032` — both
violate the bound); `A/N > 0.965` for 59
values of `n` in [1992, 3164], and `A/N > 0.955` for 2053 values with `n ≤ 5500`. For `n ≥ 5501`,
`A/N ∈ [0.9462, 0.9539]`. So `A ≤ 0.965N` is *measured* false at 59 small values of `n`
(1992–3164) — the analytic route can only prove it for `n ≳ 8.4·10⁴`, since that is where the error
term first fits under the margin. Neither breaks an asymptotic lemma, but the write-up's "measured
`A/N = 0.952–0.955`" is a large-`n` statement that is false below `n ≈ 5500`, and `c_I = 0.035` is
a theorem only for `n` beyond the crossover, not a global constant. Also unmodelled: the parity swap (`A` can only increase by ~1 gadget spacing, ≈ 8
cells of `A` at `n = 10⁶`) — absorbed by the 0.00146N margin for large `N`.

## 4. `min |I|/N` (partly UNKNOWN)

I rebuilt the construction's `A` exactly: all gadget max cells `m·k` (`m` a tile maximum, `k`
7-rough) up to `4.9·10⁶` are sieved into a set; `A` is the `G`-th smallest with
`G = (n − core)/4`. `core` is taken from `inputs/cores.json` (`t`, `j` fields only).

| range | mine | author | verdict |
|---|---|---|---|
| [10⁵, 5·10⁵] | **0.04564** (n = 110 708) | 0.0456 | CONFIRMED |
| [5·10⁵, 2·10⁶] | **0.04603** (n = 502 872) | 0.0460 | CONFIRMED |
| [6000, 10⁵] | 0.04396 / 0.04522; min #I = 530 / 546 | 0.0427; 514 | UNKNOWN |
| [1000, 6000] | 0.02707 / 0.03088; min #I = 83 / 98 | 0.0232; 67 | UNKNOWN |

The two large ranges agree to the digit quoted, which is a real check of `A` (they are set by the
counting `G(A)` alone). For the two small ranges my `A` is systematically **smaller** than theirs
(my `|I|` larger by 16–31 cells) — the size of one parity swap. That is consistent with the
unmodelled "one parity swap if `#odd(E)` is odd" rule, and it means I cannot refute the claimed
minima, only fail to reproduce them.

`cores.json` cannot be decoded from the material given. `t` and `j` are readable, but the core size
must satisfy `4 | (n − core)`, and `4t + j` fails that for three of the four residue classes
(`n mod 4 = 1,2,3`), so the `L/R` structure (`[m, ["c", i]]`, `[m, ["t", i]]`) must encode something
more. I did **not** guess a decoder and did not fetch the author's — hence UNKNOWN, as the brief
allows.

## What I did not check

* **`G(A)` against the author's `A` per `n`.** They publish no per-`n` `A`; I verified only that my
  `A` reproduces their `|I|/N` to 3 decimals in the two large ranges and that `A/N ≤ 0.9539` there.
* **The parity swap, the core structure, and `#odd(E)`.** Not modelled (undecodable core format), so
  the small-`n` `|I|` rows are UNKNOWN; likewise the interaction of the swap with `A ≤ 0.965N`.
* **The rest of the proof.** Lemma (E) (exponent partition), Lemma (Z) (balance), the "exact check
  for every `n ≤ 10⁶`" claims, and everything about `n ≤ 1000` — untouched. I checked capacity only.
* **Statement (B) as a theorem for all `n`.** I verified the *inequalities* that the proof route
  uses, not that they are sufficient for the construction end to end (e.g. whether
  `1.514·#tiles + t` is the complete error term; the `t` convention is undocumented and I tested
  three readings).
* **`Φ` for non-integer arguments.** The count uses `⌊A/max τ⌋`; I verified the integer-`x` bound
  only, and the extra `8/35`-per-tile slack from the floor is not in my error term (it is smaller
  than 1.514 and only makes the bound more conservative).

## Code paths / how to re-run

```
code/phase1_capacity.py     # §1 C (exact Fractions), §2 max deviation, §3 #tiles + crossover
code/sec3b_crossover.py     # §3 universality: all jump points to A=1e12, t-sensitivity
code/sec4_construction_A.py # §4 exact A by sieving gadget max cells; |I|/N on the four ranges
results_phase1.json  results_sec3b.json  results_sec4.json
```

`python3 code/phase1_capacity.py && python3 code/sec3b_crossover.py && python3 code/sec4_construction_A.py`
(runs in ~20 s total; stdlib only). Phase-1 outputs are the commit `c5d7903` contents, unchanged.
A handful of numbers appear only in this report (the exact crossover `n`, the ratio table, `min A/N`
for `n ≥ 5501`); they are evaluations of the same formulas and were computed after the phase-1
commit. None of the phase-1 numbers was changed.
Nothing was pushed anywhere — the repository is local and has two commits (phase 1 predictions, then
this report).
