# PIECES.md — closed-form piece table of the E1 binary design (agent E1L)

Status: TESTED (`pieces.py`, which builds every piece from the formulas below and nothing else):
exact cover, zero sums, sizes = demands, junk count, defects, parity, chain bank — every n in
[4096, 4400]; wider ranges in `val_*.log` (see LOG.md). Nothing here is PAPER or LEAN yet.
The table (not uniform.py) is what gets proved. Interface: v2 (`PartitionOK`, square gadget).

Notation: `N = 2n`, `/` is floor division, `g = [n % 4 = 1]`, `z = [n % 4 = 2]`.
Sides: `L` = left (`true`), `R` = right (`false`); groups are written in placement order, so
`gDefect` is the stated closed form. All index ranges are `i < count` (i.e. `List.range count`).

## 0. Exponent set

`E = {x odd, N/4 < x ≤ N} ∪ {x ≡ 2 (mod 4), N/2 < x ≤ N}` `∪ {1}` if z, `∖ {9b²}` if g.

## 1. Parameters (all closed forms; the only non-affine inputs are the four demand counts)

| name | formula | meaning |
|---|---|---|
| `A0` | `2((n+2)/4) + 1` | least odd > N/4 |
| `S0` | `2((2n/3 + 1)/2) + 1` | least odd > N/3 |
| `C0` | `2((n+1)/2) + 1` | least odd > N/2 |
| `nT1` | `(S0 − A0)/2` | # odd in (N/4, N/3] |
| `mS` | `(C0 − S0)/2` | # odd in (N/3, N/2] |
| `b, j, e` | `bOf n`, `3b`, `3b²` (L2's `Residues.lean`) | gadget (g = 1 only); `iG = (e − A0)/2` |
| `needT, needQ, needF, needH` | # of 3s, 4s, 5s, 6s in all column demands (§2) | L2's c3, c4, c5, c6 |
| `t2` | `needT − (nT1 − g)` | # T2 triples |
| `h` | `2((mS − t2)/2)` | T2 gap (even) |
| `vlow` | `2·S0 + 2h` | least T2 sum |
| `cx` | `4((4n/3 + 2)/4) + 2` | least x ≡ 2 (mod 4) with x > 2N/3 |
| `J` | `needF` | # fives |
| `Y` | `6((N−5)/6) + 1` | greatest y ≡ 1 (mod 6) with y + 4 ≤ N |
| `v0` | `vlow − 4` | top v of the fives |
| `X` | `Y − S0 − h + 3` | top x of the fives (`v0 = 2(Y − X) + 2`) |
| `U` | `2((3n/2 + 1)/2) − 1` | greatest odd ≤ 3N/4 |
| `e1` | `6((U+4)/6) + 1` | least e ≡ 1 (mod 6) with e ≥ U |
| `VT` | `4((N−2)/4) + 2` | greatest v ≡ 2 (mod 4), v ≤ N |

## 2. Demand (E1's rule; L2 owns it as `demandE1`)

Column k ∈ colKeys n has `Lk = colLen n k − [g ∧ k = j]` free cells; `demand(Lk)` =
`3 ↦ [3]`, `4 ↦ [4]`, `5 ↦ [5]`, and for `Lk ≥ 6` by `Lk % 4`:
`0 ↦ [4]×(Lk/4)`, `1 ↦ [3, 6] ++ [4]×((Lk−9)/4)`, `2 ↦ [6] ++ [4]×((Lk−6)/4)`,
`3 ↦ [3] ++ [4]×((Lk−3)/4)`. (`Lk ≥ 3` always; `colLen n j ≥ 7`.)

## 3. Deterministic families (identical to uniform.py for n % 4 ≠ 1 — TESTED)

| piece | count | group (placement order) | defect | exponents used: predicate |
|---|---|---|---|---|
| T1 | `i < nT1`, `i ≠ iG` if g | `a = A0+2i`: `(a R, 3a L, 2a R)` | `a` | a: odd, N/4 < a ≤ N/3; 2a: ≡ 2 (mod 4), N/2 < x ≤ 2N/3; 3a: ≡ 3 (mod 6), 3N/4 < x ≤ N (each minus e, 2e, 9b² if g) |
| gadget (g) | 1 | exponents `e`, `2e` (no group) | 0 | `x = 3b²`, `x = 6b²`; `9b²` is a base |
| T2 | `i < t2` | `s = S0+2i`: `(s R, 2s+2h L, s+2h R)` | `2h` | lows: odd, S0 ≤ x < S0+2t2; highs: odd, S0+2h ≤ x < S0+2h+2t2; sums: ≡ 2 (mod 4), vlow ≤ x < vlow+4t2 |
| coin 1 | 1 | `(cx+1 R, cx L, cx+4 L, cx+3 R)` | `1` | cx, cx+1, cx+3, cx+4 |
| coin 2 | 1 | `(cx+8 R, cx+7 L, cx+12 L, cx+11 R)` | `2` | cx+7, cx+8, cx+11, cx+12 |
| F | `i < J` | `y = Y−6i, x = X−4i, v = v0−4i`: `(x+2 R, y L, v R, y+4 L, x R)` | `−8` | y, y+4: ≡ ±1 (mod 6), Y−6J+6 ≤ x ≤ Y+4; x, x+2: odd, X−4J+4 ≤ x ≤ X+2; v: ≡ 2 (mod 4), v0−4J+4 ≤ x ≤ v0 |

## 4. The rest: seven runs, cut by closed formulas (REPLACES uniform.py's greedy dominoes)

After §3 the free exponents are exactly the following runs (start, step, count), one D4 pair
and up to two strays:

| run | start | step | count (before the sixes) | interval |
|---|---|---|---|---|
| G | `S0 + 2t2` | 2 | `h − t2` | odd, between T2 lows and T2 highs |
| C | `S0 + 2(h + t2)` | 2 | `(X − 4J + 2 − start)/2 + 1` | odd, from above the T2 highs to below the F x-run (crosses N/2) |
| D1 | `X + 4` | 2 | `(cx − 1 − start)/2 + 1` | odd, from above the F x-run to cx − 1 |
| D2 | `cx + 13` | 2 | `(e1 − 2 − start)/2 + 1` | odd, from cx + 13 to e1 − 2 |
| E | `e1` | pairs `(e1+6i, e1+6i+4)` | `cE = (Y − 6J + 6 − e1)/6` pairs | ≡ ±1 (mod 6), e1 ≤ x ≤ Y − 6J + 4 |
| VA | `cx + 16` | 4 | `(v0 − 4J − start)/4 + 1` | ≡ 2 (mod 4), above the coins, below the F v-run |
| VB | `vlow + 4t2` | 4 | `(VT − start)/4 + 1` | ≡ 2 (mod 4), above the T2 sums, up to N |
| coin gap | the D4 pair `(cx+5, cx+9)` | | | |
| strays | `Y + 6` if `Y + 6 ≤ N`; `1` if z | | | |

**Sixes** (`i < needH`): `a = cx+13+4i` (front of D2), `b = X+4+4i` (front of D1),
`c = vlow+4t2+8i` (front of VB): `(a+2 L, a R, b R, b+2 L, c+4 R, c L)`, defect `a − b − c + 10`
(even). Parity switch: if the total of all sizes is odd, the six `i = 0` is placed as
`(a+2 L, a R, b R, c+4 R, b+2 L, c L)`, defect `a − 2b − 2c + 4` (odd). After the sixes the runs
D1, D2, VB start `4·needH`, `4·needH`, `8·needH` later and have `2·needH` fewer elements.

**Quads** (`dq(p, q, d)` := `(p+d R, p L, q+d L, q R)`, zero-sum, defect `q − p − 2d`):

| source | index range | quads | defect | leftover |
|---|---|---|---|---|
| odd run (start a, count ℓ), for G, C, D1′, D2′ | `i < ℓ/8` | `dq(a+16i, a+16i+8, 2)` and `dq(a+16i+4, a+16i+12, 2)` | `4`, `4` | dominoes `a + 16(ℓ/8) + 4r`, `r < (ℓ%8)/2` → pool2; stray `a + 2(ℓ−1)` if ℓ odd |
| E (cE pairs) | `i < cE/2` | `dq(e1+12i, e1+12i+6, 4)` | `−2` | pair `e1 + 12(cE/2)` → pool4 if cE odd |
| V run (start c, count ℓ), for VA, VB′ | `i < ℓ/4` | `dq(c+16i, c+16i+8, 4)` | `0` | pair `c + 16(ℓ/4)` → pool4 if `ℓ%4 ≥ 2`; stray `c + 4(ℓ−1)` if ℓ odd |
| pool2 (≤ 12 domino starts, d = 2), order G, C, D1′, D2′ | `i < len/2` | `dq(pool[2i], pool[2i+1], 2)` | varies | last domino → 2 strays if len odd |
| pool4 (≤ 4 pair starts, d = 4), order VA, VB′, E, `cx+5` | `i < len/2` | `dq(pool[2i], pool[2i+1], 4)` | varies | last pair → 2 strays if len odd |

`Qall = [coin 1, coin 2] ++ fours(G, C, D1′, D2′) ++ quads(E) ++ quads(VA, VB′) ++ pool2 quads ++
pool4 quads`. **Used quads = `Qall.take needQ`**; **junk = strays W ++ exponents of
`Qall.drop needQ`**. Worst case `|W| ≤ 4 + 2 + 2 + 2 + 1 + 1 = 12` (one per odd run, one per
V run, one pool2 domino, one pool4 pair, Y+6, 1); observed ≤ 10, at most 3 quads dropped.

**Coins**: 1 = coin 1; 2 = coin 2 (and every E quad); 4 = every odd-run block quad
(≥ 2·(81/8) of them, never dropped: `needQ ≥ 2 + #fours` TESTED); 8 = every five (`J` copies);
`2h` = every T2 triple (`t2` copies). Chain bank (v3): `2h ≤ 8 + 8J` and
`max size ≤ 8 + 8J + t2·2h` hold with slack ≥ 84 resp. factor ≥ 1.89 on [4096, 4400].
The single-w bank (v1, `w = 2h ≤ 4m + 4`) FAILS for this table for every n (too few fours).

## 5. Changes relative to uniform.py (all re-validated)

1. coin window, `v0`: the first candidate is always free (n ≥ 4096) → closed forms `cx`, `vlow − 4`.
2. n ≡ 1 (mod 4): square gadget (interface v2) instead of the 3j ghost: T1 loses `a = 3b²`.
3. Greedy domino scan → the seven runs of §4. The top single of S2 (when `mS − t2` is odd) is
   the first element of run C; the boundary at 3N/4 is put at `e1` so that E is tiled by
   (1,5)-pairs with no stray.
4. Sixes take their dominoes from the fronts of D2, D1, VB (uniform.py pops the largest ones).
5. Quads: fixed blocks per run (§4), leftovers pooled; surplus quads dropped from the END of
   `Qall` (uniform.py drops by defect).
6. Parity switch on the first six instead of a T1 column (works for the gadget case too).
7. Fives ordered `(x+2, y, v, y+4, x)` (defect −8, coordinator's v3 decision).

## 6. What resists closed form (design information)

* The demand counts `needT, needQ, needF, needH` are sums over the ~log N column-length classes
  (L2's census); everything else is affine in them with floors by constants.
* `len` for column 1 (`z + |junk| = colLen n 1`) and "enough quads" (`needQ ≤ |Qall|`) are ONE
  counting identity: Σ(all piece counts) = |E| = n, together with `|W| ≤ 12 ≤ colLen n 1 − z − 1`
  (needs N ≥ 8192) and `|W| ≡ colLen n 1 − z (mod 4)`; the number of dropped quads is
  `(colLen n 1 − z − |W|)/4 ∈ {0, 1, 2, 3}`. The pool lengths depend on `ℓ % 8`, `ℓ % 4`,
  `cE % 2` of the runs (data-dependent but explicit).
* Inequalities needed (all TESTED, margins in LOG.md): `nT1 − g ≤ needT` (t2 ≥ 0),
  `t2 ≤ h`, runs non-negative: `2·needH ≤ |D1|, |D2|, |VB|`, `cx + 16 ≤ v0 − 4J + 4`,
  `C0 ≤ X − 4J + 4`, `X + 4 ≤ cx`, `e1 ≤ Y − 6J + 6`, `vlow + 4t2 ≤ VT + 4`, `needH ≥ 1`.
