# Referee log (agent R, branch `exp/binary-referee`)

Job: falsify. Severity: FATAL / GAP / MINOR / CLEARED. "CLEARED" lists exactly what was tested.
(The harness refused a separate REPORT.md for a sub-agent, so the numbered findings live here,
followed by the dated log.)

Tools (all untrusted Python, exact integer arithmetic): `lean_defs.py` (independent transcription
of `Obligations.lean`), `check_e1.py` (E1 output → `Layout`, evaluates every `LayoutOK` field),
`probe1.py` (size distribution, true completeness), `e1_uniform.py` (verbatim copy of
`origin/exp/elegant-proof:research/elegant/uniform.py` at ec8c44f).

Sample S1 = {4096..4103, 5396..5400, 8190..8194, 16383..16386} ∪ 12 random n ≤ 10^5 (3 per residue
mod 4: 83340, 14528, 40944, 91169, 47085, 76765, 51042, 56266, 37538, 8467, 64939, 88411).

## Findings

### 1. GAP — single-`w` coin bank is not met by E1's construction for about half of all n
- Object: `origin/exp/binary-final:research/binary_final/Obligations.lean` (c5e6c24), fields
  `bank4`, `bankW`, `wRange`, `maxBound` of `LayoutOK` (= hypotheses of
  `BinaryFinal.smaller_of_bank`).
- Test: `check_e1.py --sample` (log `sample_v1.log`), groups in the `BinaryFinal.lean` orders
  (`t1A`, `tri`, `five`, `quad`, `six`, `sq13_coin1`, `sq14_coin2`), junk in E1's order.
- Outcome (TESTED): the largest size is always a junk cell `pos·e` (≈ 7N..13N). The only defect
  value with enough copies to cover it is the T2 defect `w = 2h` (t ≈ 0.026N copies,
  2h ≈ 0.1146N), and `wRange` then needs `4m + 4 ≥ 2h`. E1's greedy domino pairing has two
  alignments:
  - good (n = 4096, 4101..4103, 5397..5400, 8190..8192, 16383, 16384, 14528, 40944, 47085, 76765):
    m ≈ 0.031N, `4m+4 = 1.06..1.09 × 2h`; all eleven fields hold.
  - bad (n = 4097..4100, 5396, 8193, 8194, 16385, 16386, 83340, 91169, 51042, 56266, 37538, 8467,
    64939, 88411): m ≈ 0.0218N, `4m+4 ≈ 0.75 × 2h`; ≈ N/85 quads have defect 14 instead of 4.
    Example n = 4097: m = 168, 4m+4 = 676 < 2h = 940; best admissible w = 14 (t = 96) gives
    bound 2020 < max size 53604. `wRange`/`maxBound` cannot both hold for any (m, t, w).
- The true completeness hypothesis of `complete_of_smaller` (every d ≤ 1 + Σ strictly smaller)
  holds at the 26 n probed (`probe1.py`). So the design is fine; the bank shape is too narrow,
  and even in the good alignment the slack is only 6–9 %.
- Fixes: (a) a second bank level `t1×w1` then `t2×w2` (`w2 ≤ 4m+4+t1·w1`); natural `w1 = 8` from
  the fives in the order `(x+2, y, v, y+4, x)` (defect −8 identically; ≈ N/64 fives, so
  `8·#F ≈ 0.125N > 2h`, independent of domino alignment); (b) a deterministic closed-form domino
  pairing with provably `m ≥ h/2 − 1`; (c) use the `complete_of_smaller` hypothesis directly.
- Not tested: whether another ordering of E1's groups yields more defect-4 items (PAPER, by hand:
  a quad of two equal-difference dominoes has x-independent defects only `|q−p−2d|`, `q−p+2d`,
  `2(q−p)−d`; a five only 0, 6, 8, 10; so no).

### 2. CLEARED (on sample only) — `len`, `ghost` (v1, 3j), `zero`, `cover`, `bank1`, `bank2`, `parity`
- Object: same file, same commit; `O1_baseEnum` instance at the same n.
- Test: exact evaluation at all 34 n of S1. `parity` needs one T1 switch (`t1B`) at about half
  of the n; a T1 group always existed.
- Outcome (TESTED): all hold at all 34 n. `O1_baseEnum` (both sides enumerated) holds at all 34 n.
- Not tested: any n outside S1; the v2 interface (square gadget), see later entries.

## Dated log

### 2026-12-06 20:36 UTC — start
- Branch `exp/binary-referee` from origin/master. Sources read: `Obligations.lean`, `BinaryFinal.lean`
  (binary-final c5e6c24), `uniform.py`, `absorb.py`, `SCORECARD.md` (elegant-proof ec8c44f).
- Wrote `lean_defs.py` (transcription of the Lean interface) and `check_e1.py`.

### 20:50 UTC — target 1, first pass (v1 interface)
- TESTED (34 n, S1): findings 1 and 2 above. Finding 1 reported to main.
- PAPER (by hand): x-independent defects of a five `{y, y+4 | x, x+2, v}` are 0, ±6, ±8, ±10
  (position of v must be 2; the pairs {x, x+2}, {y, y+4} take {0,4} and {1,3});
  order `(x+2, y, v, y+4, x)` gives −8.

### 21:15 UTC — finding 3: CLEARED (sample + closed-form sweep) — v3 bank chain 1, 2, m×4, #F×8, t2×2h
- Object: the bank shape decided by main after finding 1 (v3: levels (c_i, w_i) with
  w_i ≤ 4m+4+Σ earlier, max ≤ total); instance w1 = 8 (fives in order (x+2, y, v, y+4, x)),
  w2 = 2h (T2 in order `tri`). Script `probe2.py`, log `sample_v3.log`.
- TESTED (34 n of S1, v1 ghost for n ≡ 1 mod 4): all conditions hold; every reordered five is
  zero-sum with gDefect = −8; `8·#F + 8 − 2h` ≥ 88 (m = 1 only), ≥ 760 with all fours;
  total / max size ≥ 2.75 (worst n = 4102, max = junk cell ≈ 9.0·N), growing linearly in N.
- TESTED (closed-form counts of the pure design, every n in [4096, 10^6]): `8·#F + 8 − 2h ≥ 84`
  (worst n = 4117), relative ≥ 0.00989·N (n = 5461), 0 negatives. Closed forms equal uniform.py's
  counts at the sample n with n mod 4 ≠ 1.
- PAPER (by hand): #F ≥ N/64 − 1, needT ≥ c3 + c7 ≥ N/16 + N/256 − 2, |T1| ≤ N/24 + 1,
  |S2| ≤ N/12 + 1 ⟹ 2h ≤ 0.1172·N + 8 and 8·#F + 8 ≥ N/8: margin ≥ 0.0078·N − 8 (≥ 56 at N = 8192).
- Not tested: n ≡ 1 (mod 4) under the v2 square gadget (counts shift by O(1)); the proof that
  max size ≤ total (crudely (L1−1)·N vs 2h·t2 ≈ 0.00298·N², factor ≈ 1.9 at N = 8192).

### 21:25 UTC — v2 interface (square gadget) read; attack prepared, NOT yet run
- Read `Obligations.lean` v2 (binary-final a6b1c0e / 1fa1262). PAPER (by hand, not machine-checked):
  with j = 3b, e = 3b², b odd, 3N/4 < 9b² ≤ N: j² = 9b² is odd with 4j² > N (not a binary base),
  e = 3b² is odd with 12b² > N and 2e = 6b² ≤ 2N/3 has odd part e, so e, 2e are exponents;
  {9b² | 3b², 6b²} is exactly the T1 triple a = 3b²; gadget defect 0 (j and j² odd, cell 0).
  The `ghost` field (j ∈ colKeys, 2n < 4j², j² ≤ 2n) is satisfiable; e, 2e ∈ expList is enforced
  only through `cover` (fine).
- CONJ (argued, brute force not run): an odd b exists for all N ≥ 8192, since the interval
  (√(N/12), √N/3] has length 0.0447·√N ≥ 2 once N ≥ 2005.
- `e1_uniform_v2.py`: E1's uniform.py patched for the gadget (drop T1 triple a = 3b², column 3b one
  cell shorter, 3j ghost removed). UNTESTED: it has not been executed yet.

## RESUME (paused 21:27 UTC on owner quota; resume after 01:10 UTC)
1. v2 square-gadget attack at n ≡ 1 (mod 4): write `lean_defs_v2.py` (copy `lean_defs.py`, change
   `isBase` to `x == j*j`, `colStart` = 1 iff n%4==1 and k==j, `layoutExps` += [e, 2e], no ghost
   size, `ghost` field = j ∈ colKeys ∧ 2n < 4j² ∧ j² ≤ 2n; or the v3 file if A has pushed it);
   adapt `check_e1.to_layout` to `e1_uniform_v2.build` (L['j'], L['e'] from `special`); run at
   n = 4097, 4101, 5397, 8193, 16385, random n ≡ 1 mod 4, with BSEL = 'max' and 'min', and at the
   boundary families n = (9b²+1)/2 (j² = N−1) and n = 6b²−1 (e just above N/4), both always
   ≡ 1 (mod 4). Brute-force existence of b for all n ≡ 1 (mod 4) in [4096, 10^6]. Check whether the
   construction still closes (junk count = L1, T2 count ≤ h, all fields incl. v3 bank).
2. M1 `origin/exp/binary-math:research/binary_math/MATH.md` and E1L
   `origin/exp/binary-e1layout:research/binary_e1layout/PIECES.md`: every floor/ceiling inequality
   at its boundary, exact evaluation N₀ ≤ N ≤ 10^6, slope argument by hand.
3. Target 4: compare the `Defs` copied into `Compose.lean` / `Cover.lean` / atoms / residues with
   `Obligations.lean` textually; read final theorem statements for vacuity.
4. Still open from target 1: "LayoutOK + O1 ⟹ Solution n" was only argued by hand against v1
   (no hidden hypothesis found; count identity #binary bases = n + [n%4=2] − [n%4=1] checked by
   hand). `Compose.lean` (1fa1262) claims it in Lean: verify its statement equals `Composition`.
