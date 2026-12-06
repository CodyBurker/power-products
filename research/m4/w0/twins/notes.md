# H1 (w0/twins): exponent partition with twins by construction — notes

_Branch `w0/twins` (from `m4/structure`). Labels: PAPER, CHECKED (script named), PROVEN, CONJ.
Python is untrusted. Started 2026-12-06._

## Scope (after coordinator updates)
Target n ≤ 2000 together with zero-sum quads (levers agent, `m4/research`). Deliver interface I1
of `research/m4/structure/w0_proof.md`: squares with p ≤ 20 (≤ 1 with p > 10), explicit T_W(A),
block count, gap-1 pair density; report the resulting W1 threshold.

## Facts found so far (CHECKED, `explore.py`, `gaps.py`)
* Composition of E (n = 2000, A = 3882, |E| = 1996): (A/6, A/2]: 425 elements (rough 296,
  class 2: 73, class 4: 23, class 7: 15, ~17 singletons); (A/2, A]: 1453 elements in 106
  classes (rough 443, 2: 223, 3: 148, 4: 110, 5: 89, 7: 62, 9: 49, ...); (A, hi]: 118.
  E is dense (about 0.75) in (A/2, A], sparse (about 0.33) below A/2.
* Classes with run >= 96 indices (one M1 chunk of 2 periods): n = 1000: only s = 1, 2;
  n = 2000: s = 1, 2, 3, 4; n = 6000: s <= 7, 9. At A <= 4000 most of E lies in classes whose
  run is shorter than two periods (period of class s is 210 s in value).
* Removing the rough numbers of (A/2, A] from E leaves max gap 10 (n = 2000); removing the rough
  numbers of (A/3, A] or of (A/6, A] creates gaps 15-101 (violates I1(a)).

## W0 (T) with quads, provable form (CHECKED, scratch copy of levers `tlevers.py`)
supply - 3 - (max(sum K_g - 4H, sum min(K_g, Sid_g)) + 10): -183 at A = 1000, -189 at 2000,
-161 at 3000, -124 at 4000, -62 at 5000, -4 at 6000, >= 0 from about 6100. Below A = 6000 the
binding term is the quad *capacity* (sum K_g - 4H, H = sum_types floor(NP_type/2) small at low A).

## Negative findings (CHECKED unless marked)
* **Periodic chunking cannot shrink the span of the gap-paired part at A <= 4000.** Worst-case
  twinless bounds (K_g: sqrt(2s); quads/Sidon: (12s)^(1/3)) depend on the *span* s of the region
  where gap squares live, not on their number. Rough chunks below A/2 remove density, not span:
  removing the sparse region (A/6, A/3] (the only pure-rough zone) shrinks s by 1/6 only
  (about 10 % on a sqrt bound, 6 % on a cube-root bound). To halve a cube-root bound the gap part
  must live in a span of A/8: impossible, since >= 40 % of E is in classes whose run is shorter
  than two periods (210 s) at these A.
* **Quads are capacity-bound at low A.** In W0 form, max(sum K_g - 4H, sum Sid_g) exceeds the
  supply until A ~ 6100; the term sum K_g - 4H binds (H = 12 at A = 2000, 33 at 4000).
* **sum_g K_g exceeds G** (number of squares) for A <= 4000: the span bounds are vacuous there;
  the trivial count bound (twinless <= number of non-block squares) is better.
* Twinless squares of W0 sit mostly in (A/6, A/2] (46 of 59 at n = 2000): the sparse region.
* The A-independent superset S* = {x : cellMax(x) >= 2x} of E ∩ (A/2, A] has only ~1/4 of the
  blocks of E there (58 vs 211 at n = 2000): block counts must use the A-dependent set
  {x : cellMax(x) > A} (interval certificates), not a fixed periodic set.

## Design BF ("blocks first + translate-matched rough pairs"), `proto_bf.py` (CHECKED)
Exponent partition of E (all squares p <= 10 except at most one gap <= 20 pair):
1. **D = E ∩ (A/2, hi], carry scan.** Scan the maximal runs of consecutive integers of the
   remainder upward with a carry (an element waiting for a partner). In a run: if a carry is
   waiting, pair it with the first element of the run (gap <= 10, consecutive elements of E);
   cut the rest of the run into blocks from the bottom (only above A/2); a left-over pair inside
   the run is a gap-1 pair; a single left-over element becomes the carry. Blocks >= sum over
   runs of floor((r - 1)/4).
2. **S = E ∩ (A/6, A/2].** Non-rough elements are paired consecutively among themselves when
   the gap is <= 10; an element that cannot be paired so takes its nearest rough neighbour (a
   *cut*). The remaining rough numbers of S are paired consecutively; a pair (a, b) whose
   translate (a + 210, b + 210) is also a pair is matched with it into the square
   (a, b - a, 210) (greedy from the bottom). Shapes (g, 210), g in {2,4,6,8,10}: <= 5 twinless.
3. **Pool.** All other pairs are grouped by gap and joined into squares (gp_aux) after the
   local parity fix of W0 (`construct_nt.pair_E` logic).
**Twinless bound (trivial):** twinlessNB <= (#pool squares) + 5 = G - B - C + 5, B = #blocks,
C = #translate squares. With the ladder taken from pool gap-1 squares, ZSpec's
"twinlessNB Rest + |Lad| + 5 <= #AB" follows from
  **(T_BF)  B + C >= G - #AB + 10 = |X| + 2 NP + 10.**
I.e. blocks and translate squares must cover X and all non-AB pairs. No K_g, no Sidon, no quads.
Scaling (CHECKED n in [1000, 3000]): B ~ 0.0525 A, G - #AB ~ 0.0556 A, C ~ 0.004-0.012 A
(theoretical max for C: (8/35)(A/3)/4 ~ 0.019 A, lost to cuts, each cut costs ~12 squares).
Margin #AB - 6 - pool - 5 with ACTUAL counts (GAPMAX = 10): n = 1000: +2, 1500: +24,
2000: +17, 2500: +13, 3000: +29 (sweep in `data/bf_sweep_600_3500_s3.log`).
