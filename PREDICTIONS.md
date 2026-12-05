# PHASE 1 — independent predictions (before the comparison pass)

Scope: Lemma (E1) as stated in BRIEF.md, plus the `12 = 6 x 2` step, the
threshold, and the scale ratio. All numbers below come from the code in
`code/`; nothing was taken from the author's repository or from the numbers
quoted in the brief beyond the statement of the lemma itself.

## P1. Per-period count

Claim to test: `#{r mod 210 : gcd(r,210)=gcd(r+D,210)=1} = prod_{p=3,5,7}(p-1-[p∤D])`.

Prediction from CRT. The conditions separate over p = 2,3,5,7.
- p=2: `r` must be odd; `r+D` is then odd iff `D` is even.  So the mod-2 factor
  is **1 if D is even and 0 if D is odd**. The printed product has no mod-2
  factor and silently assumes that factor is 1.
- p in {3,5,7}: `p-1` classes survive if `p | D`, else `p-2`.

Therefore:
- **D even:** the formula is exact for every D in 1..209 (no case distinction on
  D's factors beyond `p | D`).
- **D odd:** the true count is **0** for every odd D, and the formula is wrong by
  a factor 15..48.
- Minimum over even D is `1·3·5 = 15`, attained exactly by the even D with
  `gcd(D,105)=1` (D = 2, 4, 8, 16, 22, ...); 48 such D below 210.
- Values for even D divisible by primes: 3 -> 30, 5 -> 20, 7 -> 18,
  3·5 -> 40, 3·7 -> 36, 5·7 -> 24, 3·5·7 -> 48.
- Every 210 consecutive integers contain exactly c(D) good o (block
  translation invariance), so `15·⌊(M−α−D)/210⌋` is a valid lower bound on the
  number of good o in `[α, M−D)` for arbitrary α (no off-by-one from the
  interval start; the floor drops the remainder).

Prediction: **the formula is right for even D, and the minimum 15 is correct,
but the statement needs the hypothesis "D even"**; read literally over all
D in 1..209 it is false.

## P2. Blocked cells / `12i`

Prediction: `|blocked| = |used ∪ {v±210}| <= 3·|used| = 6i` is a trivial
inequality (with multiplicity exactly 6i; overlaps only reduce it).  Each
blocked cell b forbids `o = b` or `o = b−D`, at most 2 values, so distinct
killed candidates `<= 2|blocked| <= 12i`.  Double counting (both o and o+D
blocked) can only make the crude bound larger than the true kill count.

Prediction: **12i is a safe over-estimate, not an under-estimate**; the
argument does not need the two neighbours for this inequality (used cells alone
give 4i), but the isolation rule ("both row neighbours unused") is why the
neighbours are blocked, so in this construction both neighbours are needed.

## P3. Threshold

Model: `A` = cutoff from the hybrid tiling (`4·G(A) >= n`, `G(A)=Σ_tiles Φ(A/m)`),
`M = A`, `α = ⌊A/6⌋+1`.  Class-scheme singleton count reimplemented from the
description (classes `E_s = s·(A/m(s), A/s]` of 7-rough k, consecutive pairing,
global grouping by difference, odd class -> top element, odd-multiplicity
difference -> top pair split).

Prediction: |S| should be ~260 at n=6000 and ~900 at n=2e5 (the brief quotes a
measured 260..935; I did not use those endpoints to fit anything beyond the
structure).

The threshold depends on what `i` counts:
- all singleton pairs by parity (i = |S|/2): threshold ≈ 2.5·10⁴;
- only even-singleton pairs (i = #even/2): threshold ≈ 1.1·10⁴;
- crude |S| <= 3Ψ(A,7)+3 with D <= 0.21A: threshold >= 10⁶.

Prediction: the quoted ≈25,740 is only consistent with `i = |S|/2` (every
singleton pair consumes a partner pair), not with the even-only reading; with
`i=|S|/2` and the largest actual difference the conservative crossing is
≈25.7·10³, and the exact per-pair crossing is a few percent lower.

## P4. Ratio

At the threshold `12i/(15·periods)` should be just below (or at) 1; far above
the threshold it should decay like 1/n (periods linear in n, |S| ~ log⁴).

Predictions recorded. Comparison follows in REPORT.md.
