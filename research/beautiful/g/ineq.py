"""Agent G: the obligations of TILING.md as linear inequalities in (m, F, H), checked at every
corner of the error box |m - N/12|, |F - N/60|, |H - N/120| <= e(N) = log2(N)/2 + 2 (counting
lemma), with sigma, tau, |S| exact.  Prints, per inequality, the last even N in [LO, HI] where
some corner fails.  (Each margin is linear in N, each error O(log N): beyond the range they hold.)"""
import sys
from math import log2, isqrt
from itertools import product
lo, hi = int(sys.argv[1]), int(sys.argv[2])
last = {}
for N in range(lo, hi + 1, 2):
    n = N // 2
    sigma = N // 4 + 1 + (N // 4) % 2
    tau = n - 1 + n % 2
    S = (tau - sigma) // 2 + 1
    O = S + (N - 1 - (tau + 2)) // 2 + 1          # odd numbers in (N/4, N]
    L1 = N.bit_length()
    e = log2(N) / 2 + 2
    p = isqrt(5 * N // 8)
    if p % 2 == 0:
        p -= 1
    for sm, sf, sh, eps in product((-1, 1), (-1, 1), (-1, 1), (0, 1)):
        m, F, H = N / 12 + sm * e, N / 60 + sf * e, N / 120 + sh * e
        c = S - m - eps
        a = m - c
        x0 = 2 * sigma + 4 * a + 4 * eps
        freeodd = O - (2 * a + 2 * F + 2 * c + 4 * H + 2 * eps)
        K = (freeodd - 2 * F - 35) / 4
        conds = {
            'V   m+2H+eps<=|S|': m + 2 * H + eps <= S,
            'O1  tau+2c+2<=x0-1': tau + 2 * c + 2 <= x0 - 1,
            'O1p p^2 in window': (not eps) or (tau + 2 * c + 2 <= p * p <= x0 - 3),
            'O2  2a+8H+4eps+1<=sigma': 2 * a + 8 * H + 4 * eps + 1 <= sigma,
            'O3  4a<=N+1-3sigma': 4 * a <= N + 1 - 3 * sigma,
            'F   F<=a': F <= a,
            'Bk  4c<=10K, K>=2': 4 * c <= 10 * K and K >= 2,
            'Lv  N(L1-1)<=4c^2': N * (L1 - 1) <= 4 * c * c,
            'J   12<=L1-1': 12 <= L1 - 1,
        }
        for k, ok in conds.items():
            if not ok:
                last[k] = N
for k in ['V   m+2H+eps<=|S|', 'O1  tau+2c+2<=x0-1', 'O1p p^2 in window', 'O2  2a+8H+4eps+1<=sigma',
          'O3  4a<=N+1-3sigma', 'F   F<=a', 'Bk  4c<=10K, K>=2', 'Lv  N(L1-1)<=4c^2', 'J   12<=L1-1']:
    print(f"{k:28s} last failing N in [{lo},{hi}]: {last.get(k)}")
