#!/usr/bin/env python3
"""RV task C: adversarial n in [5398, 10^6]: powers of two +- small, long binary runs, n near odd
squares (the square p^2 <= n changes there), and n where m, F, H deviate most from N/12, N/60,
N/120 (closed-form counts from rv_threshold.counts). Prints the list."""
import math, sys
import rv_threshold as T
LO, HI = 5398, 10**6
S = set()
for k in range(13, 21):
    for j in range(-9, 10):
        for base in (2**k, 3 * 2**(k - 1)):
            S.add(base + j)
for k in range(13, 20):                       # long runs of 1s / 0s in binary
    S.add(2**k - 1); S.add((2**k - 1) * 2 // 2 * 2); S.add(2**k + 1); S.add(int('10' * (k // 2), 2))
    S.add(int('110' * (k // 3), 2)); S.add(int('1' * (k - 3) + '000', 2))
for p in range(75, int(math.isqrt(HI)) + 1, 2):
    if p % 7 == 0 or p < 120 or p > 990:      # a spread of squares, all ends
        for j in (-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8):
            S.add(p * p + j)
ext = {}
for n in range(LO, HI + 1):
    m, F, H, p, t = T.counts(n)
    N = 2 * n
    for key, val in (('m+', m - N / 12), ('m-', N / 12 - m), ('F+', F - N / 60), ('F-', N / 60 - F),
                     ('H+', H - N / 120), ('H-', N / 120 - H)):
        for r in range(8):
            if n % 8 == r:
                kk = (key, r)
                if kk not in ext or val > ext[kk][0]:
                    ext[kk] = (val, n)
for (key, r), (v, n) in sorted(ext.items()):
    S.add(n)
    print(f"# extreme {key} class {r}: deviation {v:.2f} at n={n}", file=sys.stderr)
print(' '.join(str(n) for n in sorted(x for x in S if LO <= x <= HI)))
