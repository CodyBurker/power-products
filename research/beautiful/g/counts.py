"""Counting lemma check (Agent G): column counts vs densities.
m = #odd heights, F = #heights = 1 mod 4 (>=5), H = #heights = 2 mod 4 (>=6), over odd k in [3, N/4];
densities N/12, N/60, N/120. Prints max |error| / log2 N over the tested N."""
import sys
from math import log2
def counts(N):
    m = F = H = 0
    k = 3
    while 4 * k <= N:
        L = (N // k).bit_length()      # number of i with k*2^i <= N
        m += L % 2; F += (L % 4 == 1); H += (L % 4 == 2)
        k += 2
    return m, F, H
worst = 0
lo, hi, st = map(int, sys.argv[1:4])
for N in range(lo, hi + 1, st):
    m, F, H = counts(N)
    e = max(abs(m - N / 12), abs(F - N / 60), abs(H - N / 120))
    worst = max(worst, e / log2(N))
    if e > log2(N) / 2 + 2:
        print("BOUND FAILS", N, m - N / 12, F - N / 60, H - N / 120)
print("max error / log2 N =", worst)
