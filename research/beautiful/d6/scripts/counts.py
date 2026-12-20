"""Exact (intrinsic) formulas for the class counts m, F, H of the unadjusted columns, from the
binary digits of N, checked against direct counting.  TESTED (not a proof)."""
from fractions import Fraction as Fr
import sys

def direct(N):
    m = F = H = 0
    for k in range(1, N // 4 + 1, 2):
        L = (N // k).bit_length()  # height
        m += L % 2; F += (L % 4 == 1); H += (L % 4 == 2)
    return m, F, H

def bits(N):
    return [(N >> i) & 1 for i in range(N.bit_length())]

def formula_m(N):
    b = bits(N)
    return Fr(N - N % 8, 12) + (b[2] if len(b) > 2 else 0) + Fr(2, 3) * sum((-1) ** i * b[i] for i in range(3, len(b)))

def A(N, L):
    return (N >> (L + 1)) + ((N >> L) & 1)

def series(N, r):
    """count of columns with height = L+1, L >= 2, (L+1) % 4 == r : sum of A_L - A_{L+1}"""
    return sum(A(N, L) - A(N, L + 1) for L in range(2, N.bit_length() + 1) if (L + 1) % 4 == r)

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    worst = {}
    for N in range(lo, hi + 1, 2):
        m, F, H = direct(N)
        assert m == formula_m(N), N
        assert F == series(N, 1) and H == series(N, 2) and m == series(N, 1) + series(N, 3), N
        for key, val in (('12m-N', 12 * m - N), ('60F-N', 60 * F - N), ('120H-N', 120 * H - N)):
            lo_, hi_ = worst.get(key, (0, 0))
            worst[key] = (min(lo_, val), max(hi_, val))
    print(f'N = {lo}..{hi} (even): m formula and series identities hold; ranges of the deviations:', worst)
