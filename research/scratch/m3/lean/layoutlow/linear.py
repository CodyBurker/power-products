"""Where do the linear (all-A) bounds take over?  Prints the least A_end (on a coarse scan) from
which (a) 1045 A <= 1000 hi, (b) 100 hi <= 106 A, (c) 1899 n <= 1000 A + C follow from
  gcount >= sum_T (8A/(35v) - 61/35) - kappa,   4 gcount <= A - sum_S ((8A/s-61)/35 - (8A/m+53)/35)
with the best T (tops with A/v > 7.625) and S (nontops with benefit > cost)."""
import sys
import os
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import smooth_upto, top_of  # noqa: E402

SM = smooth_upto(10 ** 8)
TOPS = [x for x in SM if top_of(x) == x]
NONT = [(x, top_of(x)) for x in SM if top_of(x) != x]


def lin_a(A, kappa=16):
    # choose T: v with (64/35) A / v > 8*61/35  i.e. A/v > 61/8
    T = [v for v in TOPS if 8 * A > 61 * v]
    lhs = F(64, 35) * A * sum(F(1, v) for v in T) - F(8 * 61, 35) * len(T) - 8 * kappa + 8
    return lhs - F(1045, 1000) * A, len(T)


def lin_hi_upper(A):
    # upper bound on 4 gcount
    S = [(s, m) for s, m in NONT if F(8 * A, 35) * (F(1, s) - F(1, m)) > F(114, 35)]
    ub = A - sum(F(8 * A, 35) * (F(1, s) - F(1, m)) - F(114, 35) for s, m in S)
    return ub, len(S)


if __name__ == '__main__':
    C = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    for A in [10 ** 5, 2 * 10 ** 5, 3 * 10 ** 5, 5 * 10 ** 5, 7 * 10 ** 5, 10 ** 6, 1.5e6, 2 * 10 ** 6, 3e6, 5e6]:
        A = int(A)
        a, nT = lin_a(A)
        ub4, nS = lin_hi_upper(A)
        b = F(106, 100) * A - (2 * ub4 + 16)
        c = 1000 * A + C - 1899 * (13 + ub4)
        print(A, 'a', float(a), nT, ' b', float(b), ' c', float(c), nS)
