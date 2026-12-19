"""Numerics for LayoutLow.lean: exact gcount, selA, hi for every n in a range; linear bounds.

gcount(r, A) = gadgetCount(A) - coreT(r) for A >= 20; hi = 2n - coreJ r = 8 G + 4 coreT(r).
"""
import os
import sys
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', '..', 'proof')]
from layout_exact import tileOf, val, Phi  # noqa: E402
from facts import TILES  # noqa: E402

CORE = {0: (4, 0, 2), 1: (13, 10, 4), 2: (6, 0, 3), 3: (11, 6, 4)}  # c, coreJ, coreT


def sv(x):
    e = []
    for p in (2, 3, 5, 7):
        a = 0
        while x % p == 0:
            x //= p
            a += 1
        e.append(a)
    return tuple(e)


def gadget_counts(M):
    """gc[A] = gadgetCount(A) for A <= M (incremental over top cells)."""
    gc = [0] * (M + 1)
    cache = {}
    for x in range(1, M + 1):
        v = sv(x)
        if v not in cache:
            cache[v] = tileOf(v)[3] == v
        gc[x] = gc[x - 1] + (1 if cache[v] else 0)
    return gc


if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    gc = gadget_counts(M)
    FIXED = sorted(val(t[3]) for t in TILES)
    print('sum 1/v fixed tops', float(sum(F(1, v) for v in FIXED)))
    # all tops up to M
    tops = sorted({x for x in range(1, M + 1) if sv(x) and val(sv(x)) == x and tileOf(sv(x))[3] == sv(x)})
    print('tops <= M:', len(tops), 'sum 1/v', float(sum(F(1, v) for v in tops)))
    # per n
    lo, hi_n = 5000, (M - 100) // 2
    worst = {}
    import bisect
    for n in range(lo, hi_n):
        r = n % 4
        c, j, t = CORE[r]
        G = (n - c) // 4
        # selA: least A with gc[A] - t >= G
        A = bisect.bisect_left(gc, G + t)
        hi = 2 * n - j
        assert hi == 8 * G + 4 * t
        a = (hi - A) / A
        b = hi / A
        cc = A / n
        for k, vv in (('a_min', a), ('b_max', -b), ('c_min', cc)):
            if k not in worst or vv < worst[k][0]:
                worst[k] = (vv, n, A)
        if n in (5198, 8909, 10000, 20000, 41999):
            print(n, A, hi, a, b, cc)
    print(worst)


def smooth_upto(M):
    out = []
    a = 1
    while a <= M:
        b = a
        while b <= M:
            c = b
            while c <= M:
                d = c
                while d <= M:
                    out.append(d)
                    d *= 7
                c *= 5
            b *= 3
        a *= 2
    return sorted(out)


def top_of(x):
    return val(tileOf(sv(x))[3])
