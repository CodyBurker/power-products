"""Exact packing criterion in charge coordinates (Theorem E of EXACT.md), tested against DP.

Theorem E: heights L_i >= 3; inventory p threes, r fours, q fives, 3p + 4r + 5q = sum L.
A packing exists iff there are charges z_i = L_i (mod 4), -L_i/3 <= z_i <= L_i/5, with
  sum z_i = q - p,   sum |z_i| <= p + q,   #{i : L_i != 5 z_i (mod 8)} <= r.

Test: for a height multiset, compute the exact feasible set F by DP over (a, c) (region.feasible)
and the set given by Theorem E by DP over (sum z, sum |z|) -> min #forced fours; compare.
Also the 'staircase window': (p, q) satisfies (1)-(5), and some staircase point (P_t, Q_t) <= (p, q)
has m(z_t) <= r  -- a sufficient condition; report how much of F it covers.
Heights: M(N) (columns k >= 3) plus, with --col1, column 1 as an ordinary column of height t = floor(log2 N)
(the frame of SYNTHESIS_1, column 1 above its cell 1).
"""
import sys
import numpy as np
from collections import Counter
from columns import M
from region import feasible

BIG = 10**6


def zset(L):
    return [z for z in range(-(L // 3) - 4, L // 5 + 5) if (z - L) % 4 == 0 and -3 * z <= L and 5 * z <= L]


def theoremE_set(Mc, S):
    """Return dict Z -> array over A of min m (forced fours)."""
    # state: (Z offset, A) -> min m
    cols = [L for L, k in sorted(Mc.items()) for _ in range(k)]
    zmin = sum(min(zset(L)) for L in cols)
    zmax = sum(max(zset(L)) for L in cols)
    Amax = sum(max(abs(z) for z in zset(L)) for L in cols)
    D = np.full((zmax - zmin + 1, Amax + 1), BIG, dtype=np.int64)
    D[0 - zmin if False else 0, 0] = 0  # offset handled below
    off = 0  # current sum of minimal z so far
    cur = np.full((1, 1), BIG, dtype=np.int64)
    cur[0, 0] = 0
    curzmin = 0
    for L in cols:
        zs = zset(L)
        nz = cur.shape[0] + (max(zs) - min(zs))
        nA = cur.shape[1] + max(abs(z) for z in zs)
        new = np.full((nz, nA), BIG, dtype=np.int64)
        for z in zs:
            dz = z - min(zs)
            m = 0 if (L - 5 * z) % 8 == 0 else 1
            sub = new[dz:dz + cur.shape[0], abs(z):abs(z) + cur.shape[1]]
            np.minimum(sub, cur + m, out=sub)
        cur = new
        curzmin += min(zs)
    return cur, curzmin


def compare(Mc, label):
    F, S = feasible(Mc)
    T, zoff = theoremE_set(Mc, S)
    # prefix-min over A (sum|z| <= W)
    Tp = np.minimum.accumulate(T, axis=1)
    A, C = F.shape
    E = np.zeros_like(F)
    for a in range(A):
        for c in range(C):
            if 3 * a + 5 * c > S or (S - 3 * a - 5 * c) % 4:
                continue
            r = (S - 3 * a - 5 * c) // 4
            Z, W = c - a, a + c
            zi = Z - zoff
            if 0 <= zi < Tp.shape[0]:
                Wi = min(W, Tp.shape[1] - 1)
                E[a, c] = Tp[zi, Wi] <= r
    ok = bool((E == F).all())
    print("%s cells=%d |F|=%d |TheoremE|=%d equal=%s" % (label, S, F.sum(), E.sum(), ok))
    return ok


if __name__ == "__main__":
    import random
    col1 = "--col1" in sys.argv
    Ns = [int(x) for x in sys.argv[1:] if not x.startswith("--")]
    allok = True
    for N in Ns:
        Mc = Counter(M(N))
        if col1:
            Mc[N.bit_length() - 1] += 1
        allok &= compare(Mc, "N=%d%s" % (N, " +col1" if col1 else ""))
    random.seed(7)
    for i in range(300 if not Ns else 0):
        Mc = Counter(random.randint(3, 30) for _ in range(random.randint(1, 8)))
        allok &= compare(Mc, "random %s" % dict(Mc))
    print("ALL EQUAL:", allok)
