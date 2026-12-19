"""Exact feasible inventory set of the column multiset M(N), by dynamic programming,
compared with the lattice points of the Minkowski sum of the column polygons.

Inventory coordinates: (a, c) = (#3-tiles, #5-tiles); #4-tiles = (S - 3a - 5c)/4, S = total cells.
F(N) = sum over columns of D_L (Minkowski sum of finite sets), computed exactly.
P(N) = sum over columns of conv(D_L) = intersection of the half-planes u.x <= H(u) for the
       outward edge normals u of all conv(D_L), H(u) = sum over columns of max_{D_L} u.x.
Claim tested: F(N) = P(N) ∩ {c - a = S mod 4}  (no holes, no extra congruences).
"""
import sys
import numpy as np
from columns import M
from polygons import D, hull


def normals(L):
    h = hull(D(L))
    out = []
    if len(h) == 2:  # segment: two normals plus the two directions along it
        dx, dy = h[1][0] - h[0][0], h[1][1] - h[0][1]
        out += [(dy, -dx), (-dy, dx), (dx, dy), (-dx, -dy)]
    elif len(h) > 2:
        for i in range(len(h)):
            dx, dy = h[(i + 1) % len(h)][0] - h[i][0], h[(i + 1) % len(h)][1] - h[i][1]
            out.append((dy, -dx))  # counter-clockwise hull -> outward normal
    from math import gcd
    return {(x // gcd(abs(x), abs(y)), y // gcd(abs(x), abs(y))) for x, y in out}


def feasible(Mc):
    S = sum(L * k for L, k in Mc.items())
    A, C = S // 3 + 2, S // 5 + 2
    F = np.zeros((A, C), dtype=bool)
    F[0, 0] = True
    for L in sorted(Mc):
        pts = D(L)
        for _ in range(Mc[L]):
            G = np.zeros_like(F)
            for (a, c) in pts:
                G[a:, c:] |= F[:A - a, :C - c]
            F = G
    return F, S


def polygon_points(Mc, shape, S):
    U = set()
    for L in Mc:
        U |= normals(L)
    U |= {(1, 0), (0, 1), (-1, 0), (0, -1)}
    a = np.arange(shape[0])[:, None]
    c = np.arange(shape[1])[None, :]
    ok = ((c - a - S) % 4 == 0)
    for u in U:
        H = sum(k * max(u[0] * x + u[1] * y for x, y in D(L)) for L, k in Mc.items())
        ok &= (u[0] * a + u[1] * c <= H)
    return ok, U


if __name__ == "__main__":
    Ns = [int(x) for x in sys.argv[1:]] or [256, 512, 1000, 1024, 2048]
    for N in Ns:
        Mc = M(N)
        F, S = feasible(Mc)
        P, U = polygon_points(Mc, F.shape, S)
        print("N=%d cells=%d |F|=%d |P∩coset|=%d equal=%s normals=%s"
              % (N, S, F.sum(), P.sum(), bool((F == P).all()), sorted(U)))
