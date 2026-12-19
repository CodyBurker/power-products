"""Decomposition polygons of a single column.

D_L = {(a, c) : a threes, c fives, rest fours} = {a, c >= 0, 3a + 5c <= L, 3a + 5c = L (mod 4)}.
Prints the vertices of conv(D_L) (in the (a, c) plane) and the edge directions.
"""
from fractions import Fraction


def D(L):
    return [(a, c) for a in range(L // 3 + 1) for c in range(L // 5 + 1)
            if 3 * a + 5 * c <= L and (L - 3 * a - 5 * c) % 4 == 0]


def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2:
        return pts

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]


def prim(v):
    from math import gcd
    g = gcd(abs(v[0]), abs(v[1])) or 1
    return (v[0] // g, v[1] // g)


if __name__ == "__main__":
    alldirs = set()
    for L in range(3, 41):
        h = hull(D(L))
        dirs = [prim((h[(i + 1) % len(h)][0] - h[i][0], h[(i + 1) % len(h)][1] - h[i][1]))
                for i in range(len(h))] if len(h) > 1 else []
        alldirs |= set(dirs)
        print(L, "pts", len(D(L)), "hull", h, "dirs", dirs)
    print("all edge directions:", sorted(alldirs))
