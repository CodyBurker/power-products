"""Lower-left frontier ("odd demand") of the feasible inventory set.

U(N) = upward closure of F(N) within the coset c - a = S (mod 4):
       {(a, c) : some (a', c') in F(N) with a' <= a, c' <= c, same residue of c - a mod 4}.
Hypothesis: U(N) = {(a, c) in coset : u.(a,c) >= G_u(N) for u in U5},
U5 = {(1,0), (0,1), (1,1), (1,3), (3,1)}, G_u(N) = sum over columns of g_u(L), g_u(L) = min_{D_L} u.x.
Also prints g_u(L).
"""
import sys
import numpy as np
from columns import M
from polygons import D
from region import feasible

U5 = [(1, 0), (0, 1), (1, 1), (1, 3), (3, 1)]


def g(u, L):
    return min(u[0] * a + u[1] * c for a, c in D(L))


def G(u, Mc):
    return sum(k * g(u, L) for L, k in Mc.items())


def check(N):
    Mc = M(N)
    F, S = feasible(Mc)
    A, C = F.shape
    pts = list(zip(*np.nonzero(F)))
    a = np.arange(A)[:, None]
    c = np.arange(C)[None, :]
    Up = np.zeros_like(F)
    for (x, y) in pts:
        Up |= (a >= x) & (c >= y)
    Up &= ((c - a - S) % 4 == 0)
    H = ((c - a - S) % 4 == 0)
    for u in U5:
        H &= (u[0] * a + u[1] * c >= G(u, Mc))
    amax, cmax = max(p[0] for p in pts) + 1, max(p[1] for p in pts) + 1
    diff = np.argwhere(Up[:amax, :cmax] != H[:amax, :cmax])
    return len(diff) == 0, int(Up[:amax, :cmax].sum()), diff[:5].tolist()


if __name__ == "__main__":
    print("g_u(L), u in", U5)
    for L in range(3, 30):
        print(L, L % 4, [g(u, L) for u in U5])
    for N in [int(x) for x in sys.argv[1:]]:
        print("N=%d upward closure = 5 inequalities: %s" % (N, check(N)))
