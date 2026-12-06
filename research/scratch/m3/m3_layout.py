"""Base selection for M3: a verbatim copy of the first part of M2's `construct`
(research/scratch/m2/construct_m2.py, up to `E = set(range(1, N + 1)) - cells - C - top`),
which is the part proven in Lean as `layout`. Not to be changed."""
import sys
from math import gcd  # noqa: F401

sys.path[:0] = ['scripts', 'research/scratch', 'research/scratch/m1']
import explicit_construct as ec  # noqa: E402
import square_construct as sc  # noqa: E402


def layout(n):
    N = 2 * n
    cL, cR, C, top, ncore = ec.core_pairs(n)
    G = (n - ncore) // 4
    first = {tuple(tl) for tl in ec.TILES[:len(C) // 4]}
    sc.TILING[0] = 'hybrid'
    every = sorted((tk for tk in sc.base_squares(N - len(top) - 1)
                    if not (tk[1] == 1 and tuple(tk[0]) in first)), key=lambda tk: tk[0][3] * tk[1])
    gmax = lambda g: g[0][3] * g[1]
    bs = every[:G]
    A = gmax(bs[-1])
    cells = {s * k for t, k in bs for s in t}
    oddt = lambda t: sum(x % 2 for x in t) % 2
    nodd = sum(1 for x in range(1, N + 1, 2) if x not in cells and x not in C and x not in top)
    Atop = A
    if nodd % 2:
        last = bs[-1]
        alt = next(g for g in every[G:] if tuple(g[0]) in ((1, 2, 3, 6), (4, 5, 8, 10))
                   and g[1] > 1 and oddt(g[0]) != oddt(last[0]))
        bs = bs[:-1] + [alt]
        Atop = gmax(alt)
        cells = {s * k for t, k in bs for s in t}
    E = set(range(1, N + 1)) - cells - C - top
    assert len(E) == 4 * G and len(cells) == 4 * G
    return dict(n=n, N=N, cL=cL, cR=cR, C=C, top=top, G=G, bs=bs, A=A, Atop=Atop, E=E,
                hi=N - len(top))
