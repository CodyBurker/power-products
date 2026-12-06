"""Finite facts for the M3 proof (research/m3_proof.md), computed from the Lean data.

Every number here is a finite computation that Lean can redo with `decide +kernel`:
  * TILES: the 49 fixed tiles, parsed from PowerProducts/Tiling.lean (exponent vectors over 2,3,5,7)
  * the non-AB types, the target table T_b (per basis direction),
  * R_g, D_g (mod 210), the lags e_g of the admissible q sequence,
  * the patch-window table (windows.py) and the worst-case patch length.
Usage: .venv/bin/python research/scratch/m3/proof/facts.py
"""
import os
import re
import sys
from fractions import Fraction
from itertools import combinations
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path[:0] = [os.path.join(HERE, '..')]


def val(v):
    return 2 ** v[0] * 3 ** v[1] * 5 ** v[2] * 7 ** v[3]


def parse_tiles():
    src = open(os.path.join(ROOT, 'PowerProducts', 'Tiling.lean')).read()
    body = src[src.index('def fixedTiles'):]
    body = body[:body.index(']\n') + 1]
    vecs = [tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', body)]
    assert len(vecs) % 4 == 0
    return [tuple(vecs[i:i + 4]) for i in range(0, len(vecs), 4)]


TILES = parse_tiles()
assert len(TILES) == 49


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def typ(t):
    return sub(t[1], t[0]), sub(t[2], t[0])


E1, E2, D5, D7 = (1, 0, 0, 0), (0, 1, 0, 0), (-2, 0, 1, 0), (0, 2, 0, -1)
AB1, AB2, AB3 = (E1, E2), (D5, E1), (D7, E1)
STAR = ((3, 0, 0, -1), (2, -1, 0, 0))


def basis_coord(w):
    """Lean `basisCoord`: coordinates of w in the basis (e1, e2, d5, d7)."""
    return (w[0] + 2 * w[2], w[1] + 2 * w[3], w[2], -w[3])


def add(*vs):
    return tuple(sum(x) for x in zip(*vs))


def smul(c, v):
    return tuple(c * x for x in v)


def nonab_types():
    ts = []
    for t in TILES:
        ty = typ(t)
        if ty in (AB1, AB2, AB3) or ty in ts:
            continue
        ts.append(ty)
    return ts


def single_defects(ty):
    u, v = ty
    return [add(smul(2, u), v), add(u, smul(2, v))]       # plus_gadgets with a block (1, 2)


def target_table():
    """T_b = sum over non-AB types of max_orientation |coord_b| + 2 * (star's max): bound on |t_b|
    for X = (one single per non-AB type) + (the star pair)."""
    ts = nonab_types()
    m = {ty: [max(abs(basis_coord(d)[b]) for d in single_defects(ty)) for b in range(4)] for ty in ts}
    T = [sum(m[ty][b] for ty in ts) + 2 * m[STAR][b] for b in range(4)]
    return T, len(ts)


ROUGH = [r for r in range(210) if gcd(r, 210) == 1]
RSET = set(ROUGH)


def R_set(g):
    """x mod 210 for pairs (x, x+g) with no rough number strictly inside."""
    return [r for r in range(210) if not any((r + i) % 210 in RSET for i in range(1, g))]


def D_set(g):
    R = R_set(g)
    return sorted({(b - a) % 210 for a in R for b in R})


def lag(g):
    """e_g = max_{i=1..d} (210 (i-1) - d (a_i - g - 1)), a_i the i-th q >= g+1 with q mod 210 in D_g.
    Then d (a_i - g - 1) >= 210 (i - 1) - e_g for every i >= 1 (periodicity a_{i+d} = a_i + 210)."""
    D = set(D_set(g))
    d = len(D)
    a, q = [], g + 1
    while len(a) < d:
        if q % 210 in D:
            a.append(q)
        q += 1
    return max(210 * i - d * (a[i] - g - 1) for i in range(d)), d


def windows_facts():
    from windows import get_table
    W = get_table()
    # check the table (same check as windows.py main)
    for k, (L, pp, sq) in W.items():
        pts = sorted([t for t, g in pp] + [t + g for t, g in pp] +
                     [x + i * p + j * q for x, p, q in sq for i in (0, 1) for j in (0, 1)])
        assert pts == list(range(L)), k
        assert L % 4 == (0 if len(k) == 2 else (2 * k[0]) % 4)
    # worst case patch length over all leftover configurations
    best = (0, None)
    for big in [None] + list(range(11, 21)):
        gaps = list(range(1, 11)) + ([big] if big else [])
        odd = [g for g in gaps if g % 2]
        even = [g for g in gaps if g % 2 == 0]
        for ko in range(0, len(odd) + 1, 2):
            for so in combinations(odd, ko):
                lo = sum(W[(g,)][0] for g in so)
                for ke in range(0, len(even) + 1, 2):
                    for se in combinations(even, ke):
                        se = sorted(se)
                        le = sum(W[(se[i], se[i + 1])][0] for i in range(0, ke, 2))
                        if lo + le > best[0]:
                            best = (lo + le, (big, so, tuple(se)))
    shapes = set()
    for k, (L, pp, sq) in W.items():
        for x, p, q in sq:
            shapes.add((min(p, q), max(p, q)))
    return best, sorted(shapes)


if __name__ == '__main__':
    T, nt = target_table()
    print('non-AB types:', nt, ' star is non-AB type:', STAR in nonab_types())
    print('target table T_b (e1, e2, d5, d7):', T)
    for g in range(1, 11):
        e, d = lag(g)
        print('g=%2d |R_g|=%3d |D_g|=%3d lag e_g=%d' % (g, len(R_set(g)), d, e))
    best, shapes = windows_facts()
    print('worst-case patch length:', best)
    print('window square shapes:', shapes)
    tops = sorted(val(t[3]) for t in TILES)
    print('fixed tops:', tops)
    print('sum 1/top:', float(sum(Fraction(1, v) for v in tops)))
