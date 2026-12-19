"""Auditor: independent check of the finite tables (target table, double windows, patch worst case)."""
import sys, os
from itertools import combinations
from functools import lru_cache
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
from indep import TILES

def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def typ(t): return (sub(t[1], t[0]), sub(t[2], t[0]))
E1, E2, D5, D7 = (1,0,0,0), (0,1,0,0), (-2,0,1,0), (0,2,0,-1)
AB = {(E1, E2), (D5, E1), (D7, E1)}
def bc(w): return (w[0] + 2*w[2], w[1] + 2*w[3], w[2], -w[3])
types = []
for t in TILES:
    ty = typ(t)
    if ty not in AB and ty not in types: types.append(ty)
STAR = ((3,0,0,-1), (2,-1,0,0))
assert STAR in types
def mx(ty, b):
    u, v = ty
    return max(abs(bc(tuple(2*x+y for x, y in zip(u, v)))[b]), abs(bc(tuple(x+2*y for x, y in zip(u, v)))[b]))
T = [sum(mx(ty, b) for ty in types) + 2*mx(STAR, b) for b in range(4)]
print('non-AB types', len(types), 'target table', T)
# AB tiles: which tiles have AB types
print('tiles with AB type:', sum(typ(t) in AB for t in TILES))

def cover(rest):
    rest = tuple(sorted(rest))
    @lru_cache(None)
    def go(s):
        if not s: return True
        x = s[0]; S = set(s)
        for y in s[1:]:
            for z in s[1:]:
                if z <= y: continue
                w = y + z - x
                if w in S and w != z:
                    if go(tuple(e for e in s if e not in (x, y, z, w))): return True
        return False
    return go(rest)

def dmin(g1, g2):
    for L in range(4, 44, 4):
        for t1 in range(L - g1):
            for t2 in range(L - g2):
                P = {t1, t1+g1, t2, t2+g2}
                if len(P) < 4: continue
                if cover([x for x in range(L) if x not in P]): return L
    return None
DW = {}
for g1 in range(2, 11, 2):
    for g2 in range(g1+2, 21, 2):
        DW[(g1, g2)] = dmin(g1, g2)
print('double windows (min L):', DW, 'count', len(DW))
# also: could a different coupling than 'sorted consecutive' matter? worst case under the doc's rule:
best = 0; arg = None
for big in [None] + list(range(11, 21)):
    gaps = list(range(1, 11)) + ([big] if big else [])
    odd = [g for g in gaps if g % 2]; even = [g for g in gaps if g % 2 == 0]
    for ko in range(0, len(odd)+1, 2):
        for so in combinations(odd, ko):
            for ke in range(0, len(even)+1, 2):
                for se in combinations(sorted(even), ke):
                    tot = sum(2*g for g in so) + sum(DW[(se[i], se[i+1])] for i in range(0, ke, 2))
                    if tot > best: best, arg = tot, (big, so, se)
print('worst patch', best, arg)
