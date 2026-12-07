"""Transcription of Obligations.lean interface v3 (origin/exp/binary-final d6da37d):
square gadget (extra base j*j, exponents e and 2e) and LayoutOK n L m levels with a chain of
coin levels.  Unchanged definitions are imported from lean_defs.py; everything that mentions the
gadget or the bank is re-transcribed here.  Layout dict: groups, junk, j, e.
"""
from collections import Counter
from lean_defs import (oddPart, colKeys, colLen, start1, lhsSum, rhsSum, ZeroSum, defectAt,
                       gDefect, junkSizes, O1_holds)


def isBase(n, j, x):
    return ((4 * oddPart(x) <= 2 * n) and not (n % 4 == 2 and x == 1)) or (n % 4 == 1 and x == j * j)


def expList(n, j):
    return [x for x in range(1, 2 * n + 1) if not isBase(n, j, x)]


def colStart(n, L, k):
    return 1 if (n % 4 == 1 and k == L['j']) else 0


def layoutExps(n, L):
    out = []
    for k in colKeys(n):
        for g in L['groups'].get(k, []):
            out += [e for e, b in g]
    out += list(L['junk'])
    if n % 4 == 1:
        out += [L['e'], 2 * L['e']]
    return out


def layoutSizes(n, L):
    out = []
    for k in colKeys(n):
        out += [abs(gDefect(g)) for g in L['groups'].get(k, [])]
    out += junkSizes(start1(n), L['junk'])
    return out


def LevelChain(S, levels):
    # | S, (c, w) :: l => 4 < w ∧ w ≤ S ∧ LevelChain (S + c * w) l
    for c, w in levels:
        if not (4 < w and w <= S):
            return False
        S += c * w
    return True


def levelTotal(levels):
    return sum(c * w for c, w in levels)


def layoutOK_fields(n, L, m, levels):
    res = {}
    keys = colKeys(n)
    bad = [(k, colStart(n, L, k), sum(len(g) for g in L['groups'].get(k, [])), colLen(n, k))
           for k in keys
           if colStart(n, L, k) + sum(len(g) for g in L['groups'].get(k, [])) != colLen(n, k)]
    ok1 = start1(n) + len(L['junk']) == colLen(n, 1)
    res['len'] = (not bad and ok1, dict(badcols=bad[:5], col1=(start1(n), len(L['junk']), colLen(n, 1))))
    if n % 4 == 1:
        j = L['j']
        conds = dict(j_in=j in keys, nonbase=2 * n < 4 * (j * j), le=j * j <= 2 * n)
        res['ghost'] = (all(conds.values()), {k: v for k, v in conds.items() if not v})
    else:
        res['ghost'] = (True, 'vacuous')
    badz = [(k, g) for k in keys for g in L['groups'].get(k, []) if not ZeroSum(g)]
    res['zero'] = (not badz, badz[:3])
    a, b = Counter(layoutExps(n, L)), Counter(expList(n, L['j']))
    res['cover'] = (a == b, dict(extra=sorted((a - b).elements())[:10], missing=sorted((b - a).elements())[:10]))
    sizes = layoutSizes(n, L)
    c = Counter(sizes)
    res['bank1'] = (1 in c, c[1])
    res['bank2'] = (2 in c, c[2])
    res['bank4'] = (m <= c[4], c[4])
    ws = [w for _, w in levels]
    res['lvDistinct'] = (len(set(ws)) == len(ws), ws)
    badl = [(cc, w, c[w]) for cc, w in levels if cc > c[w]]
    res['bankLv'] = (not badl, badl)
    res['chain'] = (LevelChain(4 * m + 4, levels), (4 * m + 4, levels))
    mx = max(sizes) if sizes else 0
    res['maxBound'] = (mx <= 4 * m + 4 + levelTotal(levels), (mx, 4 * m + 4 + levelTotal(levels)))
    res['parity'] = (sum(sizes) % 2 == 0, sum(sizes) % 2)
    return res, sizes
