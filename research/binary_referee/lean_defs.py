"""Independent Python transcription of the frozen Lean interface
origin/exp/binary-final:research/binary_final/Obligations.lean (v1, commit c5e6c24).

Every function mirrors the Lean definition of the same name, including Nat truncation,
list order and sign conventions.  A Layout is a dict:
  groups : dict k -> list of groups; a group is a list of (exponent, side) with side True = lhs
  junk   : list of exponents
  j, e   : ints
  gj, g3 : groups
Untrusted referee tool (agent R).
"""
from collections import Counter


def oddPart(x):
    # def oddPart (x) := if x ≠ 0 ∧ x % 2 = 0 then oddPart (x / 2) else x
    while x != 0 and x % 2 == 0:
        x //= 2
    return x


def isBase(n, j, x):
    return ((4 * oddPart(x) <= 2 * n) and not (n % 4 == 2 and x == 1)) or (n % 4 == 1 and x == 3 * j)


def expList(n, j):
    # (List.range' 1 (2 * n)).filter (fun x => !isBase n j x);  range' 1 m = [1, ..., m]
    return [x for x in range(1, 2 * n + 1) if not isBase(n, j, x)]


def colKeys(n):
    # (List.range (n / 2 + 1)).filter (k % 2 == 1 && 3 ≤ k && 4 * k ≤ 2 * n)
    return [k for k in range(n // 2 + 1) if k % 2 == 1 and 3 <= k and 4 * k <= 2 * n]


def natlog2(x):
    # Nat.log 2 x = floor(log2 x) for x >= 1, and 0 for x = 0
    return x.bit_length() - 1 if x >= 1 else 0


def colLen(n, k):
    # Nat.log 2 (2 * n / k) + 1   (Nat division; k = 0 gives 2n/0 = 0)
    q = (2 * n) // k if k != 0 else 0
    return natlog2(q) + 1


def start1(n):
    return 1 if n % 4 == 2 else 0


def lhsSum(g):
    return sum(e for e, b in g if b)


def rhsSum(g):
    return sum(e for e, b in g if not b)


def ZeroSum(g):
    return lhsSum(g) == rhsSum(g)


def defectAt(s, g):
    # (if b then -(s*e) else (s*e)) + defectAt (s+1) g
    tot = 0
    for i, (e, b) in enumerate(g):
        tot += -(s + i) * e if b else (s + i) * e
    return tot


def gDefect(g):
    return defectAt(0, g)


def junkSizes(s, l):
    return [(s + i) * e for i, e in enumerate(l)]


def colStart(n, L, k):
    if n % 4 == 1:
        if k == L['j']:
            return len(L['gj'])
        if k == 3:
            return len(L['g3'])
        return 0
    return 0


def layoutExps(n, L):
    out = []
    for k in colKeys(n):
        for g in L['groups'].get(k, []):
            out += [e for e, b in g]
    out += list(L['junk'])
    if n % 4 == 1:
        out += [L['e']] + [e for e, b in L['gj']] + [e for e, b in L['g3']]
    return out


def layoutSizes(n, L):
    out = []
    for k in colKeys(n):
        out += [abs(gDefect(g)) for g in L['groups'].get(k, [])]
    out += junkSizes(start1(n), L['junk'])
    if n % 4 == 1:
        out += [abs(gDefect(L['gj']) + gDefect(L['g3']))]
    return out


def O1_holds(n):
    """O1_baseEnum for one n (exact evaluation of both sides, compared as multisets)."""
    lhs = []
    for k in colKeys(n):
        lhs += [k * 2 ** i for i in range(colLen(n, k))]
    lhs += [2 ** i for i in range(colLen(n, 1))]
    rhs = [x for x in range(1, 2 * n + 1) if 4 * oddPart(x) <= 2 * n]
    return sorted(lhs) == sorted(rhs)


def layoutOK_fields(n, L, m, t, w):
    """Evaluate every field of LayoutOK n L m t w; returns (dict field -> (bool, detail), sizes)."""
    res = {}
    keys = colKeys(n)
    # len
    bad = [(k, colStart(n, L, k), sum(len(g) for g in L['groups'].get(k, [])), colLen(n, k))
           for k in keys
           if colStart(n, L, k) + sum(len(g) for g in L['groups'].get(k, [])) != colLen(n, k)]
    ok1 = start1(n) + len(L['junk']) == colLen(n, 1)
    res['len'] = (not bad and ok1, dict(badcols=bad[:5], col1=(start1(n), len(L['junk']), colLen(n, 1))))
    # ghost
    if n % 4 == 1:
        j = L['j']
        conds = dict(j_in=j in keys, j_ne3=j != 3, three_in=3 in keys, le=3 * j <= 2 * n,
                     nonbase=2 * n < 4 * oddPart(3 * j), g3len=len(L['g3']) <= colLen(n, 3),
                     gj=lhsSum(L['gj']) + L['e'] == rhsSum(L['gj']),
                     g3=lhsSum(L['g3']) + L['e'] == rhsSum(L['g3']))
        res['ghost'] = (all(conds.values()), {k: v for k, v in conds.items() if not v})
    else:
        res['ghost'] = (True, 'vacuous (n % 4 != 1)')
    # zero
    badz = [(k, g) for k in keys for g in L['groups'].get(k, []) if not ZeroSum(g)]
    res['zero'] = (not badz, badz[:3])
    # cover
    a, b = Counter(layoutExps(n, L)), Counter(expList(n, L['j']))
    res['cover'] = (a == b, dict(extra=sorted((a - b).elements())[:10], missing=sorted((b - a).elements())[:10]))
    sizes = layoutSizes(n, L)
    c = Counter(sizes)
    res['bank1'] = (1 in c, None)
    res['bank2'] = (2 in c, None)
    res['bank4'] = (m <= c[4], c[4])
    res['bankW'] = (t <= c[w], c[w])
    res['wRange'] = (4 < w <= 4 * m + 4, (w, 4 * m + 4))
    mx = max(sizes) if sizes else 0
    res['maxBound'] = (mx <= 4 * m + 4 + t * w, (mx, 4 * m + 4 + t * w))
    res['parity'] = (sum(sizes) % 2 == 0, sum(sizes) % 2)
    return res, sizes
