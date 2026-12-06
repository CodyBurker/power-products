"""Classification of paired ("double") odd gadgets for the binary design (untrusted discovery aid).

Setting (see LOG.md, notes.md): exponent pools O = odd numbers in (N/2, N] and
V' = {16m +- 2} in (N/2, N].  A double gadget is a pair of signed zero-sum groups A, B of size
s in {5, 7} which together use one V'-pair {16m+2 (in A), 16m-2 (in B)} and 2(s-1) odd numbers
taken from "clusters": runs of consecutive odd numbers b, b+2, ..., b+2(c-1) (one base b per
cluster).  Every group has exactly one V' element (odd groups need an odd number of even
elements; one is the economical choice).

For each cluster configuration and every assignment of the odd elements to (group, sign) we
compute the two affine relations "sum of A = 0", "sum of B = 0" in the variables
(b_1, ..., b_r, m), and keep the gadget if
  (F) the relations have a solution with all b_i / N and 16m / N in [1/2 + eps, 1 - eps]
      (asymptotic feasibility inside the pools), and integer solutions with odd b_i exist;
  (R) there is a contiguous affine run: steps db_i = +-2 c_i (cluster i tiles a run of
      consecutive odds) and dm != 0 preserving both relations.
Output: counts and the simplest survivors (fewest clusters, smallest |dm|).
Usage: python3 classify.py 5   |   python3 classify.py 7
"""
import sys
import itertools
from fractions import Fraction
from math import gcd

EPS = Fraction(1, 50)


def feasible_real(rows, nvar):
    """rows: list of coefficient lists (len nvar) of homogeneous linear equations.
    Is there z in [1/2+eps, 1-eps]^nvar with rows.z = 0 ?  (grid + solve for <= 2 pivots)"""
    lo, hi = Fraction(1, 2) + EPS, 1 - EPS
    rows = [r for r in rows if any(r)]
    # independent rows
    if len(rows) == 2:
        a, b = rows
        if all(a[i] * b[j] == a[j] * b[i] for i in range(nvar) for j in range(nvar)):
            rows = [a]
    grid = [lo + (hi - lo) * Fraction(t, 12) for t in range(13)]
    if not rows:
        return True
    if len(rows) == 1:
        r = rows[0]
        # min and max of r.z over the box: 0 must lie strictly inside the range
        mn = sum(c * (lo if c > 0 else hi) for c in r)
        mx = sum(c * (hi if c > 0 else lo) for c in r)
        return mn < 0 < mx
    # two independent rows: pick pivots i, j with nonzero 2x2 minor, grid the others
    a, b = rows
    for i, j in itertools.combinations(range(nvar), 2):
        det = a[i] * b[j] - a[j] * b[i]
        if det == 0:
            continue
        others = [k for k in range(nvar) if k not in (i, j)]
        for vals in itertools.product(grid, repeat=len(others)):
            ra = -sum(a[k] * v for k, v in zip(others, vals))
            rb = -sum(b[k] * v for k, v in zip(others, vals))
            zi = Fraction(ra * b[j] - a[j] * rb, det)
            zj = Fraction(a[i] * rb - ra * b[i], det)
            if lo <= zi <= hi and lo <= zj <= hi:
                return True
        return False
    return False


def _minors(rows, k):
    n = len(rows[0])
    g = 0
    if k == 1:
        for r in rows:
            for x in r:
                g = gcd(g, x)
        return g
    a, b = rows
    for i, j in itertools.combinations(range(n), 2):
        g = gcd(g, a[i] * b[j] - a[j] * b[i])
    return g


def integer_ok(eqs, nclu):
    """eqs: list of (coef_b, coef_m, const): sum coef_b*b + coef_m*m + const = 0 with b_i odd.
    Substitute b = 2u + 1 and decide integer solvability of E z = r by determinantal divisors
    (E and [E | r] must have the same gcd of k x k minors for k = 1, ..., rank)."""
    rows, rhs = [], []
    for cb, cm, k in eqs:
        rows.append([2 * c for c in cb] + [cm])
        rhs.append(-k - sum(cb))
    # rank
    full = [r + [x] for r, x in zip(rows, rhs)]
    if _minors(rows, 2) == 0:
        # rank <= 1: rows proportional; augmented must be proportional too
        if _minors(full, 2) != 0:
            return False
        r, x = (rows[0], rhs[0]) if any(rows[0]) else (rows[1], rhs[1])
        g = _minors([r], 1)
        return g != 0 and x % g == 0
    return _minors(rows, 1) == _minors(full, 1) and _minors(rows, 2) == _minors(full, 2)


def mperms(slots):
    """distinct permutations of a multiset (list of labels)"""
    from collections import Counter
    cnt = Counter(slots)
    keys = sorted(cnt)
    n = len(slots)
    out = []
    cur = []
    def rec():
        if len(cur) == n:
            out.append(tuple(cur))
            return
        for k in keys:
            if cnt[k]:
                cnt[k] -= 1
                cur.append(k)
                rec()
                cur.pop()
                cnt[k] += 1
    rec()
    return out


def run_steps(eqs, sizes):
    out = []
    for signs in itertools.product((1, -1), repeat=len(sizes)):
        db = [s * 2 * c for s, c in zip(signs, sizes)]
        for dm in range(-6, 7):
            if dm == 0:
                continue
            if all(sum(c * d for c, d in zip(cb, db)) + cm * dm == 0 for cb, cm, k in eqs):
                out.append((tuple(db), dm))
    return out


def classify(s, configs):
    half = (s - 1) // 2          # plus side has `half` elements, minus side half+1
    results = []
    for sizes in configs:
        elems = [(ci, t) for ci, c in enumerate(sizes) for t in range(c)]
        nodd = len(elems)
        assert nodd == 2 * (s - 1)
        seen = set()
        count = 0
        for vA in (1, -1):              # sign of 16m+2 in A
            for vB in (1, -1):          # sign of 16m-2 in B
                # numbers of odd plus / minus elements in each group
                pA = half - (1 if vA > 0 else 0)
                mA = (s - 1) - pA
                pB = half - (1 if vB > 0 else 0)
                mB = (s - 1) - pB
                slots = ['A+'] * pA + ['A-'] * mA + ['B+'] * pB + ['B-'] * mB
                for perm in mperms(slots):
                    # canonical: skip mirror duplicates later via key
                    eqs = []
                    for g, vs, vc in (('A', vA, 2), ('B', vB, -2)):
                        cb = [0] * len(sizes)
                        k = vs * vc
                        for (ci, t), sl in zip(elems, perm):
                            if sl[0] != g:
                                continue
                            sg = 1 if sl[1] == '+' else -1
                            cb[ci] += sg
                            k += sg * 2 * t
                        eqs.append((tuple(cb), 16 * vs, k))
                    key = tuple(eqs)
                    if key in seen:
                        continue
                    seen.add(key)
                    rows = [list(cb) + [Fraction(cm, 16)] for cb, cm, k in eqs]
                    if not feasible_real(rows, len(sizes) + 1):
                        continue
                    steps = run_steps(eqs, sizes)
                    if not steps:
                        continue
                    if not integer_ok(eqs, len(sizes)):
                        continue
                    count += 1
                    results.append((sizes, (vA, vB), perm, eqs, steps))
        print("config", sizes, "survivors", count, flush=True)
    return results


def show(res, limit=40):
    def cx(r):
        sizes, v, perm, eqs, steps = r
        return (len(sizes), min(abs(d[1]) for d in steps))
    res.sort(key=cx)
    for sizes, v, perm, eqs, steps in res[:limit]:
        elems = [(ci, t) for ci, c in enumerate(sizes) for t in range(c)]
        names = 'yxzwu'
        A = {'+': [], '-': []}
        B = {'+': [], '-': []}
        for (ci, t), sl in zip(elems, perm):
            (A if sl[0] == 'A' else B)[sl[1]].append("%s+%d" % (names[ci], 2 * t))
        (A['+'] if v[0] > 0 else A['-']).append('16m+2')
        (B['+'] if v[1] > 0 else B['-']).append('16m-2')
        print(sizes, "A={%s | %s}" % (', '.join(A['+']), ', '.join(A['-'])),
              "B={%s | %s}" % (', '.join(B['+']), ', '.join(B['-'])),
              "rel", [(cb, cm, k) for cb, cm, k in eqs], "steps", steps[:4])


if __name__ == "__main__":
    s = int(sys.argv[1])
    if s == 5:
        configs = [(4, 4), (2, 6), (8,), (2, 2, 4), (2, 2, 2, 2)]
    else:
        configs = [(4, 4, 4), (4, 8), (2, 4, 6), (12,), (6, 6), (4, 4, 2, 2)]
        if len(sys.argv) > 2:
            configs = [tuple(int(c) for c in a.split(',')) for a in sys.argv[2:]]
    d5 = '--d5' in sys.argv
    if d5:
        sys.argv.remove('--d5')
        if s == 7 and len(sys.argv) <= 2:
            configs = [(4, 4, 4)]
    res = classify(s, configs)
    print("total survivors", len(res))
    if d5:
        # survivors that share the D5 relation 2y - 2x - 16m = 0 (y = cluster 0, x = cluster 1)
        def isd5(eqs):
            return all(cb[:2] in ((2, -2), (-2, 2)) and all(c == 0 for c in cb[2:])
                       and cm == -16 * (cb[0] // 2) and k == 0 for cb, cm, k in eqs)
        res = [r for r in res if isd5(r[3])]
        print("sharing the D5 relation y = x + 8m:", len(res))
    show(res)
