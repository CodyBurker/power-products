"""Agent D2: TERMINAL gadget search for a target n = 1 (mod 4) (untrusted aid; tilings checked exactly).

Target N = 2n = 2 (mod 8).  Instead of the pre-gadget (two free exponents) the last step produces a
genuine class-1 design:
  - p odd, p^2 in a run of consecutive odd numbers tiled by run quads (an 'O-runway'), p^2 + 1 in a
    run of C elements tiled by run quads (a 'C-runway'; needs p^2 > N/2);
  - p^2 becomes a base, it carries an exponent e; a special piece P (2..4 elements of E, signs) with
    signed sum 2e sits on cells of column p (p-adic: sum(P) - 2e = 0);
  - one free exponent z (pair 1^z); everything else in zero-sum tiles of sizes 3, 4, 5.
Gadget pool = end extremes (lengths g = r + 4J) + an O-block of `lo` consecutive odd numbers starting
at p^2 - 2*aO + an C-block of `lc` consecutive C elements starting at p^2 + 1 - 4*aC
(aO, aC = alignment of p^2, p^2+1 in the runway quad grid: data, all 4 x 4 cases are required).
Usage: terminal.py
"""
import sys, itertools
from collections import defaultdict
from ortools.sat.python import cp_model
from ends import end_elems
from chain import candidate_tiles
ENDS = ('Olo', 'Ohi', 'Clo', 'Chi')


def specials(pool, P2):
    """signed subsets S (size 2..4, not containing P2) and e in pool with sum(S) = 2e."""
    S = set(pool)
    out = []
    els = [x for x in pool if x != P2]
    for k in (2, 3, 4):
        for comb in itertools.combinations(els, k):
            for signs in itertools.product((1, -1), repeat=k):
                if signs[0] != 1:
                    continue
                t = sum(sg * x for sg, x in zip(signs, comb))
                if t > 0 and t % 2 == 0 and t // 2 in S and t // 2 not in comb and t // 2 != P2:
                    out.append((comb, signs, t // 2))
    return out


def solve(N, P2, g, lo, lc, aO, aC, timeout=20.0):
    pool = []
    for e, ge in zip(ENDS, g):
        pool += end_elems(N, e, 0, ge)
    pool += [P2 - 2 * aO + 2 * k for k in range(lo)]
    pool += [P2 + 1 - 4 * aC + 4 * k for k in range(lc)]
    if len(set(pool)) != len(pool):
        return 'overlap'
    pool = sorted(pool)
    cands = list(candidate_tiles(pool, {3, 4, 5}).items())
    sp = specials(pool, P2)
    m = cp_model.CpModel()
    X = [m.NewBoolVar('') for _ in cands]
    Y = [m.NewBoolVar('') for _ in sp]
    occ = defaultdict(list)
    for v, (fs, t) in zip(X, cands):
        if P2 in fs:
            m.Add(v == 0)
        for x in fs:
            occ[x].append(v)
    eon = defaultdict(list)
    for v, (comb, signs, e) in zip(Y, sp):
        for x in comb:
            occ[x].append(v)
        eon[e].append(v)
    F = {x: m.NewBoolVar('') for x in pool}
    m.AddExactlyOne(Y)
    for x in pool:
        if x == P2:
            m.Add(F[x] == 0)
            continue
        m.AddExactlyOne(occ[x] + eon[x] + [F[x]])
    m.Add(sum(F.values()) == 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 'unknown'
    tiles = [t for v, (fs, t) in zip(X, cands) if s.Value(v)]
    spec = [z for v, z in zip(Y, sp) if s.Value(v)][0]
    free = [x for x in pool if s.Value(F[x])]
    # exact re-check
    for t in tiles:
        assert sum(t) == 0 and len(t) in (3, 4, 5)
    comb, signs, e = spec
    assert sum(sg * x for sg, x in zip(signs, comb)) == 2 * e
    used = [abs(x) for t in tiles for x in t] + list(comb) + [e] + free + [P2]
    assert sorted(used) == pool
    return tiles, spec, free


def sym(N, P2, x):
    if abs(x - P2) < 64:
        return 'p2%+d' % (x - P2)
    for a, b in ((1, 4), (1, 2), (1, 1)):
        if abs(x - a * N // b) < 64:
            return '%s%+d' % ('N' if b == 1 else 'N/%d' % b, x - a * N // b)
    return str(x)


if __name__ == '__main__':
    R = {'0->1': [(0, 1, 0, 1), (2, 1, 2, 1)], '2->1': [(1, 1, 1, 3), (3, 1, 3, 3)]}
    # test points: N = 2 mod 8, p odd with N/2 < p^2 <= 0.9 N, far from the ends
    pts = []
    for N, fr in ((2 ** 16 + 2 + 8 * 17, 0.6), (2 ** 18 + 2 + 8 * 101, 0.75), (2 ** 20 + 2 + 8 * 333, 0.9)):
        p = int((fr * N) ** 0.5)
        p -= 1 - p % 2
        pts.append((N, p * p))
    for name, rs in R.items():
        for r in rs:
            for aO in range(4):
                for aC in range(4):
                    found = None
                    for J in ((0, 0, 1, 0), (0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 1, 1), (0, 1, 1, 0)):
                        g = tuple(ri + 4 * j for ri, j in zip(r, J))
                        for lo, lc in ((4, 4), (8, 4), (4, 8), (8, 8)):
                            res = []
                            for N, P2 in pts:
                                res.append(solve(N, P2, g, lo, lc, aO, aC, timeout=8.0))
                                if not isinstance(res[-1], tuple):
                                    break
                            if len(res) == 3 and all(isinstance(x, tuple) for x in res):
                                found = (g, lo, lc, res[0])
                                break
                        if found:
                            break
                    if not found:
                        print(name, r, 'aO=%d aC=%d' % (aO, aC), 'NONE', flush=True)
                        continue
                    g, lo, lc, (tiles, spec, free) = found
                    N, P2 = pts[0]
                    comb, signs, e = spec
                    print(name, r, 'aO=%d aC=%d' % (aO, aC), 'g=%s lo=%d lc=%d' % (g, lo, lc),
                          'e=%s piece=%s free=%s n3,n4,n5=%s' % (
                              sym(N, P2, e), [('+' if sg > 0 else '-') + sym(N, P2, x) for sg, x in zip(signs, comb)],
                              [sym(N, P2, x) for x in free],
                              tuple(sum(len(t) == k for t in tiles) for k in (3, 4, 5))),
                          [[('+' if v > 0 else '-') + sym(N, P2, abs(v)) for v in t] for t in tiles], flush=True)
