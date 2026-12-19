"""Agent D: gadget search with INTERIOR SITES (eighth points) for the transitions out of class 1.

Interior site (chain, alpha): the g_s chain elements nearest to alpha*N' (O chain = odd numbers in
(N'/4, N'], C chain = 2*odd in (N'/2, N']).  Under doubling an interior block of size m gives 2m
consecutive chain elements around alpha*N'; any even child size m' is allowed (remainders on the two
sides even: run quads, plus one cross quad of two dominoes).  The free exponents may be anywhere in
the pool; for child class 2 the element 1 may be tiled (optional).
Usage: gadget2.py  (prints, for 1 -T0-> 2 and 1 -T1-> 3 and each end residue, the smallest gadget)
"""
import sys
import itertools
from collections import defaultdict
from ortools.sat.python import cp_model
from ends import end_elems
from chain import candidate_tiles
from gadget import ENDS, reachable, sym

import os
SHIFT = int(os.environ.get('SITE_SHIFT', '0'))   # move every interior block by SHIFT chain steps
SITE_SIZES = (0, 4)
SITES = [('O', 1, 2), ('O', 5, 8), ('C', 7, 8), ('O', 3, 8), ('C', 3, 4), ('O', 3, 4), ('C', 5, 8)]


def site_elems(N, chain, a, b, g):
    c = a * N / b
    if chain == 'O':
        xs = [x for x in range(int(c) - 4 * g - 8, int(c) + 4 * g + 8) if x % 2 and N / 4 < x <= N]
    else:
        xs = [x for x in range(int(c) - 8 * g - 16, int(c) + 8 * g + 16) if x % 4 == 2 and N / 2 < x <= N]
    xs.sort(key=lambda x: (abs(x - c), x))
    blk = sorted(xs[:g])
    if SHIFT and g:
        step = 2 if chain == 'O' else 4
        blk = [x + SHIFT * step for x in blk]
    return blk


def try2(N, gend, gsite, nfree, one_opt, timeout=20.0):
    pool = []
    for e, ge in zip(ENDS, gend):
        pool += end_elems(N, e, 0, ge)
    for (ch, a, b), gs in zip(SITES, gsite):
        pool += site_elems(N, ch, a, b, gs)
    if len(pool) != len(set(pool)):
        return 'overlap'
    if one_opt:
        pool.append(1)
    pool = sorted(pool)
    cands = list(candidate_tiles(pool, {3, 4, 5}).items())
    m = cp_model.CpModel()
    X = [m.NewBoolVar('') for _ in cands]
    occ = defaultdict(list)
    for v, (fs, t) in zip(X, cands):
        for x in fs:
            occ[x].append(v)
    F = {x: m.NewBoolVar('') for x in pool}
    for x in pool:
        m.AddExactlyOne(occ[x] + [F[x]])
    m.Add(sum(F[x] for x in pool if x != 1) == nfree)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 'unknown'
    return [t for v, (fs, t) in zip(X, cands) if s.Value(v)], [x for x in pool if s.Value(F[x])]


def sym2(N, x):
    if x == 1:
        return '1'
    best = None
    for a, b in ((1, 4), (1, 2), (1, 1), (5, 8), (7, 8), (3, 8), (3, 4)):
        dd = x - a * N // b
        if best is None or abs(dd) < abs(best[0]):
            best = (dd, '%dN/%d' % (a, b) if b > 1 else 'N')
    return '%s%+d' % (best[1], best[0])


if __name__ == '__main__':
    base = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 20
    nsites = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    done = set()
    for (pc, t, cc, r, gp) in reachable():
        if pc != 1 or (t, r) in done:
            continue
        done.add((t, r))
        nfree = 0 if cc == 2 else 1
        found = None
        opts = []
        for js in itertools.product(range(3), repeat=4):
            for gs in itertools.product(SITE_SIZES, repeat=nsites):
                gend = tuple(ri + 4 * j for ri, j in zip(r, js))
                opts.append((sum(gend) + sum(gs), gend, gs + (0,) * (len(SITES) - nsites)))
        opts.sort()
        for tot, gend, gs in opts:
            Ns = []
            for k in range(3):
                N0 = base + 448 * k + 2
                N0 -= (N0 % 8 - 2) % 8
                Ns.append(2 * N0 + 2 * t)
            res0 = None
            ok = True
            for Np in Ns:
                res = try2(Np, gend, gs, nfree, cc == 2, timeout=10.0)
                if not isinstance(res, tuple):
                    ok = False
                    break
                res0 = res0 or (Np, res)
            if ok:
                found = (gend, gs, res0)
                break
        if not found:
            print('1 -%s-> %d r=%s: none' % ('T1' if t else 'T0', cc, r))
        else:
            gend, gs, (Np, (tiles, frees)) = found
            print('1 -%s-> %d r=%s: ends g=%s sites=%s free=%s tiles=%s' % (
                'T1' if t else 'T0', cc, r, gend, dict(zip(['%s%d/%d' % s for s in SITES], gs)),
                [sym2(Np, x) for x in frees],
                [[('+' if v > 0 else '-') + sym2(Np, abs(v)) for v in tt] for tt in tiles]))
        sys.stdout.flush()
