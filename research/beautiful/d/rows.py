"""Agent D2: the 16 gadget rows with the FEWEST ODD TILES, their tile counts (n3, n4, n5), and an
exact check of each rank tiling on whole residue classes (N' mod 8 for end-only rows, N' mod 16 for
rows with an eighth site), at sizes 2^10..2^40 (affine argument: END_LEMMA.md §3).
Usage: rows.py > rows_out.txt
"""
import sys, itertools
from collections import defaultdict
from ortools.sat.python import cp_model
from ends import end_elems
from chain import candidate_tiles
from gadget import ENDS, reachable, FREE, sym
from gadget2 import SITES, site_elems, sym2
import verify_all as V


def solve_min(N, gend, gs, nfree, one_opt, allowed=None, timeout=20.0):
    pool = []
    for e, ge in zip(ENDS, gend):
        pool += end_elems(N, e, 0, ge)
    for (ch, a, b), g in zip(SITES, gs):
        pool += site_elems(N, ch, a, b, g)
    if len(pool) != len(set(pool)):
        return None
    seg = {e: set(end_elems(N, e, 0, ge)) for e, ge in zip(ENDS, gend)}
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
    if allowed is not None:   # free elements only at the allowed ends (D's FREE table)
        ok = set(x for al in allowed for e in al for x in seg[e])
        for x in pool:
            if x != 1 and x not in ok:
                m.Add(F[x] == 0)
    odd = [v for v, (fs, t) in zip(X, cands) if len(t) != 4]
    m.Minimize(sum(odd) * 100 + sum(v * (len(t) == 5) for v, (fs, t) in zip(X, cands)))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    tiles = [t for v, (fs, t) in zip(X, cands) if s.Value(v)]
    return tiles, [x for x in pool if s.Value(F[x])], st == cp_model.OPTIMAL


def classcheck(Np0, t, gend, gs, tiles, frees, one, mod):
    ranks = V.gset(Np0, gend, gs)
    ranks[1] = 'ONE'
    rt = [[(1 if v > 0 else -1, ranks[abs(v)]) for v in tt] for tt in tiles]
    rf = [ranks[x] for x in frees if x != 1]
    n = 0
    for mag in range(10, 41, 3):
        for k in range(3):
            Np = (1 << mag) + mod * (7 + 13 * k)
            Np += (Np0 - Np) % mod
            if not V.check(Np, gend, gs, rt, rf, one):
                return False, Np
            n += 1
    return True, n


if __name__ == '__main__':
    seen = set()
    for (pc, t, cc, r, gp) in reachable():
        if (pc, t, r) in seen:
            continue
        seen.add((pc, t, r))
        nfree = {0: 1, 1: 2, 2: 0, 3: 1}[cc]
        best = None
        sites_opts = list(itertools.product((0, 4), repeat=2)) if pc == 1 else [(0, 0)]
        for mod in ((16,) if pc == 1 else (8,)):
            pass
        opts = []
        for J in itertools.product(range(3), repeat=4):
            gend = tuple(ri + 4 * j for ri, j in zip(r, J))
            for sv in sites_opts:
                gs = (0,) + sv + (0,) * (len(SITES) - 3)
                opts.append((sum(gend) + sum(gs), gend, gs))
        opts.sort()
        mod = 16 if pc == 1 else 8
        results = []
        for tot, gend, gs in opts[:60]:
            ok_all = True
            rows = []
            # every residue class of N' mod `mod` compatible with the transition
            Nclasses = sorted(set(((2 * (8 * k + 2 * pc) + 2 * t) % mod) for k in range(mod)))
            for ncl in Nclasses:
                Np0 = (1 << 21) + ncl
                one = cc == 2
                res = solve_min(Np0, gend, gs, nfree, one,
                                allowed=None if (pc == 1 or cc == 2) else FREE[(pc, t)])
                if res is None:
                    ok_all = False
                    break
                tiles, frees, opt = res
                good, info = classcheck(Np0, t, gend, gs, tiles, frees, one, mod)
                if not good:
                    ok_all = False
                    break
                rows.append((ncl, tiles, frees, opt, info, Np0))
            if ok_all:
                results.append((gend, gs, rows))
                if len(results) >= 3:
                    break
        if not results:
            print('pc=%d t=%d cc=%d r=%s: NONE' % (pc, t, cc, r), flush=True)
            continue
        # choose the lift with the fewest odd tiles (then smallest)
        def cost(R):
            return (max(sum(len(x) != 4 for x in row[1]) for row in R[2]), sum(R[0]) + sum(R[1]))
        results.sort(key=cost)
        gend, gs, rows = results[0]
        for ncl, tiles, frees, opt, info, Np0 in rows:
            n3 = sum(len(x) == 3 for x in tiles); n4 = sum(len(x) == 4 for x in tiles); n5 = sum(len(x) == 5 for x in tiles)
            print('pc=%d t=%d cc=%d r=%s N\'mod%d=%d g=%s sites=%s (n3,n4,n5)=(%d,%d,%d) optimal=%s checked=%s free=%s tiles=%s' % (
                pc, t, cc, r, mod, ncl, gend, gs[1:3], n3, n4, n5, opt, info,
                [sym2(Np0, x) for x in frees],
                [[('+' if v > 0 else '-') + sym2(Np0, abs(v)) for v in tt] for tt in tiles]), flush=True)
