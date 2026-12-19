"""Agent D: the END-GADGET LEMMA search (untrusted discovery aid; tilings are checked exactly).

Recursive scheme (see RULES_T.md).  State at N: at each chain end e (Olo, Ohi, Clo, Chi) the
extreme g_e elements form the 'gadget' (tiled among themselves, cross-end tiles allowed, with the
free exponents inside), followed by >= R run quads (reserve), the rest is bulk.  Under N -> N'
the children of gadget + reserve are the extreme 2(g_e + 4R) + c_e elements of the child end
(c_e from the end table), so the child gadget sizes must satisfy g'_e = 2 g_e + c_e (mod 4) and the
rest is cut into run quads.  Everything therefore reduces to:

GADGET LEMMA(N', r, free): the extreme g_e elements (g_e = r_e mod 4) of the four chain ends of
E(N'), minus the free exponents placed at the prescribed ends, can be tiled by zero-sum tiles of
sizes 3, 4, 5.

This script: (1) enumerates the reachable (class, residue vector, free placement) triples;
(2) for each, finds the smallest g (g_e = r_e + 4 j_e, j_e <= 2) that works for several N' of the
same residue class mod 64 and reports it with the tiling at one N'.
"""
import sys
import itertools
from collections import defaultdict
from ortools.sat.python import cp_model
from ends import end_elems
from chain import candidate_tiles

ENDS = ('Olo', 'Ohi', 'Clo', 'Chi')
# c_e (genuine - split) by (N mod 8, odd_step)
CORR = {(0, 0): (0, 0, 0, 0), (0, 1): (0, 1, 0, 1), (2, 0): (-1, 0, -1, -1), (2, 1): (-1, 1, -1, 0),
        (4, 0): (1, 0, 1, 0), (4, 1): (1, 1, 1, 1), (6, 0): (0, 0, 0, -1), (6, 1): (0, 1, 0, 0)}
# free placement in the child, by (parent class, step): list of allowed end-sets (one per free elt)
FREE = {(0, 0): [('Clo', 'Chi')],                 # child class 0
        (2, 0): [('Olo',)],                       # child class 0
        (3, 0): [],                               # child class 2 (1 is a column-1 single)
        (0, 1): [('Ohi',), ('Clo', 'Chi')],       # child class 1 (pre-gadget: two free)
        (2, 1): [('Olo',), ('Ohi',)],             # child class 1
        (3, 1): [('Ohi',)],                       # child class 3
        (1, 0): None, (1, 1): None}               # NEG (site-parity obstruction)


def reachable():
    """states (n mod 4, r) reachable after >= 2 steps (r depends only on the last two steps)."""
    out = set()
    for cls in range(4):
        for t1 in (0, 1):
            c1 = CORR[(2 * cls, t1)]
            cls1 = (2 * cls + t1) % 4
            for t2 in (0, 1):
                c2 = CORR[(2 * cls1, t2)]
                cls2 = (2 * cls1 + t2) % 4
                r = tuple((2 * a + b) % 4 for a, b in zip(c1, c2))
                out.add((cls1, t2, cls2, r, cls))
    return sorted(out)


def try_gadget(N, g, free, timeout=20.0):
    seg = {e: end_elems(N, e, 0, ge) for e, ge in zip(ENDS, g)}
    pool = sorted(set(x for e in ENDS for x in seg[e]))
    if sum(len(seg[e]) for e in ENDS) != len(pool):
        return 'overlap'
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
    m.Add(sum(F.values()) == len(free))
    for allowed in free:
        m.Add(sum(F[x] for e in allowed for x in seg[e]) >= 1)
    # each free element must be in some allowed set: forbid free elsewhere
    allowed_all = set(x for allowed in free for e in allowed for x in seg[e])
    for x in pool:
        if x not in allowed_all:
            m.Add(F[x] == 0)
    if len(free) == 2 and set(free[0]).isdisjoint(free[1]):
        for allowed in free:
            m.Add(sum(F[x] for e in allowed for x in seg[e]) == 1)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    st = s.Solve(m)
    if st == cp_model.INFEASIBLE:
        return None
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 'unknown'
    tiles = [t for v, (fs, t) in zip(X, cands) if s.Value(v)]
    frees = [x for x in pool if s.Value(F[x])]
    for t in tiles:
        assert sum(t) == 0
    return tiles, frees


def sym(N, x):
    """describe x relative to its end: e.g. N/4+3, N-5, N/2+6."""
    for a, nm in ((4, 'N/4'), (2, 'N/2'), (1, 'N')):
        if abs(x - N // a) < 200:
            dd = x - N // a
            return '%s%+d' % (nm, dd) if dd else nm
    return str(x)


if __name__ == '__main__':
    base = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 20
    states = reachable()
    print('reachable (parent class, step, child class, r=(Olo,Ohi,Clo,Chi) mod 4, grandparent class):')
    seen = set()
    for (pc, t, cc, r, gp) in states:
        key = (pc, t, r)
        if key in seen:
            continue
        seen.add(key)
        free = FREE[(pc, t)]
        if free is None:
            print('  %d -%s-> %d  r=%s : NEG (site-parity obstruction)' % (pc, 'T1' if t else 'T0', cc, r))
            continue
        best = None
        for js in sorted(itertools.product(range(3), repeat=4), key=sum):
            g = tuple(ri + 4 * j for ri, j in zip(r, js))
            if sum(g) < 3 + len(free) and sum(g) > len(free):
                continue
            # N' with the right residue: child N' = 2N (+2), N = 2*pc mod 8 ... test N' = 2*(N0) (+2) for
            # several N0 with N0 mod 8 = 2*pc
            Ns = []
            for k in range(4):
                N0 = base + 64 * k * 7 + 2 * pc
                N0 -= (N0 % 8 - 2 * pc) % 8
                Ns.append(2 * N0 + 2 * t)
            ok = True
            res0 = None
            for Np in Ns:
                res = try_gadget(Np, g, free)
                if not isinstance(res, tuple):
                    ok = False
                    break
                if res0 is None:
                    res0 = (Np, res)
            if ok:
                best = (g, res0)
                break
        if best is None:
            print('  %d -%s-> %d  r=%s : no gadget with j<=2' % (pc, 'T1' if t else 'T0', cc, r))
        else:
            g, (Np, (tiles, frees)) = best
            print('  %d -%s-> %d  r=%s : g=%s  free=%s  tiles=%s' % (
                pc, 'T1' if t else 'T0', cc, r, g, [sym(Np, x) for x in frees],
                [[('+' if v > 0 else '-') + sym(Np, abs(v)) for v in tt] for tt in tiles]))
        sys.stdout.flush()
