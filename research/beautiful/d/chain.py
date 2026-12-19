"""Agent D: bounded-interface doubling chains (untrusted discovery aid; checks are exact).

RELAXED DESIGN at N (N = 2n):  cols[k] (k odd, 3 <= k <= N/4) = list of tiles, bottom to top;
each tile = list of signed exponents (zero signed sum), sizes 3..5, total length = L_N(k);
singles = list of f(N) = L1(N) + Delta(N) exponents (column 1, incl. the slot of base 1),
Delta = |E| - |B| = 0, +2, -2, 0 for n = 0, 1, 2, 3 mod 4.  Every element of E(N) is used once.
What is NOT checked here (stated hypotheses): the 2-adic balance (Agent C) and, for n = 1 mod 4,
the realisation of the two surplus singles by a coupling gadget (terminal lemma, Design L).
For n = 0, 2, 3 mod 4 a relaxed design + 2-adic balance is a genuine solution (n = 2: exponent 1
takes one column-1 cell; L1 - 2 singles + exponent 1 = L1 - 1 cells, no discard).

STEP N -> N' (N' = 2N or 2N+2):
  1. every tile of column k splits (co-oriented, same order) into children for columns 2k-1, 2k+1;
  2. DISSOLVE (put back into the pool): tiles containing an element that is not in E(N') or lies
     within W positions of one of the four run ends of E(N') (O = odd (N'/4, N'], C = 2 odd
     (N'/4, N'/2]); the top tile of every column whose length changed (frontier); children whose
     column is not a base column at N'; column 3 (child of column 1) is an empty hole;
     a column whose length grew by one gets a hole on top;
  3. pool = dissolved elements in E(N') + children of the singles + new elements (2N+1, 2N+2,
     corrections); CP-SAT chooses f(N') singles and fills every hole with tiles (sizes 3..5).
The number of dissolved tiles is the 'interface' actually used; it is reported per step.
Usage: chain.py N0 steps W seed
"""
import sys
import random
import time
from collections import defaultdict
from ortools.sat.python import cp_model


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def E(N):
    return [x for x in range(1, N + 1) if 4 * odd(x) > N]


def L(N, k):
    return (N // k).bit_length()


def Delta(N):
    return {0: 0, 1: 2, 2: -2, 3: 0}[(N // 2) % 4]


def nsingles(N):
    return N.bit_length() + Delta(N)


def base_cols(N):
    return [k for k in range(3, N // 4 + 1, 2)]


def d(x):
    return 1 if x % 2 else 2


def split_tile(t):
    """co-oriented split: eps with sum s*eps*d = 0; returns (plus child, minus child)."""
    reach = {0: []}
    for v in t:
        s = 1 if v > 0 else -1
        new = {}
        for tot, eps in reach.items():
            for e in (1, -1):
                key = tot + s * e * d(abs(v))
                if key not in new:
                    new[key] = eps + [e]
        reach = new
    eps = reach[0]
    plus = [(1 if v > 0 else -1) * (2 * abs(v) + e * d(abs(v))) for v, e in zip(t, eps)]
    minus = [(1 if v > 0 else -1) * (2 * abs(v) - e * d(abs(v))) for v, e in zip(t, eps)]
    return plus, minus


def near_ends(N, W):
    O = [x for x in range(N // 4 + 1, N + 1) if x % 2]
    C = [2 * k for k in range(N // 4 + 1, N // 2 + 1) if k % 2]
    return set(O[:W]) | set(O[-W:]) | set(C[:W]) | set(C[-W:])


COMP = {3: [3], 4: [4], 5: [5], 6: [3, 3], 7: [3, 4], 8: [3, 5], 9: [4, 5], 10: [3, 3, 4],
        11: [3, 4, 4], 12: [3, 4, 5], 13: [4, 4, 5], 14: [3, 3, 4, 4]}


def comp(h):
    if h in COMP:
        return COMP[h]
    return [4] + comp(h - 4)


CFRAC = [1, 2]   # at least this fraction of the column-1 singles are = 2 mod 4


def candidate_tiles(pool, sizes):
    """all zero-sum signed subsets of pool with size in sizes, as (frozenset, signed list)."""
    from itertools import combinations
    pool = sorted(pool)
    S = set(pool)
    out = {}
    pairs = defaultdict(list)
    for a, b in combinations(pool, 2):
        pairs[a + b].append((a, b))
    if 3 in sizes:
        for a, b in combinations(pool, 2):
            if a + b in S:
                out[frozenset((a, b, a + b))] = [a, b, -(a + b)]
    if 4 in sizes:
        for s, lst in pairs.items():
            for (a, b), (c, e) in combinations(lst, 2):
                if len({a, b, c, e}) == 4:
                    out[frozenset((a, b, c, e))] = [a, b, -c, -e]
        for a, b, c in combinations(pool, 3):
            if a + b + c in S and a + b + c not in (a, b, c):
                out[frozenset((a, b, c, a + b + c))] = [a, b, c, -(a + b + c)]
    if 5 in sizes:
        for a, b, c in combinations(pool, 3):
            t = a + b + c
            if t in pairs:
                for (x, y) in pairs[t]:
                    if len({a, b, c, x, y}) == 5:
                        out[frozenset((a, b, c, x, y))] = [a, b, c, -x, -y]
        for x in pool:
            for s, lst in pairs.items():
                if s >= x:
                    continue
                for (a, b) in lst:
                    for (c, e) in pairs.get(x - s, []):
                        if len({a, b, c, e, x}) == 5:
                            out[frozenset((a, b, c, e, x))] = [a, b, c, e, -x]
    if 6 in sizes:
        trip = defaultdict(list)
        for a, b, c in combinations(pool, 3):
            trip[a + b + c].append((a, b, c))
        for sm, lst in trip.items():
            if len(lst) > 1:
                for t1, t2 in combinations(lst, 2):
                    if not set(t1) & set(t2):
                        out[frozenset(t1 + t2)] = list(t1) + [-x for x in t2]
        for a, b, c, e in combinations(pool, 4):
            sm = a + b + c + e
            for (x, y) in pairs.get(sm, []):
                if len({a, b, c, e, x, y}) == 6:
                    out[frozenset((a, b, c, e, x, y))] = [a, b, c, e, -x, -y]
    return out


SIZES = (3, 4, 5)


def solve(pool, holes, nsing, timeout, seed=0):
    """pool: elements; holes: list of (key, length) filled by comp(length) (only the multiset of
    tile sizes matters here: no 2-adic positions).  Set packing over candidate tiles."""
    pool = sorted(set(pool))
    cands = list(candidate_tiles(pool, set(SIZES)).items())
    m = cp_model.CpModel()
    hv = {}
    for key, h in holes:
        for s in SIZES:
            hv[key, s] = m.NewIntVar(0, h // s, '')
        m.Add(sum(s * hv[key, s] for s in SIZES) == h)
    X = [m.NewBoolVar('') for _ in cands]
    occ = defaultdict(list)
    for v, (fs, t) in zip(X, cands):
        for x in fs:
            occ[x].append(v)
    Sg = {x: m.NewBoolVar('') for x in pool}
    for x in pool:
        m.AddExactlyOne(occ[x] + [Sg[x]])
    m.Add(sum(Sg.values()) == nsing)
    m.Add(sum(Sg[x] for x in pool if x % 2 == 0) >= (nsing * CFRAC[0]) // CFRAC[1])
    for s in SIZES:
        m.Add(sum(v for v, (fs, t) in zip(X, cands) if len(fs) == s) == sum(hv[key, s] for key, h in holes))
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    sol.parameters.random_seed = seed
    st = sol.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, sol.StatusName(st) + ' cands=%d' % len(cands)
    chosen = defaultdict(list)
    for v, (fs, t) in zip(X, cands):
        if sol.Value(v):
            chosen[len(fs)].append(t)
    fill = defaultdict(list)
    for key, h in holes:
        for s in SIZES:
            for _ in range(sol.Value(hv[key, s])):
                fill[key].append(chosen[s].pop())
    return ([x for x in pool if sol.Value(Sg[x])], fill), 'OK'


def verify(N, cols, singles):
    used = []
    for k in base_cols(N):
        ts = cols.get(k, [])
        assert sum(len(t) for t in ts) == L(N, k), (N, k, ts)
        for t in ts:
            assert sum(t) == 0 and 3 <= len(t) <= 5, (N, k, t)
            used += [abs(v) for v in t]
    assert set(cols) <= set(base_cols(N))
    assert len(singles) == nsingles(N), (len(singles), nsingles(N))
    used += singles
    assert len(used) == len(set(used)) and set(used) == set(E(N)), N
    return True


def initial(N, timeout=300, seed=0):
    """fixed compositions, symmetry-free slot model."""
    pool = E(N)
    slots = [(k, s) for k in base_cols(N) for s in comp(L(N, k))]
    m = cp_model.CpModel()
    U = range(len(slots))
    P = {(x, u): m.NewBoolVar('') for x in pool for u in U}
    Q = {(x, u): m.NewBoolVar('') for x in pool for u in U}
    S = {x: m.NewBoolVar('') for x in pool}
    for x in pool:
        m.AddExactlyOne([P[x, u] for u in U] + [Q[x, u] for u in U] + [S[x]])
    m.Add(sum(S[x] for x in pool if x % 2 == 0) >= (nsingles(N) * CFRAC[0]) // CFRAC[1])
    m.Add(sum(S.values()) == nsingles(N))
    for u in U:
        m.Add(sum(P[x, u] + Q[x, u] for x in pool) == slots[u][1])
        m.Add(sum(x * (P[x, u] - Q[x, u]) for x in pool) == 0)
        m.Add(sum(P[x, u] for x in pool) >= 1)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    sol.parameters.random_seed = seed
    st = sol.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError('initial ' + sol.StatusName(st))
    cols = defaultdict(list)
    for u in U:
        cols[slots[u][0]].append([x for x in pool if sol.Value(P[x, u])] + [-x for x in pool if sol.Value(Q[x, u])])
    return dict(cols), [x for x in pool if sol.Value(S[x])]


def step(N, cols, singles, odd_step, W, timeout=60):
    N2 = 2 * N + (2 if odd_step else 0)
    EN2 = set(E(N2))
    ends = near_ends(N2, W)
    bcols = set(base_cols(N2))
    newcols = {}
    pool = []
    holes = []
    ndiss = 0
    for k, ts in cols.items():
        kids = [[], []]
        for t in ts:
            p, mi = split_tile(t)
            kids[0].append(p)
            kids[1].append(mi)
        for kc, ch in zip((2 * k - 1, 2 * k + 1), kids):
            if kc not in bcols:
                for t in ch:
                    pool += [abs(v) for v in t]
                    ndiss += 1
                continue
            keep, h = [], 0
            for t in ch:
                if any(abs(v) not in EN2 or abs(v) in ends for v in t):
                    pool += [abs(v) for v in t if abs(v) in EN2]
                    ndiss += 1
                    h += len(t)
                    # hole bookkeeping: we re-fill the whole column suffix structure as one hole
                    keep.append(None)
                else:
                    keep.append(t)
            # frontier: compare lengths
            target = L(N2, kc)
            cur = sum(len(t) for t in ch)
            if target != cur:
                # dissolve top tile(s) until the remaining top hole has length >= 3
                while keep and (keep[-1] is not None):
                    t = keep.pop()
                    pool += [abs(v) for v in t if abs(v) in EN2]
                    ndiss += 1
                    keep.append(None)
                    break
            # turn runs of None into holes
            final, segs = [], []
            pos = 0
            lens = [len(t) for t in ch]
            j = 0
            run = 0
            idx = 0
            for t, ln in zip(keep, lens):
                if t is None:
                    run += ln
                else:
                    if run:
                        final.append(('H', run))
                        run = 0
                    final.append(t)
            if run or target != cur:
                run += target - cur
                if run > 0:
                    final.append(('H', run))
            assert run >= 0
            newcols[kc] = final
    # column 3 hole (child of column 1) and any base column without parent
    for k in bcols:
        if k not in newcols:
            newcols[k] = [('H', L(N2, k))]
    # pool: children of singles, new elements
    for x in singles:
        for c in (2 * x - d(x), 2 * x + d(x)):
            if c in EN2:
                pool.append(c)
    split_img = set()
    for x in E(N):
        split_img |= {2 * x - d(x), 2 * x + d(x)}
    pool += sorted(EN2 - split_img)
    # tiny holes (< 3) cannot be filled: merge with tile below
    for k, fin in newcols.items():
        changed = True
        while changed:
            changed = False
            for i, t in enumerate(fin):
                if isinstance(t, tuple) and t[1] < 3:
                    # merge with neighbour tile below (or above)
                    nb = i - 1 if i > 0 else i + 1
                    tt = fin[nb]
                    if isinstance(tt, tuple):
                        fin[min(i, nb)] = ('H', t[1] + tt[1])
                    else:
                        pool += [abs(v) for v in tt]
                        ndiss += 1
                        fin[min(i, nb)] = ('H', t[1] + len(tt))
                    del fin[max(i, nb)]
                    changed = True
                    break
            # merge adjacent holes
            for i in range(len(fin) - 1):
                if isinstance(fin[i], tuple) and isinstance(fin[i + 1], tuple):
                    fin[i] = ('H', fin[i][1] + fin[i + 1][1])
                    del fin[i + 1]
                    changed = True
                    break
    holes = []
    for k, fin in newcols.items():
        for i, t in enumerate(fin):
            if isinstance(t, tuple):
                holes.append(((k, i), t[1]))
    pool = sorted(set(pool))
    assert all(x in EN2 for x in pool)
    t0 = time.time()
    r, st = solve(pool, holes, nsingles(N2), timeout)
    info = dict(N2=N2, W=W, pool=len(pool), odd=sum(x % 2 for x in pool), holes=sorted(h for _, h in holes),
                nsing=nsingles(N2), diss=ndiss, status=st, sec=round(time.time() - t0, 1))
    if r is None:
        return None, None, info
    sing2, fill = r
    cols2 = {}
    for k, fin in newcols.items():
        out = []
        for i, t in enumerate(fin):
            if isinstance(t, tuple):
                out += fill[(k, i)]
            else:
                out.append(t)
        cols2[k] = out
    verify(N2, cols2, sing2)
    return cols2, sing2, info


if __name__ == '__main__':
    N0 = int(sys.argv[1])
    steps = int(sys.argv[2])
    W = int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    path = sys.argv[5] if len(sys.argv) > 5 else None   # e.g. '0110' (0: N->2N, 1: N->2N+2)
    rnd = random.Random(seed)
    cols, singles = initial(N0)
    verify(N0, cols, singles)
    print('initial N0=%d ok' % N0)
    N = N0
    for s in range(steps):
        o = (path[s] == '1') if path else (rnd.random() < 0.5)
        for WW in (W, 2 * W, 4 * W, 8 * W):
            cols2, sing2, info = step(N, cols, singles, o, WW)
            print('n=%d -> %s: %s' % (N // 2, 'odd ' if o else 'even', info))
            sys.stdout.flush()
            if cols2 is not None:
                break
        if cols2 is None:
            print('FAILED')
            break
        cols, singles, N = cols2, sing2, info['N2']
