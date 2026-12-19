"""Agent C experiment: cellwise doubling with mirrored twins.

Design at N (N = 0 mod 16): every column k (k odd <= N/4, column 1 included, cell 1 = 2^0 is an
ordinary cell) is a stack of zero-sum tiles (plan: 3, 4, 5 and quads, see plan()).  With
--hered every tile has a self-cancelling shadow (triple odd-even-odd, quad of one parity,
five (1,2,2,2,1) or (2,1,2,1,2)).

Doubling N -> 2N:
  * every tile G of column k at heights h..h+m-1 is split with a split vector eps of
    delta = 0 (if the shadow allows it; otherwise least |delta|); H+ goes to column 2k+1 at
    the same heights, mirror(H-) (upside down) to column 2k-1 at the same heights
    (cellwise map (k, i) -> (2k +- 1, i) of phi.py; column 1 -> columns 1 and 3);
  * the bit transitions of N give pairs (orphan cell, lost cell) (phi.py); for each pair the
    two affected child columns are re-tiled from scratch by CP-SAT (cells fixed, elements of
    the two columns), optionally with the self-cancelling constraint;
  * the 2-adic defect D is computed exactly.  We record D_free (re-tiling ignoring D),
    and whether D = 0 is reachable (a) by the re-tiled columns alone, (b) with coins:
    every mirrored twin pair of one-parity quads may change its delta in A = {0,+-2,+-4}*d.
Usage: twin_double.py N0 steps [--hered] [--seed s]
"""
import sys
import random
import itertools
from ortools.sat.python import cp_model

sys.path.insert(0, __import__('os').path.dirname(__file__))
from shadow import dval, A  # noqa: E402


def v2(m):
    return (m & -m).bit_length() - 1


def odd(m):
    return m >> v2(m)


def E(N):
    return [x for x in range(1, N + 1) if 4 * odd(x) > N]


def collen(N, k):
    return (N // k).bit_length()


def plan(L):
    r = L % 4
    head = {0: [], 1: [5], 2: [3, 3], 3: [3]}[r]
    if L < sum(head):
        raise ValueError(L)
    return head + [4] * ((L - sum(head)) // 4)


SC = {3: [(1, 2, 1)], 4: [(1, 1, 1, 1), (2, 2, 2, 2)], 5: [(1, 2, 2, 2, 1), (2, 1, 2, 1, 2)]}


def tile_columns(N, cols, elems, fixedD=0, hered=False, target=None, timeout=60.0, seed=0,
                 coins=None):
    """cols: dict k -> length (cells 0..L-1 of column k, base k*2^i).  elems: list of values.
    Partition elems over the cells, each column stacked by plan(L), each tile zero-sum.
    D_total = fixedD + D(cells) [+ coin terms]; if target is not None require D_total == target.
    coins: list of value lists (each coin adds one value of its list).
    Returns (dict k -> list of (x, s) bottom-up, D_region, coin values) or None."""
    m = cp_model.CpModel()
    cells = [(k, i) for k in sorted(cols) for i in range(cols[k])]
    assert len(cells) == len(elems), (len(cells), len(elems))
    y = {}
    for e in range(len(elems)):
        for c in range(len(cells)):
            for s in (1, -1):
                y[e, c, s] = m.NewBoolVar('')
    for e in range(len(elems)):
        m.AddExactlyOne([y[e, c, s] for c in range(len(cells)) for s in (1, -1)])
    for c in range(len(cells)):
        m.AddExactlyOne([y[e, c, s] for e in range(len(elems)) for s in (1, -1)])
    val = {c: sum(s * elems[e] * y[e, c, s] for e in range(len(elems)) for s in (1, -1))
           for c in range(len(cells))}
    ev = {c: sum(y[e, c, s] for e in range(len(elems)) if elems[e] % 2 == 0 for s in (1, -1))
          for c in range(len(cells))}
    idx = {cell: c for c, cell in enumerate(cells)}
    segs = []
    for k, L in cols.items():
        cover = {i: [] for i in range(L)}
        for h in range(L):
            for size in (3, 4, 5):
                if h + size > L:
                    continue
                u = m.NewBoolVar('')
                segs.append((k, h, size, u))
                for j in range(size):
                    cover[h + j].append(u)
                cs = [idx[(k, h + j)] for j in range(size)]
                m.Add(sum(val[c] for c in cs) == 0).OnlyEnforceIf(u)
                if hered == 'even':
                    w = m.NewIntVar(0, 3, '')
                    m.Add(sum(1 - ev[c] for j, c in enumerate(cs) if j % 2 == 1) == 2 * w).OnlyEnforceIf(u)
                elif hered:
                    pats = SC[size]
                    b = [m.NewBoolVar('') for _ in pats]
                    m.Add(sum(b) == 1).OnlyEnforceIf(u)
                    for bb, pat in zip(b, pats):
                        for c, dd in zip(cs, pat):
                            m.Add(ev[c] == (1 if dd == 2 else 0)).OnlyEnforceIf([bb, u])
        for i in range(L):
            m.AddExactlyOne(cover[i])
    Dreg = sum(i * val[idx[(k, i)]] for (k, i) in cells)
    zs = []
    if coins:
        for vals in coins:
            z = m.NewIntVarFromDomain(cp_model.Domain.FromValues(sorted(set(vals))), '')
            zs.append((1, z))
    tot = fixedD + Dreg + sum(cmul * z for cmul, z in zs)
    if target is not None:
        m.Add(tot == target)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    s.parameters.random_seed = seed
    st = s.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, ('INFEASIBLE' if st == cp_model.INFEASIBLE else 'UNKNOWN')
    out = {k: [None] * L for k, L in cols.items()}
    for (e, c, sg), v in y.items():
        if s.Value(v):
            k, i = cells[c]
            out[k][i] = (elems[e], sg)
    tiles = {k: [] for k in cols}
    for k, h, size, u in segs:
        if s.Value(u):
            tiles[k].append((h, out[k][h:h + size]))
    for k in tiles:
        tiles[k].sort()
    return (tiles, s.Value(Dreg), [cmul * s.Value(z) for cmul, z in zs]), 'OK'


def to_tiles(colcells):
    """column cell list -> list of (start, tile) by plan."""
    res = []
    h = 0
    for size in plan(len(colcells)):
        res.append((h, colcells[h:h + size]))
        h += size
    return res


def Dof(design):
    return sum(sum((h + p) * s * x for p, (x, s) in enumerate(t)) for tiles in design.values()
               for h, t in tiles)


def check(N, design):
    used = sorted(x for tiles in design.values() for _, t in tiles for x, _ in t)
    assert used == E(N), "exponent set"
    for k, tiles in design.items():
        assert sum(len(t) for _, t in tiles) == collen(N, k), (k,)
        for _, t in tiles:
            assert sum(s * x for x, s in t) == 0
    return Dof(design)


def splits_of(tile):
    pat = [dval(x) for x, _ in tile]
    for eps in itertools.product((1, -1), repeat=len(tile)):
        if sum(s * e * d for (x, s), e, d in zip(tile, eps, pat)) == 0:
            yield eps


def delta_of(tile, eps):
    return sum(p * s * e * dval(x) for p, ((x, s), e) in enumerate(zip(tile, eps)))


def best_split(tile):
    pat = [dval(x) for x, _ in tile]
    best = None
    for eps in itertools.product((1, -1), repeat=len(tile)):
        if sum(s * e * d for (x, s), e, d in zip(tile, eps, pat)) == 0:
            dl = sum(p * s * e * d for p, ((x, s), e, d) in enumerate(zip(tile, eps, pat)))
            if best is None or abs(dl) < abs(best[0]):
                best = (dl, eps)
    return best


def double(N, design, hered, log, timeout=60.0, seed=0):
    M = 2 * N
    new = {k: [] for k in range(1, N // 2 + 1, 2)}
    homeless = []
    deltas = []
    pairinfo = []
    for k, tiles in design.items():
        for h, t in tiles:
            dl, eps = best_split(t)
            deltas.append(dl)
            pairinfo.append((k, h, t, dl))
            hp = [(2 * x + e * dval(x), s) for (x, s), e in zip(t, eps)]
            hm = [(2 * x - e * dval(x), s) for (x, s), e in zip(t, eps)]
            for col, tt in ((2 * k + 1, hp), (2 * k - 1, hm[::-1])):
                L = collen(M, col)
                if h + len(tt) <= L:
                    new[col].append((h, tt))
                else:
                    # lost top cell: keep tile for re-tiling, mark column
                    new[col].append((h, tt))
                    log.setdefault('lostcols', []).append(col)
    # columns whose stacks do not match their new length are re-tiled
    bad = [k for k in new if sum(len(t) for _, t in new[k]) != collen(M, k)]
    log['bad'] = list(bad)
    rng = random.Random(seed)
    short = [k for k in new if k not in bad and 4 <= collen(M, k) <= 6]
    while True:
        fixed = {k: v for k, v in new.items() if k not in bad}
        fixedD = Dof(fixed)
        elems = [x for k in bad for _, t in new[k] for x, _ in t]
        cols = {k: collen(M, k) for k in bad}
        log['twinD'] = fixedD
        r, st = tile_columns(M, cols, elems, fixedD, hered, None, timeout, seed)
        if r is not None:
            break
        if len(bad) - len(log['bad']) >= 6 or not short:
            log['fail'] = 'retile ' + st
            return None
        MINE = {0: 0, 1: 1, 2: 2, 3: 1}
        def surplus(k):
            ne = sum(1 for _, t in new[k] for x, _ in t if x % 2 == 0)
            return ne - MINE[collen(M, k) % 4]
        short.sort(key=lambda k: (-surplus(k), rng.random()))
        h = short[0]
        short.remove(h)
        bad.append(h)
    log['helpers'] = [k for k in bad if k not in log['bad']]
    log['nonzero_delta'] = sum(1 for d in deltas if d)
    log['D_free'] = fixedD + r[1]
    # (2) D = 0 by the re-tiled columns alone
    r0, st0 = tile_columns(M, cols, elems, fixedD, hered, 0, timeout, seed)
    log['D0_alone'] = st0
    if r0 is None:
        # (3) with coins: change the split / mirror side of intact twin pairs
        pairs = [(k, h, t, dl) for (k, h, t, dl) in pairinfo
                 if 2 * k - 1 not in bad and 2 * k + 1 not in bad][:40]
        coins = []
        for k, h, t, dl in pairs:
            opts = {}
            for eps in splits_of(t):
                d2 = delta_of(t, eps)
                for sg in (1, -1):
                    opts.setdefault(sg * 2 * d2 - 2 * dl, (eps, sg))
            coins.append(sorted(opts))
        r0, st0 = tile_columns(M, cols, elems, fixedD, hered, 0, timeout, seed, coins)
        log['D0_coins'] = st0
        if r0 is None:
            return None
        log['coin_changes'] = [v for v in r0[2] if v]
        for (k, h, t, dl), v in zip(pairs, r0[2]):
            if v == 0:
                continue
            eps, sg = None, None
            for e2 in splits_of(t):
                for s2 in (1, -1):
                    if s2 * 2 * delta_of(t, e2) - 2 * dl == v:
                        eps, sg = e2, s2
            hp = [(2 * x + e * dval(x), s) for (x, s), e in zip(t, eps)]
            hm = [(2 * x - e * dval(x), s) for (x, s), e in zip(t, eps)]
            if sg == 1:
                pc, mc = hp, hm[::-1]
            else:
                pc, mc = hp[::-1], hm
            fixed[2 * k + 1] = [(hh, pc if hh == h else tt) for hh, tt in fixed[2 * k + 1]]
            fixed[2 * k - 1] = [(hh, mc if hh == h else tt) for hh, tt in fixed[2 * k - 1]]
    for k in bad:
        fixed[k] = r0[0][k]
    return fixed


def initial(N, hered, timeout=120.0, seed=0):
    cols = {k: collen(N, k) for k in range(1, N // 4 + 1, 2)}
    r, st = tile_columns(N, cols, E(N), 0, hered, None, timeout, seed)
    if r is None:
        raise SystemExit('initial: ' + st)
    return r[0]


def main():
    N0 = int(sys.argv[1])
    steps = int(sys.argv[2])
    hered = 'sc' if '--hered' in sys.argv else ('even' if '--even' in sys.argv else None)
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 0
    d = initial(N0, 'sc' if hered else None, seed=seed)
    N = N0
    print(N, bin(N), 'D =', check(N, d), flush=True)
    for _ in range(steps):
        log = {}
        d2 = double(N, d, hered, log, seed=seed)
        print('  ', {k: v for k, v in log.items() if k != 'lostcols'}, flush=True)
        if d2 is None:
            print(2 * N, 'FAIL')
            return
        N *= 2
        d = d2
        print(N, bin(N), 'D =', check(N, d), flush=True)




# ---------------------------------------------------------------------------------------------
# faster re-tiling: (1) zero-sum grouping for a plan, (2) orders/orientations by a DP on D.

def compositions(L, parts=(3, 4, 5)):
    if L == 0:
        yield ()
        return
    for p in parts:
        if p <= L:
            for rest in compositions(L - p, parts):
                yield (p,) + rest


def group(elems, sizes, timeout=10.0, seed=0):
    m = cp_model.CpModel()
    P = {(i, g): m.NewBoolVar('') for i in range(len(elems)) for g in range(len(sizes))}
    Q = {(i, g): m.NewBoolVar('') for i in range(len(elems)) for g in range(len(sizes))}
    for i in range(len(elems)):
        m.AddExactlyOne([P[i, g] for g in range(len(sizes))] + [Q[i, g] for g in range(len(sizes))])
    for g, sz in enumerate(sizes):
        m.Add(sum(P[i, g] + Q[i, g] for i in range(len(elems))) == sz)
        m.Add(sum(x * (P[i, g] - Q[i, g]) for i, x in enumerate(elems)) == 0)
        # parity: an even number of odd entries is automatic from zero-sum
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 1
    s.parameters.random_seed = seed
    if s.Solve(m) not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    out = [[] for _ in sizes]
    for (i, g), v in P.items():
        if s.Value(v):
            out[g].append((elems[i], 1))
    for (i, g), v in Q.items():
        if s.Value(v):
            out[g].append((elems[i], -1))
    return out


def tile_options(grp, hered):
    """all (D, ordered tile) for orders and orientations of a zero-sum group, D relative."""
    opts = {}
    for perm in itertools.permutations(grp):
        for sg in (1, -1):
            t = [(x, sg * s) for x, s in perm]
            if hered == 'even' and sum(1 for p, (x, _) in enumerate(t) if p % 2 and x % 2) % 2:
                continue
            if hered == 'sc' and 0 not in A(tuple(dval(x) for x, _ in t)):
                continue
            dd = sum(p * s * x for p, (x, s) in enumerate(t))
            opts.setdefault(dd, t)
    return opts


def retile(cols, elems, need, hered, seed=0, max_plans=12, timeout=5.0):
    """cols: k -> length.  need: required D of the region (None = anything).
    Returns (tiles dict, D_region, info) with D_region == need if possible, else closest."""
    rng = random.Random(seed)
    ks = sorted(cols)
    plans = list(itertools.product(*[list(compositions(cols[k])) for k in ks]))
    rng.shuffle(plans)
    best = None
    tried = 0
    ne = sum(1 for x in elems if x % 2 == 0)

    def typeok(sizes):
        t3, t4, t5 = sizes.count(3), sizes.count(4), sizes.count(5)
        return t3 + t5 <= ne <= t3 + 4 * t4 + 3 * t5 and (ne - t3 - t5) % 2 == 0
    plans = [pl for pl in plans if typeok([s for p in pl for s in p])]
    for pl in plans[:max_plans]:
        sizes = [s for p in pl for s in p]
        g = group(elems, sizes, timeout, seed)
        tried += 1
        if g is None:
            continue
        optss = [tile_options(gr, hered) for gr in g]
        if any(not o for o in optss):
            continue
        # DP over tiles: reachable sums
        reach = {0: []}
        for o in optss:
            nr = {}
            for sm, ch in reach.items():
                for dd in o:
                    if sm + dd not in nr:
                        nr[sm + dd] = ch + [dd]
            reach = nr
        tgt = need if need is not None else 0
        sm = min(reach, key=lambda v: abs(v - tgt))
        if best is None or abs(sm - tgt) < abs(best[1] - tgt):
            choice = reach[sm]
            tiles = {k: [] for k in ks}
            j = 0
            for k, p in zip(ks, pl):
                h = 0
                for sz in p:
                    tiles[k].append((h, optss[j][choice[j]]))
                    h += sz
                    j += 1
            best = (tiles, sm, {'plans_tried': tried, 'reach_size': len(reach)})
        if need is None or sm == need:
            break
    return best


def double2(N, design, hered, log, seed=0, max_help=6):
    """as double(), with retile(); D = 0 asked of the re-tiled region alone, then with coins."""
    M = 2 * N
    new = {k: [] for k in range(1, N // 2 + 1, 2)}
    pairinfo = []
    for k, tiles in design.items():
        for h, t in tiles:
            dl, eps = best_split(t)
            pairinfo.append((k, h, t, dl))
            hp = [(2 * x + e * dval(x), s) for (x, s), e in zip(t, eps)]
            hm = [(2 * x - e * dval(x), s) for (x, s), e in zip(t, eps)]
            new[2 * k + 1].append((h, hp))
            new[2 * k - 1].append((h, hm[::-1]))
    bad = [k for k in new if sum(len(t) for _, t in new[k]) != collen(M, k)]
    log['bad'] = list(bad)
    rng = random.Random(seed)
    MINE = {0: 0, 1: 1, 2: 2, 3: 1}

    def surplus(k):
        ne = sum(1 for _, t in new[k] for x, _ in t if x % 2 == 0)
        return ne - MINE[collen(M, k) % 4]
    pool = [k for k in new if k not in bad and 4 <= collen(M, k) <= 7]
    while True:
        fixed = {k: v for k, v in new.items() if k not in bad}
        fixedD = Dof(fixed)
        elems = [x for k in bad for _, t in new[k] for x, _ in t]
        cols = {k: collen(M, k) for k in bad}
        r = retile(cols, elems, -fixedD, hered, seed)
        if r is not None:
            break
        if len(bad) - len(log['bad']) >= max_help or not pool:
            log['fail'] = 'no re-tiling'
            return None
        pool.sort(key=lambda k: (-surplus(k), rng.random()))
        bad.append(pool.pop(0))
    log['helpers'] = [k for k in bad if k not in log['bad']]
    log['cells_retiled'] = len(elems)
    log['twin_part'] = fixedD
    log['region_D'] = r[1]
    log['D_after'] = fixedD + r[1]
    log.update(r[2])
    for k in bad:
        fixed[k] = r[0][k]
    tot = fixedD + r[1]
    if tot != 0:
        # coins: intact one-parity quad pairs change 2*delta by a multiple of 4 (<= 8 each)
        pairs = [(k, h, t, dl) for (k, h, t, dl) in pairinfo
                 if 2 * k - 1 not in bad and 2 * k + 1 not in bad]
        used = 0
        for k, h, t, dl in pairs:
            if tot == 0:
                break
            opts = {}
            for eps in splits_of(t):
                d2 = delta_of(t, eps)
                for sg in (1, -1):
                    opts.setdefault(sg * 2 * d2 - 2 * dl, (eps, sg))
            v = min(opts, key=lambda v: abs(tot + v))
            if abs(tot + v) >= abs(tot):
                continue
            eps, sg = opts[v]
            hp = [(2 * x + e * dval(x), s) for (x, s), e in zip(t, eps)]
            hm = [(2 * x - e * dval(x), s) for (x, s), e in zip(t, eps)]
            pc, mc = (hp, hm[::-1]) if sg == 1 else (hp[::-1], hm)
            fixed[2 * k + 1] = [(hh, pc if hh == h else tt) for hh, tt in fixed[2 * k + 1]]
            fixed[2 * k - 1] = [(hh, mc if hh == h else tt) for hh, tt in fixed[2 * k - 1]]
            tot += v
            used += 1
        log['coin_pairs_used'] = used
    return fixed


def main2():
    N0 = int(sys.argv[2])
    steps = int(sys.argv[3])
    hered = 'even' if '--even' in sys.argv else ('sc' if '--hered' in sys.argv else None)
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 0
    d = initial(N0, 'sc' if hered else None, seed=seed)
    N = N0
    print(N, bin(N), 'D =', check(N, d), flush=True)
    for _ in range(steps):
        log = {}
        d2 = double2(N, d, hered, log, seed=seed)
        print('  ', log, flush=True)
        if d2 is None:
            print(2 * N, 'FAIL')
            return
        N *= 2
        d = d2
        print(N, bin(N), 'D =', check(N, d), flush=True)


if __name__ == '__main__':
    main2() if sys.argv[1] == 'v2' else main()
