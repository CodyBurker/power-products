"""Square architecture (research prototype; untrusted, every output is checked with verify.check).

Gadget = single-column base tile P*k (P = {s, su, sv, suv} from the greedy tiling of 7-smooth
numbers, k 7-rough) paired with an additive exponent square {x0 + iP + jQ}; corners with i + j
even on the left.  Its imbalance (log L - log R, as a vector of 2,3,5,7-adic valuations) is
    w = P * vec(v) + Q * vec(u)                         (big primes of k cancel exactly)
so no pairing of gadgets into cubes is needed: only the GLOBAL sum of the w's (plus the reserve
part) must vanish in Z^4.  Each gadget has 16 orientations (8 symmetries of the square x sign).

Exponent squares: any two disjoint pairs {x, x+q}, {y, y+q} form the square x + {0,y-x} + {0,q}.
E (the non-bases) is paired in sorted order; under the tiling rule consecutive elements of E differ
by at most ~10 (all 7-rough numbers above A/6 are exponents), so few difference values occur.
Pairs of each difference are grouped two by two; an odd one goes to the reserve part X.

Reserve: z small 3-smooth numbers Z (bases) take the exponents X; CP-SAT chooses that bijection
with signs AND the orientations of the last F gadgets so that the total Z^4 imbalance is 0.

Usage: python3 research/scratch/square_construct.py N_FROM N_TO [STEP]
"""
import sys
import time

sys.path.insert(0, 'scripts')
sys.path.insert(0, 'research/scratch')
from ortools.sat.python import cp_model  # noqa: E402

import cube_construct as cc  # noqa: E402
from tiling_construct import rough_upto, tiles_upto  # noqa: E402
from verify import check, factor  # noqa: E402

PS = (2, 3, 5, 7)
RES7 = [True]   # reserve = smallest 7-smooth numbers (False: 3-smooth only)


def vec(x):
    f = factor(x)
    return tuple(f.get(p, 0) for p in PS)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


BAL = ['vector']   # 'vector' (greedy on the Z^4 sum) or 'direction' (1D greedy per direction)
DIRS = [0]
TILING = ['greedy']   # 'greedy' (greedy_tiling.py) or 'hybrid' (data/tilings/hybrid_S1000.json + T0)
_HYB = []


def hybrid_tiles_upto(L):
    """Provable tiling: the finite list for U plus T0 tiles {s,2s,3s,6s}, s = 4^a 9^b 5^c 7^d > S0."""
    if not _HYB:
        import json
        d = json.load(open('data/tilings/hybrid_S1000.json'))
        _HYB.append((d['S0'], [tuple(t) for t in d['tiles']]))
    S0, fin = _HYB[0]
    out = [t for t in fin if t[3] <= L]
    sys.path.insert(0, 'research/scratch')
    from hybrid_tiling import t0_mins
    out += [(x, 2 * x, 3 * x, 6 * x) for x in t0_mins(L // 6) if x > S0 and 6 * x <= L]
    return out


def base_squares(A, avoid=frozenset()):
    out = []
    for t in (hybrid_tiles_upto(A) if TILING[0] == 'hybrid' else tiles_upto(A)):
        for k in rough_upto(A // t[3]):
            if k == 1 and avoid & set(t):
                continue
            out.append((t, k))
    return out


def orientations(x, p, q):
    """The 8 parametrisations (x0, P, Q) of the square x + {0,p} + {0,q}."""
    return [(x, p, q), (x + p, -p, q), (x + q, p, -q), (x + p + q, -p, -q),
            (x, q, p), (x + q, -q, p), (x + p, q, -p), (x + p + q, -q, -p)]


def exponent_squares(E):
    """Sorted pairing of E; pairs of equal difference grouped two by two.
    Returns (squares as (x, p, q), leftover list)."""
    E = sorted(E)
    left = []
    if len(E) % 2:
        left.append(E.pop())
    by_q = {}
    for i in range(0, len(E), 2):
        by_q.setdefault(E[i + 1] - E[i], []).append(E[i])
    sq = []
    for q, xs in sorted(by_q.items()):
        if len(xs) % 2:
            x = xs.pop()
            left += [x, x + q]
        for a, b in zip(xs[0::2], xs[1::2]):
            sq.append((a, b - a, q))
    return sq, left


def construct(n, z=None, F=48, timeout=60):
    N = 2 * n
    if z is None:
        z = 24 + (n - 24) % 4
    pool = cc.smooth_upto(N) if RES7[0] else [x for x in cc.smooth_upto(N) if x % 5 and x % 7]
    Z = set(pool[:z])
    G = (n - z) // 4
    lo, hi = N // 4, N
    while lo < hi:
        mid = (lo + hi) // 2
        if len(base_squares(mid, Z)) >= G:
            hi = mid
        else:
            lo = mid + 1
    A = lo
    bs = sorted(base_squares(A, Z), key=lambda tk: tk[0][3] * tk[1])[:G]
    if len(bs) < G:
        return None, f"base short {len(bs)}/{G}"
    cells = {s * k for t, k in bs for s in t}
    assert len(cells) == 4 * G and not cells & Z
    E = set(range(1, N + 1)) - cells - Z
    sq, X = exponent_squares(E)
    if len(X) > z:
        return None, f"too many leftovers {len(X)} > z = {z}"
    while len(X) < z:                       # break squares into the reserve part
        x, p, q = sq.pop()
        X += [x, x + p, x + q, x + p + q]
    assert len(sq) == G
    # gadgets: base tile (t, k) with exponent square sq[g]
    gad = []
    for (t, k), (x, p, q) in zip(bs, sq):
        s, b, c, d = t
        u, v = sub(vec(b), vec(s)), sub(vec(c), vec(s))
        opts = []
        for x0, P, Q in orientations(x, p, q):
            w = tuple(P * vv + Q * uu for uu, vv in zip(u, v))
            opts.append((w, x0, P, Q, 1))
            opts.append((tuple(-a for a in w), x0, P, Q, -1))
        gad.append(((t, k), opts, (x, p, q, u, v)))
    # greedy orientation for all but the last F gadgets
    S = [0, 0, 0, 0]
    choice = []
    head = gad[:-F] if F else gad
    if BAL[0] == 'direction':
        # coefficient p on direction vec(v), q on vec(u); per direction a descending greedy sign
        from collections import defaultdict
        slots = defaultdict(list)
        for gi, (tk, opts, (x, p, q, u, v)) in enumerate(head):
            slots[v].append((p, gi, 'v'))
            slots[u].append((q, gi, 'u'))
        sign = {}
        for delta, lst in slots.items():
            r = 0
            for c, gi, wh in sorted(lst, reverse=True):
                sg = -1 if r > 0 else 1
                r += sg * c
                sign[gi, wh] = sg
            for i in range(4):
                S[i] += r * delta[i]
        for gi, (tk, opts, (x, p, q, u, v)) in enumerate(head):
            P, Q = sign[gi, 'v'] * p, sign[gi, 'u'] * q
            choice.append(next(o for o in opts if o[2] == P and o[3] == Q and o[4] == 1))
        DIRS[0] = len(slots)
    else:
        for (tk, opts, _) in head:
            best = min(opts, key=lambda o: sum((S[r] + o[0][r]) ** 2 for r in range(4)))
            for r in range(4):
                S[r] += best[0][r]
            choice.append(best)
    tail = gad[-F:] if F else []
    # CP-SAT: orientations of the tail + reserve bijection Z <-> X with signs
    m = cp_model.CpModel()
    o = [[m.NewBoolVar('') for _ in opts] for _, opts, _ in tail]
    for row in o:
        m.AddExactlyOne(row)
    Zs, Xs = sorted(Z), sorted(X)
    y = {(b, e): m.NewBoolVar('') for b in Zs for e in Xs}
    for b in Zs:
        m.AddExactlyOne([y[b, e] for e in Xs])
    for e in Xs:
        m.AddExactlyOne([y[b, e] for b in Zs])
    cz = {}
    for b in Zs:
        w_ = sum(e * y[b, e] for e in Xs)
        sg = m.NewBoolVar('')
        cz[b] = m.NewIntVar(-max(Xs), max(Xs), '')
        m.Add(cz[b] == w_).OnlyEnforceIf(sg)
        m.Add(cz[b] == -w_).OnlyEnforceIf(sg.Not())
    for r in range(4):
        m.Add(S[r] + sum(opt[0][r] * o[g][i] for g, (_, opts, _) in enumerate(tail)
                         for i, opt in enumerate(opts))
              + sum(vec(b)[r] * cz[b] for b in Zs) == 0)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, f"balance failed (A={A}, |S|={S}, X={len(X)})"
    for g, (_, opts, _) in enumerate(tail):
        choice.append(next(opts[i] for i in range(len(opts)) if sv.Value(o[g][i])))
    L, R = [], []
    for ((t, k), _, _), (w, x0, P, Q, sgn) in zip(gad, choice):
        for i in (0, 1):
            for j in (0, 1):
                base = t[i + 2 * j] * k
                e = x0 + i * P + j * Q
                ((L if sgn > 0 else R) if (i + j) % 2 == 0 else (R if sgn > 0 else L)).append((base, e))
    for (b, e), val in y.items():
        if sv.Value(val):
            (L if b == 1 or sv.Value(cz[b]) > 0 else R).append((b, e))
    return (L, R), f"A={A} ({A / N:.3f} N), G={G}, z={z}, greedy |S|={S}"


if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    if len(sys.argv) > 4:
        TILING[0] = sys.argv[4]
    for n in range(a, b + 1, step):
        t0 = time.time()
        sol, msg = construct(n)
        ok = check(n, *sol, 0)[0] if sol else False
        print(n, ok, msg, f"{time.time() - t0:.1f}s", flush=True)
