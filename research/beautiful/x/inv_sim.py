"""Inventory-level simulation of Agent D2's recursion (RULES_T section 6-7) with EXACT packing
(Agent B's Theorem E, decided by CP-SAT). (p,q)(N') = 2[(p,q)(N) - gamma(T_old)] + gamma(T_new).
Heights in D's conventions: column 1 = t for n = 0, 3 (mod 4) and n = 2 (mod 8) (1 inside a tile);
t - 1 for n = 6 (mod 8) (1 loose on a column-1 cell); t + 1 for n = 1 (mod 4) (pre-gadget, B's
virtual cell). Ladder quads are 4-tiles (neutral).
Usage: inv_sim.py N0_lo N0_hi step depth [random_chains maxN]"""
import sys, random, functools
from collections import Counter
from ortools.sat.python import cp_model
from engine import exponents, col_height, theorem_E, cls_of

GAMMA = {(0, 0): (1, 0), (0, 1): (0, 0), (1, 2): (0, 2), (1, 3): (0, 2), (2, 0): (1, 0),
         (2, 1): (1, 1), (3, 2): (0, 1), (3, 3): (0, 2)}

def heightsD(N):
    n = N // 2
    H = Counter()
    t = col_height(1, N) - 1
    c1 = t + (1 if n % 4 == 1 else 0) - (1 if n % 8 == 6 else 0)
    H[c1] += 1
    for k in range(3, N // 4 + 1, 2):
        H[col_height(k, N)] += 1
    # consistency with the element count
    E = len(exponents(N)) - (1 if n % 4 == 2 else 0)   # E(N) without the honorary 1
    tiled = {0: E - 1, 3: E - 1, 1: E - 2}.get(n % 4, E + 1 if n % 8 == 2 else E)
    assert sum(L * c for L, c in H.items()) == tiled, (N, dict(H), tiled)
    return H

@functools.lru_cache(maxsize=None)
def feasible(N, p, q):
    H = heightsD(N)
    S = sum(L * c for L, c in H.items())
    r4 = S - 3 * p - 5 * q
    if p < 0 or q < 0 or r4 < 0 or r4 % 4:
        return False
    return theorem_E(H, p, r4 // 4, q, time_limit=10)

def best_start(N, cap_evens=True):
    """exactly feasible (p, q) maximising the min of B's five margins (with p + q <= N/8)."""
    H = heightsD(N)
    md = cp_model.CpModel()
    p = md.NewIntVar(0, N, 'p'); q = md.NewIntVar(0, N, 'q'); r = md.NewIntVar(0, N, 'r')
    S = sum(L * c for L, c in H.items())
    md.Add(3 * p + 4 * r + 5 * q == S)
    Z = []; A = []; M = []
    n_ = Counter(); f3 = f5 = n6 = 0
    for L, c in H.items():
        zs = [z for z in range(-L, L + 1) if (z - L) % 4 == 0 and -L <= 3 * z and 5 * z <= L]
        ys = [md.NewIntVar(0, c, '') for _ in zs]
        md.Add(sum(ys) == c)
        for z, y in zip(zs, ys):
            Z.append(z * y); A.append(abs(z) * y)
            if (L - 5 * z) % 8:
                M.append(y)
        if L % 4: n_[L % 4] += c
        if L in (3, 7, 11): f3 += c
        if L == 6: f3 += 2 * c; n6 += c
        if L == 5: f5 += c
    md.Add(sum(Z) == q - p); md.Add(sum(A) <= p + q); md.Add(sum(M) <= r)
    if cap_evens:
        md.Add(p + q <= N // 8)
    G = [f3, f5, n_[1] + 2 * n_[2] + n_[3], n_[1] + 2 * n_[2] + 3 * n_[3] + 4 * n6, 3 * n_[1] + 2 * n_[2] + n_[3]]
    mn = md.NewIntVar(-N, N, '')
    for v, g in zip([p, q, p + q, 3 * p + q, p + 3 * q], G):
        md.Add(mn <= v - g)
    md.Maximize(mn)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = 30; sv.parameters.num_workers = 1
    sv.Solve(md)
    return sv.Value(p), sv.Value(q), sv.Value(mn)

def step(N, pq, gold, odd):
    N2 = 2 * N + (2 if odd else 0)
    T = (cls_of(N), cls_of(N2))
    g = GAMMA[T]
    p2 = 2 * (pq[0] - gold[0]) + g[0]
    q2 = 2 * (pq[1] - gold[1]) + g[1]
    return N2, (p2, q2), g

def tree(N, pq, gold, depth):
    """returns (number of leaves surviving, total leaves, first failure)"""
    if depth == 0:
        return 1, 1, None
    ok = tot = 0; fail = None
    for odd in (False, True):
        N2, pq2, g = step(N, pq, gold, odd)
        if feasible(N2, *pq2):
            a, b, f = tree(N2, pq2, g, depth - 1)
            ok += a; tot += b; fail = fail or f
        else:
            tot += 2 ** (depth - 1); fail = fail or (N2, pq2)
    return ok, tot, fail

if __name__ == '__main__':
    lo, hi, stp, depth = map(int, sys.argv[1:5])
    for N0 in range(lo, hi + 1, stp):
        p, q, mn = best_start(N0)
        ok, tot, fail = tree(N0, (p, q), (0, 0), depth)
        print(N0, 'n mod 4 =', (N0 // 2) % 4, 'start', (p, q), 'Bmargin', mn, 'surviving %d/%d' % (ok, tot), 'first fail', fail, flush=True)

def feasible_points(N):
    pts = []
    for p in range(int(0.075 * N), int(0.105 * N) + 1):
        for q in range(int(0.012 * N), int(0.03 * N) + 1):
            if p + q <= N // 8 and feasible(N, p, q):
                pts.append((p, q))
    return pts

def best_base(N0, depth):
    pts = feasible_points(N0)
    res = []
    for pq in pts:
        ok, tot, fail = tree(N0, pq, (0, 0), depth)
        res.append((ok, pq, fail))
    res.sort(reverse=True)
    return len(pts), res

def gold_of(N0):
    n = N0 // 2
    return GAMMA[(((n // 2) % 4), n % 4)]

def first_surviving(N0, depth):
    pts = feasible_points(N0)
    if not pts:
        return 0, None, None
    cp = sum(p for p, q in pts) / len(pts); cq = sum(q for p, q in pts) / len(pts)
    pts.sort(key=lambda t: (t[0] - cp) ** 2 + (t[1] - cq) ** 2)
    lastfail = None; best = (-1, None)
    for pq in pts:
        ok, tot, fail = tree(N0, pq, gold_of(N0), depth)
        if ok > best[0]:
            best = (ok, pq)
        if ok == tot:
            return len(pts), pq, (ok, tot)
        lastfail = fail
    return len(pts), None, (best, lastfail)

def scan(lo, hi, stp, depth, fn):
    with open(fn, 'a') as f:
        for N0 in range(lo, hi + 1, stp):
            n, pq, info = first_surviving(N0, depth)
            line = '%d n%%8=%d feasible_points=%d survivor=%s info=%s' % (N0, (N0 // 2) % 8, n, pq, info)
            print(line, flush=True); f.write(line + '\n'); f.flush()
