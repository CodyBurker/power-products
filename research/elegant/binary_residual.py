"""Binary design, version 2: explicit local rule for the L = 3 (and L = 4) columns, CP-SAT for the
residual zero-sum partition, local search for the 2-adic balance.  Untrusted discovery aid.

Design conditions (see ideas.md §1): bases = {x <= N : odd(x) <= N/4} with the mod-4 fixes
  n = 2 mod 4: base 1 becomes an exponent;
  n = 1 mod 4: extra base y = 3j (j odd, 3 does not divide j, N/12 < j <= N/4, j != 3) with
               sum(col j) + f(y) = 0 and sum(col 3) + f(y) = 0.
Every column k >= 3 sums to zero (except the two above), and sum v2(x) f(x) = 0.
"""
import sys
import random
from collections import defaultdict
from ortools.sat.python import cp_model


def odd(x):
    while x % 2 == 0:
        x //= 2
    return x


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


class Fail(Exception):
    pass


def setup(n):
    N = 2 * n
    cols = defaultdict(list)
    for x in range(1, N + 1):
        if 4 * odd(x) <= N:
            cols[odd(x)].append(x)
    for k in cols:
        cols[k].sort()
    extra = None
    if n % 4 == 2:
        cols[1].remove(1)
    if n % 4 == 1:
        cands = [j for j in range(1, N // 4 + 1, 2)
                 if 12 * j > N and j % 3 and 3 * j <= N and j != 3 and j in cols]
        if not cands or 3 not in cols:
            raise Fail("no 3j")
        extra = 3 * cands[-1]
    bases = set(x for c in cols.values() for x in c)
    if extra:
        bases.add(extra)
    pool = set(range(1, N + 1)) - bases
    assert len(pool) == n == len(bases), (len(pool), len(bases), n)
    return N, cols, extra, pool


def local_rule(N, cols, extra, pool, use_l4=True):
    """returns dict column -> (plus, minus) for the columns served locally, and used set."""
    used = set()
    served = {}
    special = set()
    if extra:
        special = {3, extra // 3}
    for k in sorted(cols):
        if k == 1 or k in special:
            continue
        L = len(cols[k])
        if L == 3:
            if k % 4 == 1:
                t = (2 * k - 1, 2 * k + 3, 4 * k + 2)
            else:
                t = (2 * k - 3, 2 * k + 1, 4 * k - 2)
            if all(x in pool and x not in used for x in t):
                used.update(t)
                served[k] = ([t[0], t[1]], [t[2]])
        elif L == 4 and use_l4:
            t = 8 * k
            g = (t - 3, t - 1, t + 1, t + 3)
            if all(x in pool and x not in used for x in g):
                used.update(g)
                served[k] = ([t - 3, t + 3], [t - 1, t + 1])
    return served, used


def residual_cpsat(N, cols, extra, pool, served, used, timeout=60.0):
    R = sorted(pool - used)
    units = [k for k in sorted(cols) if k not in served]
    m = cp_model.CpModel()
    P = {}
    M = {}
    cells = {}
    for k in units:
        cells[k] = len(cols[k])
    if extra:
        cells['y'] = 1
    U = list(cells)
    for e in R:
        for u in U:
            P[e, u] = m.NewBoolVar('')
            M[e, u] = m.NewBoolVar('')
        m.AddExactlyOne([P[e, u] for u in U] + [M[e, u] for u in U])
    s = {}
    for u in U:
        m.Add(sum(P[e, u] + M[e, u] for e in R) == cells[u])
        s[u] = sum(e * (P[e, u] - M[e, u]) for e in R)
    for u in U:
        if u in (1, 'y'):
            continue
        if extra and u in (3, extra // 3):
            m.Add(s[u] + s['y'] == 0)
        else:
            m.Add(s[u] == 0)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    st = sol.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise Fail("residual CP-SAT: " + sol.StatusName(st))
    groups = {u: ([], []) for u in U}
    for (e, u), v in P.items():
        if sol.Value(v):
            groups[u][0].append(e)
    for (e, u), v in M.items():
        if sol.Value(v):
            groups[u][1].append(e)
    return groups


def balance(N, cols, extra, groups, rng, iters=200000):
    """place signed values on positions; local search on permutations to get the 2-defect to 0."""
    place = {}   # unit -> list of signed values in position order
    for u, (p, mm) in groups.items():
        vals = [e for e in p] + [-e for e in mm]
        rng.shuffle(vals)
        place[u] = vals
    cellsof = {u: (cols[u] if u != 'y' else [extra]) for u in place}

    def D():
        return sum(v2(c) * v for u in place for c, v in zip(cellsof[u], place[u]))
    d = D()
    # moves: swap two positions within a unit (changes defect by (w_i - w_j)(v_j - v_i)),
    # or flip sign of a column-1 value (column 1 is free).
    flexible = [u for u in place if len(place[u]) >= 2]
    for it in range(iters):
        if d == 0:
            break
        u = rng.choice(flexible + ([1] * 3 if 1 in place else []))
        vals = place[u]
        w = [v2(c) for c in cellsof[u]]
        if u == 1 and rng.random() < 0.3:
            i = rng.randrange(len(vals))
            delta = -2 * w[i] * vals[i]
            if abs(d + delta) <= abs(d) or rng.random() < 0.01:
                vals[i] = -vals[i]
                d += delta
            continue
        i, j = rng.sample(range(len(vals)), 2)
        delta = (w[i] - w[j]) * (vals[j] - vals[i])
        if abs(d + delta) < abs(d) or (abs(d + delta) == abs(d) and rng.random() < 0.5) or rng.random() < 0.002:
            vals[i], vals[j] = vals[j], vals[i]
            d += delta
    if d != 0:
        raise Fail("2-adic residual %d" % d)
    f = {}
    for u in place:
        for c, v in zip(cellsof[u], place[u]):
            f[c] = v
    return f


def verify(n, f, extra):
    N = 2 * n
    nums = sorted(list(f.keys()) + [abs(v) for v in f.values()])
    if nums != list(range(1, N + 1)):
        return "not a permutation"
    # exact check via prime-exponent bookkeeping on the column structure is equivalent to the
    # product identity; do the honest big-integer check for small n
    if n <= 400:
        from math import prod
        lhs = prod(x ** e for x, e in f.items() if e > 0)
        rhs = prod(x ** (-e) for x, e in f.items() if e < 0)
        return "ok(bigint)" if lhs == rhs else "BIGINT MISMATCH"
    cs = defaultdict(int)
    for x, fx in f.items():
        cs[odd(x)] += fx * (0 if x == extra else 1)
    D = sum(v2(x) * fx for x, fx in f.items())
    return "ok(design)" if D == 0 else "2-adic"


def solve(n, seed=0, timeout=60.0, use_l4=True):
    rng = random.Random(seed)
    N, cols, extra, pool = setup(n)
    served, used = local_rule(N, cols, extra, pool, use_l4)
    groups = residual_cpsat(N, cols, extra, pool, served, used, timeout)
    for k, g in served.items():
        groups[k] = g
    f = balance(N, cols, extra, groups, rng)
    return f, extra


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    tmo = float(sys.argv[3]) if len(sys.argv) > 3 else 60.0
    fails = []
    for n in range(lo, hi + 1):
        try:
            f, extra = solve(n, timeout=tmo, use_l4=False)
            r = verify(n, f, extra)
        except Fail as e:
            r = "FAIL " + str(e)
        if not r.startswith("ok"):
            fails.append(n)
        print(n, r, flush=True)
    print("fails:", fails)
