"""Feasibility of the BINARY DESIGN for small n (CP-SAT).

Bases: B0 = {x <= N : odd(x) <= N/4}  (N = 2n), i.e. all cells of the odd columns k <= N/4.
  n = 0,3 mod 4: B = B0.
  n = 2 mod 4  : B = B0 minus {1}   (1 becomes an exponent).
  n = 1 mod 4  : B = B0 plus {3j}  (j odd, gcd(j,3)=1, N/12 < j <= N/4); columns j and {3j} share
                 one zero-sum, and column 3 gets sum -f(3j) (prime 3 balance).
Constraints: every column k >= 3 has signed exponent sum 0 (special cases above);
global 2-adic balance sum_x v2(x) f(x) = 0. Column 1 is free.
Then the products are equal (column identity), so this gives a Solution n.
"""
import sys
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


def design(n, timeout=60.0):
    N = 2 * n
    B = [x for x in range(1, N + 1) if 4 * odd(x) <= N]
    groups = {}  # group id -> list of bases sharing a zero-sum ; None for free
    extra = None
    if n % 4 == 2:
        B.remove(1)
    if n % 4 == 1:
        cands = [j for j in range(1, N // 4 + 1, 2) if 12 * j > N and j % 3 != 0 and 3 * j <= N and j != 3]
        if not cands or N < 12:
            return None, "no 3j candidate"
        j = cands[0]
        extra = 3 * j
        B.append(extra)
    E = [x for x in range(1, N + 1) if x not in set(B)]
    assert len(B) == n and len(E) == n, (len(B), len(E))
    # group of each base: its odd part, except extra
    def gid(x):
        if x == extra:
            return 'X'
        return odd(x)
    m = cp_model.CpModel()
    y = {}
    for b in B:
        for e in E:
            y[b, e, 1] = m.NewBoolVar('')
            y[b, e, -1] = m.NewBoolVar('')
    for b in B:
        m.AddExactlyOne([y[b, e, s] for e in E for s in (1, -1)])
    for e in E:
        m.AddExactlyOne([y[b, e, s] for b in B for s in (1, -1)])
    f = {b: sum(s * e * y[b, e, s] for e in E for s in (1, -1)) for b in B}
    cols = {}
    for b in B:
        cols.setdefault(gid(b), []).append(b)
    for k, bs in cols.items():
        if k == 1:
            continue
        if k == 'X':
            continue
        expr = sum(f[b] for b in bs)
        if extra is not None and k == extra // 3:
            expr = expr + f[extra]
        if extra is not None and k == 3:
            expr = expr + f[extra]
        m.Add(expr == 0)
    m.Add(sum(v2(b) * f[b] for b in B) == 0)
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = timeout
    sol.parameters.num_workers = 1
    st = sol.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lhs, rhs = [], []
        for (b, e, s), v in y.items():
            if sol.Value(v):
                (lhs if s == 1 else rhs).append((b, e))
        return (lhs, rhs), "ok"
    return None, sol.StatusName(st)


def check(n, lhs, rhs):
    from math import prod
    nums = sorted([a for p in lhs + rhs for a in p])
    assert nums == list(range(1, 2 * n + 1))
    return prod(a ** b for a, b in lhs) == prod(a ** b for a, b in rhs)


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        r, msg = design(n, timeout=float(sys.argv[3]) if len(sys.argv) > 3 else 30.0)
        if r:
            print(n, "OK" if check(n, *r) else "BADCHECK", flush=True)
        else:
            print(n, "FAIL", msg, flush=True)
