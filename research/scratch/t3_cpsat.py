"""Scratch: test the triple scheme T3 with CP-SAT (fixed triple bases, class-1 bases chosen by solver).

T3 base triples, for m coprime to 6, m >= 5:
  {m, 2m, 3m} if 3m <= N;  {4m, 6m, 9m} if 9m <= N;  {8m, 12m, 18m} if 18m <= N.
mode 'triple': each base triple gets signed exponents with c1 + c2 + c3 = 0 (a Schur triple a+b=c).
mode 'class' : only the per-class sum is 0.
Run from the repository root: .venv/bin/python research/scratch/t3_cpsat.py MODE N_FROM N_TO
"""
import sys
from math import gcd

from ortools.sat.python import cp_model

sys.path.insert(0, 'scripts')
from verify import check  # noqa: E402
from search_h1 import split23  # noqa: E402


def triples(N):
    T = []
    for m in range(5, N + 1):
        if gcd(m, 6) != 1:
            continue
        for k, tr in ((3, (1, 2, 3)), (9, (4, 6, 9)), (18, (8, 12, 18))):
            if k * m <= N:
                T.append(tuple(t * m for t in tr))
    return T


def solve(n, mode, timeout=60, workers=4):
    N = 2 * n
    T = triples(N)
    TB = {x for t in T for x in t}
    smooth = [x for x in range(1, N + 1) if split23(x)[0] == 1]
    cand = sorted(TB | set(smooth))
    nums = range(1, N + 1)
    md = cp_model.CpModel()
    y = {(a, k): md.NewBoolVar('') for a in cand for k in nums if k != a and k not in TB}
    isb = {a: md.NewBoolVar('') for a in smooth}
    for a in TB:
        md.Add(sum(y[a, k] for k in nums if (a, k) in y) == 1)
    for a in smooth:
        md.Add(sum(y[a, k] for k in nums if (a, k) in y) == isb[a])
    for k in nums:
        if k in TB:
            continue
        md.Add(sum(y[a, k] for a in cand if (a, k) in y) + (isb[k] if k in isb else 0) == 1)
    c = {}
    for a in cand:
        w = sum(k * y[a, k] for k in nums if (a, k) in y)
        s = md.NewBoolVar('')
        c[a] = md.NewIntVar(-N, N, '')
        md.Add(c[a] == w).OnlyEnforceIf(s)
        md.Add(c[a] == -w).OnlyEnforceIf(s.Not())
    if mode == 'triple':
        for t in T:
            md.Add(sum(c[x] for x in t) == 0)
    else:
        cl = {}
        for t in T:
            cl.setdefault(split23(t[0])[0], []).extend(t)
        for xs in cl.values():
            md.Add(sum(c[x] for x in xs) == 0)
    md.Add(sum(split23(a)[1] * c[a] for a in cand) == 0)
    md.Add(sum(split23(a)[2] * c[a] for a in cand) == 0)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = workers
    st = sv.Solve(md)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return sv.StatusName(st), round(sv.WallTime(), 1), None
    L, R = [], []
    for (a, k), v in y.items():
        if sv.Value(v):
            (L if sv.Value(c[a]) > 0 else R).append((a, k))
    return sv.StatusName(st), round(sv.WallTime(), 1), check(n, L, R)[1]


if __name__ == '__main__':
    mode = sys.argv[1]
    a, b = int(sys.argv[2]), int(sys.argv[3])
    for n in range(a, b + 1):
        print(n, *solve(n, mode), flush=True)
