"""Agent F: faster model of selfbal.py (one integer per cell + AllDifferent).
Strong local balance: every column k >= 3 zero-sum; D_k = 0 for columns of length >= 4 and for
column 1; the length-3 columns: D sum 0 (--l3pair) and optionally |D| = 4 (--r4, forced R4 shape).
With --r4: length-3 columns D = +-4 (R4 shape), column 1 |D_1| <= 4 absorbs the rest.
Usage: python selfbal2.py N timelimit [--r4] [--nocol1]"""
import sys
from ortools.sat.python import cp_model
from foundations import E

def solve(N, tl=60.0, r4=False, col1=True, seed=0):
    EE = E(N)
    cols = {k: (N // k).bit_length() for k in range(1, N // 4 + 1, 2)}
    cells = [(k, i) for k in cols for i in range(cols[k])]
    assert len(cells) == len(EE)
    m = cp_model.CpModel()
    dom = cp_model.Domain.FromValues(EE)
    sdom = cp_model.Domain.FromValues(sorted(EE + [-e for e in EE]))
    a = {c: m.NewIntVarFromDomain(dom, "") for c in cells}
    y = {c: m.NewIntVarFromDomain(sdom, "") for c in cells}
    for c in cells:
        m.AddAbsEquality(a[c], y[c])
    m.AddAllDifferent(list(a.values()))
    D = {}
    for k, L in cols.items():
        cc = [(k, i) for i in range(L)]
        if k > 1: m.Add(sum(y[c] for c in cc) == 0)
        D[k] = sum(i * y[(k, i)] for i in range(L))
        if (k > 1 and L >= 4) or (k == 1 and col1 and not r4): m.Add(D[k] == 0)
        if k > 1 and L == 3 and r4:
            b = m.NewBoolVar(""); m.Add(D[k] == 4).OnlyEnforceIf(b); m.Add(D[k] == -4).OnlyEnforceIf(b.Not())
    if not r4: m.Add(sum(D[k] for k, L in cols.items() if k > 1 and L == 3) == 0)
    else:  # column 1 absorbs the remainder of the +-4's, which is 0 or +-4 (parity of #L3)
        m.Add(D[1] >= -4); m.Add(D[1] <= 4)
    m.Add(sum(D.values()) == 0)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl
    s.parameters.num_workers = 1; s.parameters.random_seed = seed
    st = s.Solve(m)
    sol = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sol = {c: s.Value(y[c]) for c in cells}
        assert sorted(abs(v) for v in sol.values()) == sorted(EE)
        for k, L in cols.items():
            col = [sol[(k, i)] for i in range(L)]
            if k > 1: assert sum(col) == 0
            Dk = sum(i * x for i, x in enumerate(col))
            if (k > 1 and L >= 4) or (k == 1 and col1 and not r4): assert Dk == 0
            if r4 and k > 1 and L == 3: assert abs(Dk) == 4
            if r4 and k == 1: assert abs(Dk) <= 4
        assert sum(i * sol[(k, i)] for k, L in cols.items() for i in range(L)) == 0
    return s.StatusName(st), sol, cols

if __name__ == "__main__":
    N = int(sys.argv[1]); tl = float(sys.argv[2])
    st, sol, cols = solve(N, tl, r4="--r4" in sys.argv, col1="--nocol1" not in sys.argv)
    print(N, sys.argv[3:], st, flush=True)
    if sol and "-v" in sys.argv:
        for k, L in cols.items():
            col = [sol[(k, i)] for i in range(L)]
            print(f"  k={k} L={L} {col} D={sum(i*x for i, x in enumerate(col))}")
