"""Agent F: can every column of length >= 4 be 2-adically self-balanced (D_k = 0)?
Z-design model for n = 0, 3 (mod 4): bases B(N) in columns, exponents E(N), every odd column
k >= 3 zero-sum. Options: --l4 (D_k = 0 for every column k>=3 of length >= 4),
--col1 (also D_1 = 0 for column 1), --l3pair (sum of D over length-3 columns = 0).
Usage: python selfbal.py N [opts] [timelimit]"""
import sys
from ortools.sat.python import cp_model
from foundations import E

def solve(N, l4=True, col1=False, l3pair=False, tl=60.0, seed=0):
    EE = E(N)
    cols = {k: (N // k).bit_length() for k in range(1, N // 4 + 1, 2)}
    cells = [(k, i) for k in cols for i in range(cols[k])]
    assert len(cells) == len(EE), (len(cells), len(EE))
    m = cp_model.CpModel()
    P = {}; M = {}
    for e in EE:
        for c in cells:
            P[e, c] = m.NewBoolVar(""); M[e, c] = m.NewBoolVar("")
        m.AddExactlyOne([P[e, c] for c in cells] + [M[e, c] for c in cells])
    for c in cells:
        m.AddExactlyOne([P[e, c] for e in EE] + [M[e, c] for e in EE])
    Dk = {}
    for k, L in cols.items():
        cc = [(k, i) for i in range(L)]
        if k > 1:
            m.Add(sum(e * (P[e, c] - M[e, c]) for e in EE for c in cc) == 0)
        Dk[k] = sum(c[1] * e * (P[e, c] - M[e, c]) for e in EE for c in cc)
        if (l4 and k > 1 and L >= 4) or (col1 and k == 1):
            m.Add(Dk[k] == 0)
    m.Add(sum(Dk.values()) == 0)
    if l3pair:
        m.Add(sum(Dk[k] for k, L in cols.items() if k > 1 and L == 3) == 0)
    # symmetry breaking: base 1 (cell (1,0)) gets a + sign
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl
    s.parameters.num_workers = 1; s.parameters.random_seed = seed
    st = s.Solve(m)
    res = s.StatusName(st)
    sol = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        sol = {}
        for (e, c), v in P.items():
            if s.Value(v): sol[c] = e
            if s.Value(M[e, c]): sol[c] = -e
        # independent check
        for k, L in cols.items():
            col = [sol[(k, i)] for i in range(L)]
            if k > 1: assert sum(col) == 0
            if l4 and k > 1 and L >= 4: assert sum(i * x for i, x in enumerate(col)) == 0
        assert sum(i * sol[(k, i)] for k, L in cols.items() for i in range(L)) == 0
        assert sorted(abs(v) for v in sol.values()) == sorted(EE)
    return res, sol, cols

if __name__ == "__main__":
    N = int(sys.argv[1]); opts = sys.argv[2:]
    tl = float([o for o in opts if o.replace('.', '').isdigit()][0]) if any(o.replace('.', '').isdigit() for o in opts) else 60
    res, sol, cols = solve(N, l4="--l4" in opts, col1="--col1" in opts, l3pair="--l3pair" in opts, tl=tl)
    print(N, opts, res)
    if sol:
        for k, L in cols.items():
            col = [sol[(k, i)] for i in range(L)]
            print(f"  k={k} L={L} col={col} D={sum(i*x for i, x in enumerate(col))}")
