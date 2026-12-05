"""Can the 7-smooth set R_X be packed by parallelograms (s1*s4 = s2*s3) so that every uncovered
cell lies in a FIXED small set F (default {1, 2, 3, 4})?  This is what a uniform cube cover
needs: then the uncovered cells of all columns lie in boundedly many rows, which the exponent
side can cover by additive cubes along rows. Reports, per X where R_X grows, the status and
the uncovered set. Usage: python3 research/scratch/fixed_loss.py XMAX [F as comma list]
"""
import sys
from itertools import combinations

from ortools.sat.python import cp_model

sys.path.insert(0, 'research/scratch')
from capacity_limit import smooth_upto  # noqa: E402


def paras_of(R):
    prod = {}
    for i, j in combinations(range(len(R)), 2):
        prod.setdefault(R[i] * R[j], []).append((i, j))
    paras = set()
    for pairs in prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            q = frozenset((i, j, k, l))
            if len(q) == 4:
                paras.add(q)
    return list(paras)


def solve(R, F, timeout=60):
    P = paras_of(R)
    m = cp_model.CpModel()
    x = [m.NewBoolVar('') for _ in P]
    cov = [[] for _ in R]
    for v, q in zip(x, P):
        for i in q:
            cov[i].append(v)
    for i, s in enumerate(R):
        if s in F:
            m.Add(sum(cov[i]) <= 1)
        else:
            m.Add(sum(cov[i]) == 1)
    m.Minimize(len(R) - 4 * sum(x))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = timeout
    sv.parameters.num_workers = 4
    st = sv.Solve(m)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return sv.StatusName(st), None
    unc = [s for i, s in enumerate(R) if not any(sv.Value(v) for v in cov[i])]
    return sv.StatusName(st), unc


if __name__ == '__main__':
    XMAX = int(sys.argv[1])
    F = set(map(int, sys.argv[2].split(','))) if len(sys.argv) > 2 else {1, 2, 3, 4}
    prev = None
    bad = []
    for X in range(1, XMAX + 1):
        R = smooth_upto(X)
        if R == prev:
            continue
        prev = R
        st, unc = solve(R, F)
        if unc is None:
            bad.append(X)
        print(X, len(R), st, unc, flush=True)
    print('infeasible/unknown at', bad)
