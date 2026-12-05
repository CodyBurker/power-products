"""Asymptotic base capacity of column-pure cube covers with 7-smooth rows.

Every x <= N is uniquely (7-smooth row s) * (7-rough column k). Column k has the cells
R_X = {7-smooth s <= X}, X = N // k. loss(X) = |R_X| - (max cells packed by disjoint
parallelograms s1*s4 = s2*s3). Then

    capacity(N) = N - sum_{k <= N, k 7-rough} loss(N // k),

and since #{7-rough k : N//k = X} ~ (48/210) * N / (X (X+1)),

    capacity(N) / N  ->  1 - (48/210) * c,   c = sum_{X >= 1} loss(X) / (X (X+1)).

Cube covers can reach N/2 asymptotically iff c < 0.5 * 210/48 = 2.1875.
This script computes loss(X) exactly (CP-SAT max packing; reports if not proven optimal) for
X <= XMAX, prints the partial sum and a tail bound using loss(X) <= |R_X|.
Usage: python3 research/scratch/capacity_limit.py XMAX
"""
import sys
from itertools import combinations

from ortools.sat.python import cp_model

PS = (2, 3, 5, 7)


def smooth_upto(X):
    out = [1]
    for p in PS:
        out = [a * p ** e for a in out for e in range(64) if a * p ** e <= X]
    return sorted(set(out))


def max_pack(R, timeout=30):
    prod = {}
    for i, j in combinations(range(len(R)), 2):
        prod.setdefault(R[i] * R[j], []).append((i, j))
    paras = set()
    for pairs in prod.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            q = frozenset((i, j, k, l))
            if len(q) == 4:
                paras.add(q)
    if not paras:
        return 0, True
    m = cp_model.CpModel()
    x = {q: m.NewBoolVar('') for q in paras}
    for i in range(len(R)):
        m.Add(sum(v for q, v in x.items() if i in q) <= 1)
    m.Maximize(sum(x.values()))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = timeout
    s.parameters.num_workers = 4
    st = s.Solve(m)
    # upper bound on packing from the solver's bound (for an honest loss lower bound)
    return 4 * int(s.ObjectiveValue()), st == cp_model.OPTIMAL


def main():
    XMAX = int(sys.argv[1])
    c = 0.0
    last_R = None
    cache = None
    nonopt = []
    for X in range(1, XMAX + 1):
        R = smooth_upto(X)
        if len(R) != (len(last_R) if last_R else -1):   # packing only changes when R_X grows
            packed, opt = max_pack(R)
            if not opt:
                nonopt.append(X)
            cache = len(R) - packed
            last_R = R
        c += cache / (X * (X + 1))
        if X in (10, 30, 100, 300, 1000, 3000, 10000, 30000) or X == XMAX:
            # tail: loss(X') <= |R_X'| for X' > X; |R_X'| grows like (log X')^4, crude bound:
            # sum_{X'>X} |R_X'|/(X'(X'+1)) <= |R_{X^2}| / X + sum over dyadic blocks (computed)
            tail = 0.0
            Y = X
            while Y < 10 ** 12:
                Y2 = 2 * Y
                tail += len(smooth_upto(Y2)) * (1 / Y - 1 / Y2)
                Y = Y2
            print(f"X<={X}: partial c = {c:.4f}; loss({X}) = {cache}/{len(R)}; "
                  f"crude tail <= {tail:.4f}; capacity -> {1 - 48 / 210 * c:.4f} (no tail) "
                  f"/ {1 - 48 / 210 * (c + tail):.4f} (with crude tail)", flush=True)
    if nonopt:
        print("packing not proven optimal for X in", nonopt[:10], "...")


if __name__ == '__main__':
    main()
